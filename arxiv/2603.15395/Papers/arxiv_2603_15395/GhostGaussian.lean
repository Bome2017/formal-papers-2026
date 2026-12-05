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

public import Papers.arxiv_2603_15395.MadelungBohm
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Coupled Ghost Oscillator, Gaussian Wavepackets, and Riccati Diagnostics

This module formalizes Section 3 and Section 3.1 (`PUBohmian.tex:225-382`, `arXiv:2603.15395v1`)
for the two-dimensional coupled ghost harmonic oscillator, its Gaussian wavepacket ansatz, the
associated complex/real Riccati reduction, Bohmian internal flow diagnostics, and the exact
curvature-mismatch cancellation obstruction.

## Main declarations

* `Papers.arxiv_2603_15395.ghostKineticMatrix`, `ghostCurvatureMatrix`, `ghostPotential`,
  `ghostHamiltonian`, `ghostHamiltonian_hamilton_eqs`: Lorentzian ghost kinetic tensor, curvature
  matrix, quadratic potential, Hamiltonian, and Hamilton's equations.
* `Papers.arxiv_2603_15395.gaussianAmplitude`, `gaussianPhase`, `gaussianWavepacket`,
  `gaussianWavepacket_eq_polarWavefunction`: Gaussian wavepacket ansatz and polar form.
* `Papers.arxiv_2603_15395.IsGaussianCentreSol`, `IsComplexRiccatiSol`, `IsRealRiccatiSol`,
  `complexRiccati_iff_realRiccati`: centre ODEs and complex/real Riccati equivalence.
* `Papers.arxiv_2603_15395.gaussianWavepacket_schrodinger_of_odes`,
  `gaussianWavepacket_schrodinger_implies_odes`: sufficiency and necessity of the Gaussian ODE
  system (with nondegeneracy `(A t).det ≠ 0` for extracting `qc' = G pc`).
* `Papers.arxiv_2603_15395.gaussianBohmian_guidance`, `quantumPotential_gaussianAmplitude`,
  `internalDeviation_hasDerivAt`, `internalDeviation_norm_sq_hasDerivAt`,
  `internalDeviation_second_hasDerivAt`: Bohmian guidance, quantum potential, and flow diagnostics.
* `Papers.arxiv_2603_15395.ghostCurvature_det_neg_of_curvatureMismatch_eq_zero`,
  `curvatureMismatch_ne_zero_of_posDet`: exact curvature-cancellation obstruction.

## Source correspondence

`PUBohmian.tex`, Section 3 & 3.1 (`\eqref{Hghost}`–
`\eqref{intersecord}`, lines 225–382).

## Formalization notes

None in Section 3.1 lines 225–382 (`gaussianWavepacket_schrodinger_implies_odes` includes the
nondegeneracy condition `(A t).det ≠ 0`, satisfied by any positive-definite amplitude `A t`).
-/

public section

namespace Papers.arxiv_2603_15395

open Real Complex
open scoped InnerProductSpace Matrix

section CalculusHelpers

private lemma symm_inner_toEuclideanCLM {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M y⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M x, y⟫_ℝ := by
  have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj]

private lemma quad_hasFDerivAt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) *
        ⟪y - c, Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - c)⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c))) x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const c
  have hT : HasFDerivAt (fun y ↦ T (y - c)) T x := by
    simpa [Function.comp_def] using T.hasFDerivAt.comp x hsub
  have hmul := (hsub.inner (𝕜 := ℝ) hT).const_mul (1 / 2 : ℝ)
  convert hmul using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
    smul_eq_mul]
  rw [symm_inner_toEuclideanCLM hM (x - c) v, real_inner_comm v (T (x - c))]
  ring

private lemma quad_hasGradientAt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) *
        ⟪y - c, Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - c)⟫_ℝ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (quad_hasFDerivAt hM c x)

private lemma quad_contDiff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun y ↦ (1 / 2 : ℝ) *
      ⟪y - c, Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - c)⟫_ℝ) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).inner (𝕜 := ℝ)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).contDiff.comp (contDiff_id.sub contDiff_const)))

private lemma spatialPartial_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (i : Fin n) :
    spatialPartial i (fun x ↦ f x + g x) q = spatialPartial i f q + spatialPartial i g q := by
  rw [spatialPartial_apply, fderiv_fun_add hf hg]
  simp only [add_apply, spatialPartial_apply]

private lemma spatialPartial_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (i : Fin n) :
    spatialPartial i (fun x ↦ f x * g x) q =
      spatialPartial i f q * g q + f q * spatialPartial i g q := by
  rw [spatialPartial_apply, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, spatialPartial_apply]
  ring

private lemma spatialPartial_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (i : Fin n) :
    spatialPartial i (fun x ↦ (f x) ^ 2) q = 2 * f q * spatialPartial i f q := by
  have heq : (fun x ↦ (f x) ^ 2) = fun x ↦ f x * f x := funext fun x ↦ sq (f x)
  rw [heq, spatialPartial_mul hf hf i]
  ring

private lemma spatialPartial_linear_shift {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    spatialPartial i (fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) j) q = M j i := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
  have hf : (fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) j) = fun x ↦ L x - L c := by
    ext x; simp [L, map_sub]
  rw [spatialPartial_apply, hf, (L.hasFDerivAt.sub_const (L c)).fderiv]
  simp [L]

private lemma euclidDiv_mul_linear_shift {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c q : EuclideanSpace ℝ (Fin 2)) :
    euclidDiv (fun x ↦ f x • Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) q =
      ⟪gradient f q, Matrix.toEuclideanCLM (𝕜 := ℝ) M (q - c)⟫_ℝ + f q * M.trace := by
  rw [euclidDiv_apply]
  have hterm : ∀ i : Fin 2,
      spatialPartial i (fun x ↦ f x * (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) i) q =
        gradient f q i * (Matrix.toEuclideanCLM (𝕜 := ℝ) M (q - c)) i + f q * M i i := by
    intro i
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
    have hl : DifferentiableAt ℝ
        (fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) i) q := by
      have heq : (fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) i) =
          fun x ↦ L x - L c := by ext x; simp [L, map_sub]
      rw [heq]; exact L.differentiableAt.sub_const (L c)
    rw [spatialPartial_mul (hf q) hl i, spatialPartial_eq_inner_gradient (hf q) i,
      spatialPartial_linear_shift]
  have hsum : ∑ i : Fin 2,
        spatialPartial i (fun x ↦ (f x • Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) i) q =
      ∑ i : Fin 2,
        (gradient f q i * (Matrix.toEuclideanCLM (𝕜 := ℝ) M (q - c)) i + f q * M i i) :=
    Finset.sum_congr rfl fun i _ ↦ by simpa only [PiLp.smul_apply, smul_eq_mul] using hterm i
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, conj_trivial]; ring

private lemma euclidDiv_sq_mul_affine {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (w0 : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c q : EuclideanSpace ℝ (Fin 2)) :
    euclidDiv (fun x ↦ (f x) ^ 2 • (w0 - Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c))) q =
      2 * f q * ⟪gradient f q, w0 - Matrix.toEuclideanCLM (𝕜 := ℝ) M (q - c)⟫_ℝ -
        (f q) ^ 2 * M.trace := by
  rw [euclidDiv_apply]
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ w0 - Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)
  have hterm : ∀ i : Fin 2,
      spatialPartial i (fun x ↦ (f x) ^ 2 * v x i) q =
        2 * f q * (gradient f q i * v q i) - (f q) ^ 2 * M i i := by
    intro i
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
    have hl : DifferentiableAt ℝ
        (fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) i) q := by
      have heq : (fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c)) i) =
          fun x ↦ L x - L c := by ext x; simp [L, map_sub]
      rw [heq]; exact L.differentiableAt.sub_const (L c)
    have hl_neg : DifferentiableAt ℝ
        (fun x ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c) i)) q := hl.neg
    have heq : (fun x ↦ v x i) =
        fun x ↦ w0 i + -(Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c) i) :=
      funext fun x ↦ by simp [v, sub_eq_add_neg]
    have hv_diff : DifferentiableAt ℝ (fun x ↦ v x i) q := by
      rw [heq]; exact (differentiableAt_const _).add hl_neg
    have hvi : spatialPartial i (fun x ↦ v x i) q = -M i i := by
      rw [heq, spatialPartial_add (differentiableAt_const _) hl_neg i]
      have hc0 : spatialPartial i (fun _ : EuclideanSpace ℝ (Fin 2) ↦ w0 i) q = 0 := by
        rw [spatialPartial_apply]; simp
      have hneg : spatialPartial i
          (fun x ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c) i)) q = -M i i := by
        rw [spatialPartial_apply,
          show (fun x ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c) i)) =
            -(fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - c) i)) from rfl, fderiv_neg]
        simpa [spatialPartial_apply] using congrArg Neg.neg (spatialPartial_linear_shift M c q i i)
      rw [hc0, zero_add, hneg]
    have hf2 : DifferentiableAt ℝ (fun x ↦ (f x) ^ 2) q := (hf q).pow 2
    rw [spatialPartial_mul hf2 hv_diff i, spatialPartial_sq (hf q) i,
      spatialPartial_eq_inner_gradient (hf q) i, hvi]
    ring
  have hsum : ∑ i : Fin 2, spatialPartial i (fun x ↦ ((f x) ^ 2 • v x) i) q =
      ∑ i : Fin 2, (2 * f q * (gradient f q i * v q i) - (f q) ^ 2 * M i i) :=
    Finset.sum_congr rfl fun i _ ↦ by simpa only [PiLp.smul_apply, smul_eq_mul] using hterm i
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [v, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  ring

private lemma hasDerivAt_toEuclideanCLM_of_entrywise {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun τ ↦ M τ i j) (M' i j) t) :
    HasDerivAt (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M') t := by
  have hdecomp : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℝ) := by
    intro A; ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single c (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hfun : (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)) = fun τ ↦ ∑ i : Fin n, ∑ j : Fin n,
      M τ i j • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ)) := by
    funext τ
    conv_lhs => rw [hdecomp (M τ)]
    simp_rw [map_sum, map_smul]
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin n, ∑ j : Fin n,
        M τ i j • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ)))
      (∑ i : Fin n, ∑ j : Fin n,
        M' i j • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hM i j).smul_const (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ)))
  have hderiv_eq : (∑ i : Fin n, ∑ j : Fin n,
        M' i j • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M' := by
    conv_rhs => rw [hdecomp M']
    simp_rw [map_sum, map_smul]
  rwa [hfun, ← hderiv_eq]

private lemma isSymm_entrywise_deriv {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hMs : ∀ τ, (M τ).IsSymm) :
    (Matrix.of fun i j ↦ deriv (fun τ ↦ M τ i j) t).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [show (fun τ ↦ M τ j i) = fun τ ↦ M τ i j from funext fun τ ↦ (hMs τ).apply i j]

private lemma hasDerivAt_quad_form {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {u' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hMs : ∀ τ, (M τ).IsSymm)
    (hM : ∀ i j, HasDerivAt (fun τ ↦ M τ i j) (M' i j) t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ ⟪u τ, Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ) (u τ)⟫_ℝ)
      (2 * ⟪u', Matrix.toEuclideanCLM (𝕜 := ℝ) (M t) (u t)⟫_ℝ +
        ⟪u t, Matrix.toEuclideanCLM (𝕜 := ℝ) M' (u t)⟫_ℝ) t := by
  have hMu := (hasDerivAt_toEuclideanCLM_of_entrywise hM).clm_apply hu
  refine (hu.inner (𝕜 := ℝ) hMu).congr_deriv ?_
  rw [inner_add_right, symm_inner_toEuclideanCLM (hMs t) (u t) u',
    real_inner_comm u' (Matrix.toEuclideanCLM (𝕜 := ℝ) (M t) (u t))]
  ring

private lemma symm_quadratic_poly_eq_zero {n : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (hpoly : ∀ u : EuclideanSpace ℝ (Fin n),
      c + ⟪v, u⟫_ℝ + ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ = 0) :
    c = 0 ∧ v = 0 ∧ M = 0 := by
  have hc : c = 0 := by simpa using hpoly 0
  have hv_inner : ∀ u : EuclideanSpace ℝ (Fin n), ⟪v, u⟫_ℝ = 0 := fun u ↦ by
    have h1 := hpoly u; have h2 := hpoly (-u)
    rw [hc, zero_add] at h1 h2
    simp only [inner_neg_right, map_neg, inner_neg_left, neg_neg] at h2
    linarith
  have hv : v = 0 := inner_self_eq_zero.mp (hv_inner v)
  have hquad : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ = 0 := fun u ↦ by
    have h1 := hpoly u; rwa [hc, hv_inner u, zero_add, zero_add] at h1
  have hM0 : M = 0 := by
    ext i j
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hij := hquad (ei + ej)
    simp only [map_add, inner_add_left, inner_add_right, hquad ei, hquad ej, add_zero, zero_add]
      at hij
    rw [symm_inner_toEuclideanCLM hM ej ei, real_inner_comm] at hij
    have hval : ⟪ei, Matrix.toEuclideanCLM (𝕜 := ℝ) M ej⟫_ℝ = M i j := by
      simp [ei, ej, EuclideanSpace.inner_single_left]
    rw [hval] at hij
    simp only [Matrix.zero_apply]
    linarith
  exact ⟨hc, hv, hM0⟩

private lemma euclideanCLM_injective_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) {v : EuclideanSpace ℝ (Fin n)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℝ) A v = 0) : v = 0 := by
  have hmul : A *ᵥ v.ofLp = 0 := by
    simpa [Matrix.ofLp_toEuclideanCLM] using congrArg WithLp.ofLp hv
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hv_ofLp : v.ofLp = 0 := by
    calc v.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp := (Matrix.one_mulVec v.ofLp).symm
      _ = (A⁻¹ * A) *ᵥ v.ofLp := by rw [hinv]
      _ = A⁻¹ *ᵥ (A *ᵥ v.ofLp) := (Matrix.mulVec_mulVec v.ofLp A⁻¹ A).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  ext i; exact congrFun hv_ofLp i

end CalculusHelpers

section GhostHamiltonian

/-- Two-dimensional Lorentzian ghost kinetic matrix $G = \mathrm{diag}(1, -1)$
(`\eqref{Hghost}`, `\eqref{SchroedingerGhost}`). -/
def ghostKineticMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

theorem ghostKineticMatrix_def :
    ghostKineticMatrix = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℝ) | 1, 1 => -1 | _, _ => 0 := by rfl

@[simp]
theorem ghostKineticMatrix_apply (i j : Fin 2) :
    ghostKineticMatrix i j = match i, j with
      | 0, 0 => (1 : ℝ) | 1, 1 => -1 | _, _ => 0 := by rfl

@[simp]
theorem ghostKineticMatrix_isSymm : ghostKineticMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem ghostKineticMatrix_det : ghostKineticMatrix.det = -1 := by
  rw [Matrix.det_fin_two]; simp

theorem kineticDivGradC_ghostKineticMatrix (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    kineticDivGradC ghostKineticMatrix ψ q =
      spatialPartialC 0 (spatialPartialC 0 ψ) q -
        spatialPartialC 1 (spatialPartialC 1 ψ) q := by
  rw [kineticDivGradC_apply, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two, ghostKineticMatrix_apply]
  have h0 : (fun x ↦ (1 : ℂ) * spatialPartialC 0 ψ x + (0 : ℂ) * spatialPartialC 1 ψ x) =
      spatialPartialC 0 ψ := funext fun x ↦ by ring
  have h1 : (fun x ↦ (0 : ℂ) * spatialPartialC 0 ψ x + (-1 : ℂ) * spatialPartialC 1 ψ x) =
      -(spatialPartialC 1 ψ) := funext fun x ↦ by simp
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  rw [h0, h1, spatialPartialC_apply (i := 1), fderiv_neg]
  simp [spatialPartialC_apply, sub_eq_add_neg]

/-- Coupled ghost oscillator curvature matrix
$C = \begin{pmatrix} 2\nu^2 & g \\ g & 2\Omega \end{pmatrix}$ (`\eqref{Vghost}`). -/
def ghostCurvatureMatrix (ν Ω g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * ν ^ 2 | 0, 1 => g | 1, 0 => g | 1, 1 => 2 * Ω

theorem ghostCurvatureMatrix_def (ν Ω g : ℝ) :
    ghostCurvatureMatrix ν Ω g = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 * ν ^ 2 | 0, 1 => g | 1, 0 => g | 1, 1 => 2 * Ω := by rfl

@[simp]
theorem ghostCurvatureMatrix_apply (ν Ω g : ℝ) (i j : Fin 2) :
    ghostCurvatureMatrix ν Ω g i j = match i, j with
      | 0, 0 => 2 * ν ^ 2 | 0, 1 => g | 1, 0 => g | 1, 1 => 2 * Ω := by rfl

@[simp]
theorem ghostCurvatureMatrix_isSymm (ν Ω g : ℝ) : (ghostCurvatureMatrix ν Ω g).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem ghostCurvatureMatrix_det (ν Ω g : ℝ) :
    (ghostCurvatureMatrix ν Ω g).det = 4 * ν ^ 2 * Ω - g ^ 2 := by
  rw [Matrix.det_fin_two]; simp only [ghostCurvatureMatrix_apply]; ring

/-- Coupled ghost oscillator potential $V_{\mathrm{gh}}(q) = \frac{1}{2} q^\intercal C q$
(`\eqref{Vghost}`). -/
noncomputable def ghostPotential (ν Ω g : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) q⟫_ℝ

theorem ghostPotential_def (ν Ω g : ℝ) :
    ghostPotential ν Ω g = fun q ↦
      (1 / 2 : ℝ) * ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) q⟫_ℝ :=
  by rfl

@[simp]
theorem ghostPotential_apply (ν Ω g : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ghostPotential ν Ω g q =
      (1 / 2 : ℝ) * ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) q⟫_ℝ :=
  by rfl

theorem ghostPotential_eq_poly (ν Ω g : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ghostPotential ν Ω g q = ν ^ 2 * (q 0) ^ 2 + Ω * (q 1) ^ 2 + g * q 0 * q 1 := by
  rw [ghostPotential_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, ghostCurvatureMatrix_apply,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Coupled ghost oscillator Hamiltonian
$H_{\mathrm{gh}}(q, p) = \frac{1}{2} p^\intercal G p + V_{\mathrm{gh}}(q)$ (`\eqref{Hghost}`). -/
noncomputable def ghostHamiltonian (ν Ω g : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪p, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix p⟫_ℝ +
    ghostPotential ν Ω g q

theorem ghostHamiltonian_def (ν Ω g : ℝ) :
    ghostHamiltonian ν Ω g = fun q p ↦
      (1 / 2 : ℝ) * ⟪p, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix p⟫_ℝ +
        ghostPotential ν Ω g q := by rfl

@[simp]
theorem ghostHamiltonian_apply (ν Ω g : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    ghostHamiltonian ν Ω g q p =
      (1 / 2 : ℝ) * ⟪p, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix p⟫_ℝ +
        ghostPotential ν Ω g q := by rfl

theorem ghostHamiltonian_eq_poly (ν Ω g : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    ghostHamiltonian ν Ω g q p =
      (1 / 2 : ℝ) * ((p 0) ^ 2 - (p 1) ^ 2) +
        ν ^ 2 * (q 0) ^ 2 + Ω * (q 1) ^ 2 + g * q 0 * q 1 := by
  rw [ghostHamiltonian_apply, ghostPotential_eq_poly, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, ghostKineticMatrix_apply,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Classical Hamilton equations for `ghostHamiltonian` (`\eqref{classicaleqm}`):
$\dot q = G p$ and $\dot p = -C q$. -/
theorem ghostHamiltonian_hamilton_eqs {ν Ω g : ℝ} {q p : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsClassicalHamiltonianTraj (ghostHamiltonian ν Ω g) q p ↔
      ∀ t, HasDerivAt q (Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (p t)) t ∧
           HasDerivAt p (-Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) (q t)) t := by
  have hp_grad : ∀ q0 p0 : EuclideanSpace ℝ (Fin 2),
      gradient (fun p' ↦ ghostHamiltonian ν Ω g q0 p') p0 =
        Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix p0 := by
    intro q0 p0
    have h0 := (quad_hasFDerivAt ghostKineticMatrix_isSymm 0 p0).add_const
      (ghostPotential ν Ω g q0)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa [ghostHamiltonian_apply] using h0)).gradient
  have hq_grad : ∀ q0 p0 : EuclideanSpace ℝ (Fin 2),
      gradient (fun q' ↦ ghostHamiltonian ν Ω g q' p0) q0 =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) q0 := by
    intro q0 p0
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) ((1 / 2 : ℝ) *
      ⟪p0, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix p0⟫_ℝ) q0).fun_add
      (quad_hasFDerivAt (ghostCurvatureMatrix_isSymm ν Ω g) 0 q0)
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (by simpa [ghostHamiltonian_apply, ghostPotential_apply] using h0)).gradient
  rw [isClassicalHamiltonianTraj_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hp_grad (q t) (p t), hq_grad (q t) (p t)]

end GhostHamiltonian

section GaussianWavepacketAndRiccati

/-- Real amplitude
$R(q, t) = \mathcal{N}(t)\exp\!\left(-\frac{1}{2\hbar}(q-q_c)^\intercal A(q-q_c)\right)$
of the Gaussian wavepacket (`\eqref{Gaussianpacket}`, `\eqref{WKB}`). -/
noncomputable def gaussianAmplitude (N : ℝ → ℝ) (qc : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  N t * Real.exp
    (-(1 / (2 * hbar)) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ)

theorem gaussianAmplitude_def (N : ℝ → ℝ) (qc : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ) :
    gaussianAmplitude N qc A hbar = fun q t ↦
      N t * Real.exp
        (-(1 / (2 * hbar)) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ) :=
  by rfl

@[simp]
theorem gaussianAmplitude_apply (N : ℝ → ℝ) (qc : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    gaussianAmplitude N qc A hbar q t =
      N t * Real.exp
        (-(1 / (2 * hbar)) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ) :=
  by rfl

theorem gaussianAmplitude_pos {N : ℝ → ℝ} (hN : ∀ t, 0 < N t)
    (qc : ℝ → EuclideanSpace ℝ (Fin 2)) (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 < gaussianAmplitude N qc A hbar q t :=
  mul_pos (hN t) (Real.exp_pos _)

/-- Phase $S(q, t) = -\frac{1}{2}(q-q_c)^\intercal B(q-q_c) + p_c \cdot (q-q_c) + \theta(t)$
of the Gaussian wavepacket (`\eqref{Gaussianpacket}`, `PUBohmian.tex:301-309`). -/
noncomputable def gaussianPhase (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ +
    ⟪pc t, q - qc t⟫_ℝ + θ t

theorem gaussianPhase_def (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) :
    gaussianPhase B qc pc θ = fun q t ↦
      -(1 / 2 : ℝ) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ +
        ⟪pc t, q - qc t⟫_ℝ + θ t := by rfl

@[simp]
theorem gaussianPhase_apply (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    gaussianPhase B qc pc θ q t =
      -(1 / 2 : ℝ) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ +
        ⟪pc t, q - qc t⟫_ℝ + θ t := by rfl

/-- Complex Gaussian wavepacket ansatz (`\eqref{Gaussianpacket}`). -/
noncomputable def gaussianWavepacket (N : ℝ → ℝ)
    (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℂ :=
  (N t : ℂ) * Complex.exp
    (-(1 / (2 * (hbar : ℂ))) *
      ((⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ : ℂ) +
       Complex.I * (⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ : ℂ)) +
     (Complex.I / (hbar : ℂ)) * (⟪pc t, q - qc t⟫_ℝ : ℂ) +
     (Complex.I / (hbar : ℂ)) * (θ t : ℂ))

theorem gaussianWavepacket_def (N : ℝ → ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (hbar : ℝ) :
    gaussianWavepacket N A B qc pc θ hbar = fun q t ↦
      (N t : ℂ) * Complex.exp
        (-(1 / (2 * (hbar : ℂ))) *
          ((⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ : ℂ) +
           Complex.I * (⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ : ℂ)) +
         (Complex.I / (hbar : ℂ)) * (⟪pc t, q - qc t⟫_ℝ : ℂ) +
         (Complex.I / (hbar : ℂ)) * (θ t : ℂ)) := by rfl

@[simp]
theorem gaussianWavepacket_apply (N : ℝ → ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    gaussianWavepacket N A B qc pc θ hbar q t =
      (N t : ℂ) * Complex.exp
        (-(1 / (2 * (hbar : ℂ))) *
          ((⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ : ℂ) +
           Complex.I * (⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ : ℂ)) +
         (Complex.I / (hbar : ℂ)) * (⟪pc t, q - qc t⟫_ℝ : ℂ) +
         (Complex.I / (hbar : ℂ)) * (θ t : ℂ)) := by rfl

theorem gaussianWavepacket_eq_polarWavefunction (N : ℝ → ℝ)
    (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    gaussianWavepacket N A B qc pc θ hbar q t =
      polarWavefunction (gaussianAmplitude N qc A hbar) (gaussianPhase B qc pc θ) hbar q t := by
  rw [gaussianWavepacket_apply, polarWavefunction_apply, gaussianAmplitude_apply,
    gaussianPhase_apply]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  by_cases hh : hbar = 0
  · subst hh; simp
  · have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    field_simp [hhC]; ring

/-- Gaussian centre equations $\dot q_c = G p_c$, $\dot p_c = -C q_c$ (`\eqref{centreequ}`). -/
def IsGaussianCentreSol (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t ∧
       HasDerivAt pc (-Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)) t

theorem isGaussianCentreSol_def (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsGaussianCentreSol G C qc pc =
      (∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t ∧
            HasDerivAt pc (-Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)) t) := by rfl

@[simp]
theorem isGaussianCentreSol_iff {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsGaussianCentreSol G C qc pc ↔
      ∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t ∧
           HasDerivAt pc (-Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)) t := Iff.rfl

theorem isGaussianCentreSol_iff_ghostHamiltonian {ν Ω g : ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc ↔
      IsClassicalHamiltonianTraj (ghostHamiltonian ν Ω g) qc pc :=
  ghostHamiltonian_hamilton_eqs.symm

/-- Complex matrix Riccati equation $\dot K = -i(K G K - C)$ for $K = A + i B$
(`\eqref{Ricatti}`). -/
def IsComplexRiccatiSol (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ t i j,
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun τ ↦ (A τ).map Complex.ofReal + Complex.I • (B τ).map Complex.ofReal
    HasDerivAt (fun τ ↦ K τ i j)
      ((-Complex.I • (K t * G.map Complex.ofReal * K t - C.map Complex.ofReal)) i j) t

theorem isComplexRiccatiSol_def (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    IsComplexRiccatiSol G C A B =
      (∀ t i j,
        let K : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
          fun τ ↦ (A τ).map Complex.ofReal + Complex.I • (B τ).map Complex.ofReal
        HasDerivAt (fun τ ↦ K τ i j)
          ((-Complex.I • (K t * G.map Complex.ofReal * K t - C.map Complex.ofReal)) i j) t) :=
  by rfl

@[simp]
theorem isComplexRiccatiSol_iff {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} :
    IsComplexRiccatiSol G C A B ↔
      ∀ t i j,
        let K : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
          fun τ ↦ (A τ).map Complex.ofReal + Complex.I • (B τ).map Complex.ofReal
        HasDerivAt (fun τ ↦ K τ i j)
          ((-Complex.I • (K t * G.map Complex.ofReal * K t - C.map Complex.ofReal)) i j) t :=
  Iff.rfl

/-- Real split of the matrix Riccati equation (`\eqref{Ricatti}`):
$\dot A = A G B + B G A$ and $\dot B = B G B - A G A + C$. -/
def IsRealRiccatiSol (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ t i j,
    HasDerivAt (fun τ ↦ A τ i j) ((A t * G * B t + B t * G * A t) i j) t ∧
    HasDerivAt (fun τ ↦ B τ i j) ((B t * G * B t - A t * G * A t + C) i j) t

theorem isRealRiccatiSol_def (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    IsRealRiccatiSol G C A B =
      (∀ t i j,
        HasDerivAt (fun τ ↦ A τ i j) ((A t * G * B t + B t * G * A t) i j) t ∧
        HasDerivAt (fun τ ↦ B τ i j) ((B t * G * B t - A t * G * A t + C) i j) t) := by rfl

@[simp]
theorem isRealRiccatiSol_iff {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} :
    IsRealRiccatiSol G C A B ↔
      ∀ t i j,
        HasDerivAt (fun τ ↦ A τ i j) ((A t * G * B t + B t * G * A t) i j) t ∧
        HasDerivAt (fun τ ↦ B τ i j) ((B t * G * B t - A t * G * A t + C) i j) t := Iff.rfl

/-- Equivalence between the complex matrix Riccati equation `\eqref{Ricatti}` and its real/imaginary
split into `(A, B)`. -/
theorem complexRiccati_iff_realRiccati {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} :
    IsComplexRiccatiSol G C A B ↔ IsRealRiccatiSol G C A B := by
  have hrhs : ∀ t i j,
      let K : Matrix (Fin 2) (Fin 2) ℂ :=
        (A t).map Complex.ofReal + Complex.I • (B t).map Complex.ofReal
      (-Complex.I • (K * G.map Complex.ofReal * K - C.map Complex.ofReal)) i j =
        (((A t * G * B t + B t * G * A t) i j : ℝ) : ℂ) +
          Complex.I * (((B t * G * B t - A t * G * A t + C) i j : ℝ) : ℂ) := by
    intro t i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.map_apply, smul_eq_mul, Fin.sum_univ_two]
    apply Complex.ext <;> simp <;> ring
  rw [isComplexRiccatiSol_iff, isRealRiccatiSol_iff]
  refine forall₃_congr fun t i j ↦ ?_
  dsimp only
  rw [hrhs t i j]
  have hK : (fun τ ↦ ((A τ).map Complex.ofReal + Complex.I • (B τ).map Complex.ofReal) i j) =
      fun τ ↦ ((A τ i j : ℝ) : ℂ) + Complex.I * ((B τ i j : ℝ) : ℂ) := by
    funext τ; simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [hK]
  constructor
  · intro h
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, zero_add, Complex.add_im, Complex.mul_im, one_mul] at hre him
    exact ⟨hre, him⟩
  · rintro ⟨hA, hB⟩
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hA).fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hB).const_mul Complex.I)

/-- Phase gradient $\nabla S(q, t) = p_c - B(q - q_c)$ (`\eqref{Bohmtraj-section3}`). -/
theorem gaussianPhase_gradient {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hB : (B t).IsSymm) :
    gradient (fun x ↦ gaussianPhase B qc pc θ x t) q =
      pc t - Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t) := by
  have hfun : (fun x ↦ gaussianPhase B qc pc θ x t) = fun x ↦
      -((1 / 2 : ℝ) * ⟪x - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (x - qc t)⟫_ℝ) +
        ⟪pc t, x - qc t⟫_ℝ + θ t :=
    funext fun x ↦ by simp only [gaussianPhase_apply]; ring
  have h1 := (quad_hasFDerivAt hB (qc t) q).fun_neg
  have h2 : HasFDerivAt (fun x ↦ ⟪pc t, x - qc t⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (pc t)) q := by
    have hlin : (fun x ↦ ⟪pc t, x - qc t⟫_ℝ) =
        fun x ↦ (innerSL ℝ (pc t)) x - (innerSL ℝ (pc t)) (qc t) := by
      ext x; simp [inner_sub_right]
    rw [hlin]
    refine ((innerSL ℝ (pc t)).hasFDerivAt.sub_const _).congr_fderiv ?_
    ext v; simp
  have hS : HasFDerivAt (fun x ↦ gaussianPhase B qc pc θ x t)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (pc t - Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t))) q := by
    rw [hfun]
    refine ((h1.fun_add h2).add_const (θ t)).congr_fderiv ?_
    ext v
    simp only [add_apply, neg_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hS).gradient

/-- Gaussian Bohmian guidance velocity $G \nabla S(q,t) = G(p_c - B(q - q_c))$
(`\eqref{Bohmtraj-section3}`). -/
theorem gaussianBohmian_guidance {G : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hB : (B t).IsSymm) :
    bohmianVelocity G (gaussianPhase B qc pc θ) q t =
      Matrix.toEuclideanCLM (𝕜 := ℝ) G
        (pc t - Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)) := by
  rw [bohmianVelocity_apply, gaussianPhase_gradient hB]

/-- Explicit Gaussian quantum potential
$Q(q,t) = -\frac{1}{2}(q - q_c)^\intercal A G A(q - q_c) + \frac{\hbar}{2}\mathrm{Tr}(G A)$
(`\eqref{exquantumpot}`). -/
noncomputable def gaussianQuantumPotential (G A : Matrix (Fin 2) (Fin 2) ℝ)
    (hbar : ℝ) (qc q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * G * A) (q - qc)⟫_ℝ +
    (hbar / 2) * (G * A).trace

theorem gaussianQuantumPotential_def (G A : Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ) :
    gaussianQuantumPotential G A hbar = fun qc q ↦
      -(1 / 2 : ℝ) * ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * G * A) (q - qc)⟫_ℝ +
        (hbar / 2) * (G * A).trace := by rfl

@[simp]
theorem gaussianQuantumPotential_apply (G A : Matrix (Fin 2) (Fin 2) ℝ)
    (hbar : ℝ) (qc q : EuclideanSpace ℝ (Fin 2)) :
    gaussianQuantumPotential G A hbar qc q =
      -(1 / 2 : ℝ) * ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * G * A) (q - qc)⟫_ℝ +
        (hbar / 2) * (G * A).trace := by rfl

private lemma gaussianAmplitude_gradient {N : ℝ → ℝ} {qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {hbar : ℝ}
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (hA : (A t).IsSymm) :
    gradient (fun x ↦ gaussianAmplitude N qc A hbar x t) q =
      (-(1 / hbar) * gaussianAmplitude N qc A hbar q t) •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    -(1 / hbar) * ((1 / 2 : ℝ) * ⟪x - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (x - qc t)⟫_ℝ)
  have hφ : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (-(1 / hbar) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t))) q := by
    convert (quad_hasFDerivAt hA (qc t) q).const_mul (-(1 / hbar)) using 1
    simp [map_smul]
  have hR : HasFDerivAt (fun x ↦ gaussianAmplitude N qc A hbar x t)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((-(1 / hbar) * gaussianAmplitude N qc A hbar q t) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t))) q := by
    have heq : (fun x ↦ gaussianAmplitude N qc A hbar x t) = fun x ↦ N t * Real.exp (φ x) :=
      funext fun x ↦ by simp only [gaussianAmplitude_apply, φ]; ring_nf
    rw [heq]
    convert (hφ.exp.const_mul (N t)) using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
      gaussianAmplitude_apply, φ, real_inner_smul_left]
    ring_nf
  exact (hasGradientAt_iff_hasFDerivAt.mpr hR).gradient

private lemma gaussian_contDiff_R {N : ℝ → ℝ} {qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {hbar : ℝ} (t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ gaussianAmplitude N qc A hbar x t) := by
  have heq : (fun x ↦ gaussianAmplitude N qc A hbar x t) = fun x ↦ N t * Real.exp (-(1 / hbar) *
      ((1 / 2 : ℝ) * ⟪x - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (x - qc t)⟫_ℝ)) :=
    funext fun x ↦ by simp only [gaussianAmplitude_apply]; ring_nf
  rw [heq]
  exact contDiff_const.mul (contDiff_const.mul (quad_contDiff (A t) (qc t))).exp

private lemma gaussian_contDiff_S {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} (t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ gaussianPhase B qc pc θ x t) := by
  have heq : (fun x ↦ gaussianPhase B qc pc θ x t) = fun x ↦
      -((1 / 2 : ℝ) * ⟪x - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (x - qc t)⟫_ℝ) +
        ⟪pc t, x - qc t⟫_ℝ + θ t :=
    funext fun x ↦ by simp only [gaussianPhase_apply]; ring
  rw [heq]
  exact ((quad_contDiff (B t) (qc t)).neg.add
    (contDiff_const.inner (𝕜 := ℝ) (contDiff_id.sub contDiff_const))).add contDiff_const

/-- Quantum potential of the Gaussian wavepacket (`\eqref{exquantumpot}`). -/
theorem quantumPotential_gaussianAmplitude {G : Matrix (Fin 2) (Fin 2) ℝ}
    {N : ℝ → ℝ} {qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {hbar : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hA : (A t).IsSymm) (hN : 0 < N t) (hhbar : hbar ≠ 0) :
    quantumPotential G hbar (gaussianAmplitude N qc A hbar) q t =
      gaussianQuantumPotential G (A t) hbar (qc t) q := by
  let R := gaussianAmplitude N qc A hbar
  have hRdiff : Differentiable ℝ (fun x ↦ R x t) :=
    (gaussian_contDiff_R t).differentiable (by decide)
  have hkin_eq : kineticDivGradR G (fun x ↦ R x t) q =
      euclidDiv (fun x ↦ (-(1 / hbar) * R x t) •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (G * A t) (x - qc t)) q := by
    rw [kineticDivGradR_eq_euclidDiv G hRdiff]
    congr 1; funext x
    rw [gaussianAmplitude_gradient x t hA, map_smul, map_mul, mul_apply_eq_comp]
  have hgrad_f : gradient (fun x ↦ -(1 / hbar) * R x t) q =
      -(1 / hbar) • gradient (fun x ↦ R x t) q := by
    have h0 := (hasGradientAt_iff_hasFDerivAt.mp (hRdiff q).hasGradientAt).const_mul (-(1 / hbar))
    rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).map_smul] at h0
    exact (hasGradientAt_iff_hasFDerivAt.mpr h0).gradient
  rw [quantumPotential_apply, hkin_eq, euclidDiv_mul_linear_shift (hRdiff.const_mul _) (G * A t),
    hgrad_f, gaussianAmplitude_gradient q t hA, real_inner_smul_left, real_inner_smul_left]
  have hquad : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (G * A t) (q - qc t)⟫_ℝ =
      ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t * G * A t) (q - qc t)⟫_ℝ := by
    rw [← symm_inner_toEuclideanCLM hA]
    simp only [mul_assoc, map_mul, mul_apply_eq_comp]
  rw [hquad, gaussianQuantumPotential_apply]
  have hRne : R q t ≠ 0 := (gaussianAmplitude_pos (fun _ ↦ hN) qc A hbar q t).ne'
  field_simp [hhbar, hRne]
  ring

private lemma gaussian_time_diff_R {N : ℝ → ℝ} {qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {hbar : ℝ} (hA : ∀ τ, (A τ).IsSymm)
    {t N' : ℝ} {qc' : EuclideanSpace ℝ (Fin 2)} {A' : Matrix (Fin 2) (Fin 2) ℝ}
    (hN' : HasDerivAt N N' t) (hqc' : HasDerivAt qc qc' t)
    (hA' : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' i j) t)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ gaussianAmplitude N qc A hbar q τ)
      (N' * Real.exp (-(1 / (2 * hbar)) *
          ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ) +
        gaussianAmplitude N qc A hbar q t * (-(1 / (2 * hbar)) *
          (2 * ⟪-qc', Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ +
           ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) A' (q - qc t)⟫_ℝ))) t := by
  have hu : HasDerivAt (fun τ ↦ q - qc τ) (-qc') t := by
    simpa using (hasDerivAt_const t q).fun_sub hqc'
  have hexp := ((hasDerivAt_quad_form hA hA' hu).const_mul (-(1 / (2 * hbar)))).exp
  refine (hN'.fun_mul hexp).congr_deriv ?_
  simp only [gaussianAmplitude_apply]; ring

private lemma gaussian_time_diff_S {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} (hB : ∀ τ, (B τ).IsSymm)
    {t θ' : ℝ} {qc' pc' : EuclideanSpace ℝ (Fin 2)} {B' : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ' : HasDerivAt θ θ' t) (hqc' : HasDerivAt qc qc' t) (hpc' : HasDerivAt pc pc' t)
    (hB' : ∀ i j, HasDerivAt (fun τ ↦ B τ i j) (B' i j) t)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ gaussianPhase B qc pc θ q τ)
      (⟪qc', Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) B' (q - qc t)⟫_ℝ +
        ⟪pc', q - qc t⟫_ℝ - ⟪pc t, qc'⟫_ℝ + θ') t := by
  have hu : HasDerivAt (fun τ ↦ q - qc τ) (-qc') t := by
    simpa using (hasDerivAt_const t q).fun_sub hqc'
  have hS := (((hasDerivAt_quad_form hB hB' hu).const_mul (-(1 / 2 : ℝ))).fun_add
    (hpc'.inner (𝕜 := ℝ) hu)).fun_add hθ'
  refine hS.congr_deriv ?_
  simp only [inner_neg_left, inner_neg_right]; ring

private lemma gaussian_continuity_identity {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm)
    {N : ℝ → ℝ} {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {θ : ℝ → ℝ} {hbar : ℝ} (hhbar : hbar ≠ 0)
    (hA : ∀ τ, (A τ).IsSymm) (hB : ∀ τ, (B τ).IsSymm) (hN_pos : ∀ τ, 0 < N τ)
    {t N' : ℝ} {qc' : EuclideanSpace ℝ (Fin 2)} {A' : Matrix (Fin 2) (Fin 2) ℝ}
    (hN' : HasDerivAt N N' t) (hqc' : HasDerivAt qc qc' t)
    (hA' : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' i j) t)
    (q : EuclideanSpace ℝ (Fin 2)) :
    timeDerivR (probDensity (gaussianAmplitude N qc A hbar)) q t +
        euclidDiv (fun x ↦ probCurrent G (gaussianAmplitude N qc A hbar)
          (gaussianPhase B qc pc θ) x t) q =
      (gaussianAmplitude N qc A hbar q t) ^ 2 *
        ((2 * N' / N t - (G * B t).trace) +
          (2 / hbar) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)
            (qc' - Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), q - qc t⟫_ℝ +
          (1 / hbar) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
            (-A' + A t * G * B t + B t * G * A t) (q - qc t)⟫_ℝ) := by
  let R := gaussianAmplitude N qc A hbar
  let S := gaussianPhase B qc pc θ
  let u := q - qc t
  have hR_deriv := gaussian_time_diff_R (hbar := hbar) hA hN' hqc' hA' q
  have htd : timeDerivR (probDensity R) q t =
      2 * (R q t) ^ 2 * (N' / N t + (1 / hbar) * ⟪qc', Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) u⟫_ℝ -
        (1 / (2 * hbar)) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A' u⟫_ℝ) := by
    have hp : (fun τ ↦ probDensity R q τ) = fun τ ↦ R q τ * R q τ :=
      funext fun τ ↦ by simp [probDensity_apply, sq]
    rw [timeDerivR_apply, hp, (hR_deriv.fun_mul hR_deriv).deriv]
    have hNne : N t ≠ 0 := (hN_pos t).ne'
    dsimp only [R, u]
    rw [inner_neg_left, gaussianAmplitude_apply]
    field_simp [hNne, hhbar]
    ring
  have hRdiff : Differentiable ℝ (fun x ↦ R x t) :=
    (gaussian_contDiff_R t).differentiable (by decide)
  have hcur : (fun x ↦ probCurrent G R S x t) = fun x ↦ (R x t) ^ 2 •
      (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (G * B t) (x - qc t)) := by
    funext x
    rw [probCurrent_apply, gaussianPhase_gradient (hB t), map_sub, map_mul, mul_apply_eq_comp]
  have hdiv : euclidDiv (fun x ↦ probCurrent G R S x t) q =
      (R q t) ^ 2 * (-(G * B t).trace -
        (2 / hbar) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), u⟫_ℝ +
        (1 / hbar) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t * G * B t + B t * G * A t) u⟫_ℝ) := by
    rw [hcur, euclidDiv_sq_mul_affine hRdiff _ (G * B t) (qc t) q,
      gaussianAmplitude_gradient q t (hA t), real_inner_smul_left, inner_sub_right]
    have h1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) u,
          Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), u⟫_ℝ := by
      rw [real_inner_comm, symm_inner_toEuclideanCLM (hA t)]
    have h2 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) u,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (G * B t) u⟫_ℝ =
        (1 / 2 : ℝ) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t * G * B t + B t * G * A t) u⟫_ℝ := by
      have hL : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) u,
            Matrix.toEuclideanCLM (𝕜 := ℝ) (G * B t) u⟫_ℝ =
          ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t * G * B t) u⟫_ℝ := by
        rw [← symm_inner_toEuclideanCLM (hA t)]
        simp only [mul_assoc, map_mul, mul_apply_eq_comp]
      have hR : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t * G * A t) u⟫_ℝ =
          ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t * G * B t) u⟫_ℝ := by
        have hT : (B t * G * A t)ᵀ = A t * G * B t := by
          simp only [Matrix.transpose_mul, (hA t).eq, hG.eq, (hB t).eq, mul_assoc]
        calc ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t * G * A t) u⟫_ℝ
            = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t * G * A t)ᵀ u, u⟫_ℝ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
                ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t * G * B t) u⟫_ℝ := by
              rw [hT, real_inner_comm]
      rw [map_add, add_apply, inner_add_right, hL, hR]; ring
    rw [h1, h2]; ring
  rw [htd, hdiv, symm_inner_toEuclideanCLM (hA t) qc' u]
  change _ = (R q t) ^ 2 * ((2 * N' / N t - (G * B t).trace) +
    (2 / hbar) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)
      (qc' - Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), u⟫_ℝ +
    (1 / hbar) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (-A' + A t * G * B t + B t * G * A t) u⟫_ℝ)
  simp only [map_add, map_sub, map_neg, add_apply, neg_apply, inner_add_right, inner_sub_left,
    inner_neg_right]
  ring

private lemma gaussian_qhj_identity {G C : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm)
    (hC : C.IsSymm) {N θ : ℝ → ℝ} {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {hbar : ℝ} (hhbar : hbar ≠ 0)
    (hA : ∀ τ, (A τ).IsSymm) (hB : ∀ τ, (B τ).IsSymm) (hN_pos : ∀ τ, 0 < N τ)
    {t θ' : ℝ} {qc' pc' : EuclideanSpace ℝ (Fin 2)} {B' : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ' : HasDerivAt θ θ' t) (hqc' : HasDerivAt qc qc' t) (hpc' : HasDerivAt pc pc' t)
    (hB' : ∀ i j, HasDerivAt (fun τ ↦ B τ i j) (B' i j) t)
    (q : EuclideanSpace ℝ (Fin 2)) :
    timeDerivR (gaussianPhase B qc pc θ) q t +
        (1 / 2 : ℝ) * ⟪gradient (fun x ↦ gaussianPhase B qc pc θ x t) q,
          Matrix.toEuclideanCLM (𝕜 := ℝ) G
            (gradient (fun x ↦ gaussianPhase B qc pc θ x t) q)⟫_ℝ +
        ((1 / 2 : ℝ) * ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) C q⟫_ℝ) +
        quantumPotential G hbar (gaussianAmplitude N qc A hbar) q t =
      (θ' - ⟪pc t, qc'⟫_ℝ +
          (1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)⟫_ℝ +
          (hbar / 2) * (G * A t).trace) +
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t)
            (qc' - Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) +
          (pc' + Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)), q - qc t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (-B' + B t * G * B t - A t * G * A t + C) (q - qc t)⟫_ℝ := by
  let S := gaussianPhase B qc pc θ
  let u := q - qc t
  have htd : timeDerivR S q t =
      ⟪qc', Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) u⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) B' u⟫_ℝ +
        ⟪pc', u⟫_ℝ - ⟪pc t, qc'⟫_ℝ + θ' := by
    rw [timeDerivR_apply, (gaussian_time_diff_S hB hθ' hqc' hpc' hB' q).deriv]
  have hgrad : (1 / 2 : ℝ) * ⟪gradient (fun x ↦ S x t) q,
        Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ -
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), u⟫_ℝ +
        (1 / 2 : ℝ) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t * G * B t) u⟫_ℝ := by
    rw [gaussianPhase_gradient (hB t)]
    change (1 / 2 : ℝ) * ⟪pc t - Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) u,
        Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t - Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) u)⟫_ℝ = _
    rw [map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ) G), inner_sub_left, inner_sub_right,
      inner_sub_right]
    have h1 : ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) u)⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), u⟫_ℝ := by
      rw [symm_inner_toEuclideanCLM hG, symm_inner_toEuclideanCLM (hB t)]
    have h2 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) u,
          Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), u⟫_ℝ := by
      rw [← symm_inner_toEuclideanCLM (hB t) u, real_inner_comm]
    have h3 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) u,
          Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) u)⟫_ℝ =
        ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t * G * B t) u⟫_ℝ := by
      rw [← symm_inner_toEuclideanCLM (hB t) u]
      simp only [mul_assoc, map_mul, mul_apply_eq_comp]
    rw [h1, h2, h3]
    ring
  have hV : (1 / 2 : ℝ) * ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) C q⟫_ℝ =
      (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)⟫_ℝ +
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t), u⟫_ℝ +
        (1 / 2 : ℝ) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) C u⟫_ℝ := by
    conv_lhs => rw [show q = u + qc t by simp [u], map_add, inner_add_left, inner_add_right,
      inner_add_right]
    have hcu : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t), u⟫_ℝ := real_inner_comm _ _
    rw [symm_inner_toEuclideanCLM hC (qc t) u, hcu]
    ring
  rw [htd, hgrad, hV, quantumPotential_gaussianAmplitude (hA t) (hN_pos t) hhbar,
    gaussianQuantumPotential_apply, symm_inner_toEuclideanCLM (hB t) qc' u]
  have hqfold : q - qc t = u := rfl
  change _ = _ +
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B t)
        (qc' - Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) +
      (pc' + Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)), u⟫_ℝ +
    (1 / 2 : ℝ) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (-B' + B t * G * B t - A t * G * A t + C) u⟫_ℝ
  simp only [hqfold, map_add, map_sub, map_neg, add_apply, sub_apply, neg_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_right]
  ring

/-- **Sufficiency of Gaussian ODEs (`PUBohmian.tex:263-288`, `\eqref{centreequ}`,
`\eqref{Ricatti}`):** if the centre `(qc, pc)`, width/chirp `(A, B)`, normalisation `N`, and
phase `θ` satisfy the centre Hamiltonian ODEs, real Riccati equations, and scalar normalization and
phase equations, then the Gaussian wavepacket solves the ghost Schrödinger equation
`\eqref{SchroedingerGhost}`. -/
theorem gaussianWavepacket_schrodinger_of_odes
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm) {ν Ω g hbar : ℝ} (hhbar : 0 < hbar)
    {N θ : ℝ → ℝ} {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t, (A t).IsSymm) (hB : ∀ t, (B t).IsSymm) (hN_pos : ∀ t, 0 < N t)
    (hcentre : IsGaussianCentreSol G (ghostCurvatureMatrix ν Ω g) qc pc)
    (hriccati : IsRealRiccatiSol G (ghostCurvatureMatrix ν Ω g) A B)
    (hN : ∀ t, HasDerivAt N ((1 / 2 : ℝ) * (G * B t).trace * N t) t)
    (hθ : ∀ t, HasDerivAt θ
      ((1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ -
       (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
         (ghostCurvatureMatrix ν Ω g) (qc t)⟫_ℝ -
       (hbar / 2) * (G * A t).trace) t) :
    IsSchrodingerSol G (ghostPotential ν Ω g) hbar (gaussianWavepacket N A B qc pc θ hbar) := by
  have hpol : gaussianWavepacket N A B qc pc θ hbar =
      polarWavefunction (gaussianAmplitude N qc A hbar) (gaussianPhase B qc pc θ) hbar :=
    funext fun q ↦ funext fun t ↦ gaussianWavepacket_eq_polarWavefunction N A B qc pc θ hbar q t
  rw [hpol, polarWavefunction_schrodinger_iff_continuity_qhj hG hhbar.ne'
    (fun q t ↦ gaussianAmplitude_pos hN_pos qc A hbar q t)]
  · rw [satisfiesContinuityEq_iff, satisfiesQHJ_iff]
    refine ⟨fun q t ↦ ?_, fun q t ↦ ?_⟩
    · rw [gaussian_continuity_identity hG hhbar.ne' hA hB hN_pos (hN t) (hcentre t).1
        (fun i j ↦ (hriccati t i j).1) q]
      have hNne : N t ≠ 0 := (hN_pos t).ne'
      have h1 : 2 * ((1 / 2 : ℝ) * (G * B t).trace * N t) / N t - (G * B t).trace = 0 := by
        field_simp [hNne]; ring
      have h3 : -(A t * G * B t + B t * G * A t) + A t * G * B t + B t * G * A t = 0 := by abel
      rw [h1, sub_self, h3]; simp
    · rw [ghostPotential_apply, gaussian_qhj_identity hG (ghostCurvatureMatrix_isSymm ν Ω g)
        hhbar.ne' hA hB hN_pos (hθ t) (hcentre t).1 (hcentre t).2 (fun i j ↦ (hriccati t i j).2) q]
      have h4 : -(B t * G * B t - A t * G * A t + ghostCurvatureMatrix ν Ω g) +
          B t * G * B t - A t * G * A t + ghostCurvatureMatrix ν Ω g = 0 := by abel
      rw [sub_self, neg_add_cancel, h4]; simp; ring
  · intro q t
    exact (gaussian_time_diff_R (hbar := hbar) hA (hN t) (hcentre t).1
      (fun i j ↦ (hriccati t i j).1) q).differentiableAt
  · intro q t
    exact (gaussian_time_diff_S hB (hθ t) (hcentre t).1 (hcentre t).2
      (fun i j ↦ (hriccati t i j).2) q).differentiableAt
  · exact fun t ↦ gaussian_contDiff_R t
  · exact fun t ↦ gaussian_contDiff_S t

private lemma symm_sandwich {M1 M2 : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : M1.IsSymm) (h2 : M2.IsSymm) : (M1 * M2 * M1).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, h1.eq, h2.eq, mul_assoc]

/-- **Necessity of Gaussian ODEs (`PUBohmian.tex:263-288`, `\eqref{centreequ}`,
`\eqref{Ricatti}`):**
if a differentiable Gaussian wavepacket with nondegenerate symmetric width matrix `(A t).det ≠ 0`
and positive amplitude `N t > 0` solves the ghost Schrödinger equation, then its parameters satisfy
the classical centre equations `\eqref{centreequ}`, Riccati equations `\eqref{Ricatti}`, and
normalization and phase ODEs. -/
theorem gaussianWavepacket_schrodinger_implies_odes
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm) {ν Ω g hbar : ℝ} (hhbar : 0 < hbar)
    {N θ : ℝ → ℝ} {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t, (A t).IsSymm) (hB : ∀ t, (B t).IsSymm)
    (hN_pos : ∀ t, 0 < N t) (hA_det : ∀ t, (A t).det ≠ 0)
    (hN_diff : Differentiable ℝ N) (hθ_diff : Differentiable ℝ θ)
    (hqc_diff : Differentiable ℝ qc) (hpc_diff : Differentiable ℝ pc)
    (hA_diff : ∀ i j, Differentiable ℝ (fun t ↦ A t i j))
    (hB_diff : ∀ i j, Differentiable ℝ (fun t ↦ B t i j))
    (hsol : IsSchrodingerSol G (ghostPotential ν Ω g) hbar
      (gaussianWavepacket N A B qc pc θ hbar)) :
    IsGaussianCentreSol G (ghostCurvatureMatrix ν Ω g) qc pc ∧
    IsRealRiccatiSol G (ghostCurvatureMatrix ν Ω g) A B ∧
    (∀ t, HasDerivAt N ((1 / 2 : ℝ) * (G * B t).trace * N t) t) ∧
    (∀ t, HasDerivAt θ
      ((1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ -
       (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
         (ghostCurvatureMatrix ν Ω g) (qc t)⟫_ℝ -
       (hbar / 2) * (G * A t).trace) t) := by
  let C := ghostCurvatureMatrix ν Ω g
  have hC : C.IsSymm := ghostCurvatureMatrix_isSymm ν Ω g
  have hpol : gaussianWavepacket N A B qc pc θ hbar =
      polarWavefunction (gaussianAmplitude N qc A hbar) (gaussianPhase B qc pc θ) hbar :=
    funext fun q ↦ funext fun t ↦ gaussianWavepacket_eq_polarWavefunction N A B qc pc θ hbar q t
  rw [hpol, polarWavefunction_schrodinger_iff_continuity_qhj hG hhbar.ne'
    (fun q t ↦ gaussianAmplitude_pos hN_pos qc A hbar q t)] at hsol
  · rcases hsol with ⟨hcont, hqhj⟩
    rw [satisfiesContinuityEq_iff] at hcont
    rw [satisfiesQHJ_iff] at hqhj
    have hcont_ex : ∀ t,
        HasDerivAt N ((1 / 2 : ℝ) * (G * B t).trace * N t) t ∧
        HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t ∧
        (∀ i j, HasDerivAt (fun τ ↦ A τ i j) ((A t * G * B t + B t * G * A t) i j) t) := by
      intro t
      let A' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ deriv (fun τ ↦ A τ i j) t
      have hA'd : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' i j) t :=
        fun i j ↦ (hA_diff i j t).hasDerivAt
      have hA's : A'.IsSymm := isSymm_entrywise_deriv hA
      have hMs : ((1 / hbar) • (-A' + A t * G * B t + B t * G * A t)).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_add,
          Matrix.transpose_neg, hA's.eq]
        simp only [Matrix.transpose_mul, (hA t).eq, hG.eq, (hB t).eq, mul_assoc]
        abel_nf
      have hpoly : ∀ u : EuclideanSpace ℝ (Fin 2),
          (2 * deriv N t / N t - (G * B t).trace) +
            ⟪(2 / hbar) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)
              (deriv qc t - Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)), u⟫_ℝ +
            ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ)
              ((1 / hbar) • (-A' + A t * G * B t + B t * G * A t)) u⟫_ℝ = 0 := by
        intro u
        have hq := hcont (u + qc t) t
        rw [gaussian_continuity_identity hG hhbar.ne' hA hB hN_pos (hN_diff t).hasDerivAt
          (hqc_diff t).hasDerivAt hA'd (u + qc t)] at hq
        have hRsq : (gaussianAmplitude N qc A hbar (u + qc t) t) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (gaussianAmplitude_pos hN_pos qc A hbar (u + qc t) t).ne'
        have hq0 := (mul_eq_zero.mp hq).resolve_left hRsq
        simpa only [add_sub_cancel_right, map_smul, smul_apply, real_inner_smul_left,
          real_inner_smul_right] using hq0
      obtain ⟨hc0, hv0, hM0⟩ := symm_quadratic_poly_eq_zero hMs hpoly
      have hNne : N t ≠ 0 := (hN_pos t).ne'
      have hN_dot : deriv N t = (1 / 2 : ℝ) * (G * B t).trace * N t := by
        field_simp [hNne] at hc0 ⊢; linarith
      have hqc_dot : deriv qc t = Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t) :=
        sub_eq_zero.mp (euclideanCLM_injective_of_det_ne_zero (hA_det t)
          (smul_eq_zero.mp hv0 |>.resolve_left (div_ne_zero two_ne_zero hhbar.ne')))
      have hA_dot : A' = A t * G * B t + B t * G * A t := by
        have hM1 := smul_eq_zero.mp hM0 |>.resolve_left (one_div_ne_zero hhbar.ne')
        rw [add_assoc, neg_add_eq_zero] at hM1
        exact hM1
      refine ⟨(hN_diff t).hasDerivAt.congr_deriv hN_dot,
        (hqc_diff t).hasDerivAt.congr_deriv hqc_dot, fun i j ↦ ?_⟩
      have hAij := hA'd i j; rwa [hA_dot] at hAij
    have hqhj_ex : ∀ t,
        HasDerivAt pc (-Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)) t ∧
        (∀ i j, HasDerivAt (fun τ ↦ B τ i j) ((B t * G * B t - A t * G * A t + C) i j) t) ∧
        HasDerivAt θ
          ((1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ -
           (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)⟫_ℝ -
           (hbar / 2) * (G * A t).trace) t := by
      intro t
      let B' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ deriv (fun τ ↦ B τ i j) t
      have hB'd : ∀ i j, HasDerivAt (fun τ ↦ B τ i j) (B' i j) t :=
        fun i j ↦ (hB_diff i j t).hasDerivAt
      have hMs : ((1 / 2 : ℝ) • (-B' + B t * G * B t - A t * G * A t + C)).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
          Matrix.transpose_add, Matrix.transpose_neg, (isSymm_entrywise_deriv hB (t := t)).eq,
          (symm_sandwich (hB t) hG).eq, (symm_sandwich (hA t) hG).eq, hC.eq]
      have hpoly : ∀ u : EuclideanSpace ℝ (Fin 2),
          (deriv θ t - ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ +
              (1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ +
              (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)⟫_ℝ +
              (hbar / 2) * (G * A t).trace) +
            ⟪deriv pc t + Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t), u⟫_ℝ +
            ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ)
              ((1 / 2 : ℝ) • (-B' + B t * G * B t - A t * G * A t + C)) u⟫_ℝ = 0 := by
        intro u
        have hq := hqhj (u + qc t) t
        change timeDerivR (gaussianPhase B qc pc θ) (u + qc t) t +
            (1 / 2 : ℝ) * ⟪gradient (fun x ↦ gaussianPhase B qc pc θ x t) (u + qc t),
              Matrix.toEuclideanCLM (𝕜 := ℝ) G
                (gradient (fun x ↦ gaussianPhase B qc pc θ x t) (u + qc t))⟫_ℝ +
            ((1 / 2 : ℝ) * ⟪u + qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) C (u + qc t)⟫_ℝ) +
            quantumPotential G hbar (gaussianAmplitude N qc A hbar) (u + qc t) t = 0 at hq
        rw [gaussian_qhj_identity hG hC hhbar.ne' hA hB hN_pos (hθ_diff t).hasDerivAt
          (hcont_ex t).2.1 (hpc_diff t).hasDerivAt hB'd (u + qc t)] at hq
        simpa only [sub_self, map_zero, zero_add, add_sub_cancel_right, map_smul, smul_apply,
          real_inner_smul_right] using hq
      obtain ⟨hc0, hv0, hM0⟩ := symm_quadratic_poly_eq_zero hMs hpoly
      have hB_dot : B' = B t * G * B t - A t * G * A t + C := by
        have hM1 := smul_eq_zero.mp hM0 |>.resolve_left (one_div_ne_zero two_ne_zero)
        rw [show -B' + B t * G * B t - A t * G * A t + C =
          -B' + (B t * G * B t - A t * G * A t + C) by abel, neg_add_eq_zero] at hM1
        exact hM1
      refine ⟨(hpc_diff t).hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_left hv0),
        fun i j ↦ ?_, (hθ_diff t).hasDerivAt.congr_deriv (by linarith)⟩
      have hBij := hB'd i j; rwa [hB_dot] at hBij
    exact ⟨fun t ↦ ⟨(hcont_ex t).2.1, (hqhj_ex t).1⟩,
      fun t i j ↦ ⟨(hcont_ex t).2.2 i j, (hqhj_ex t).2.1 i j⟩,
      fun t ↦ (hcont_ex t).1, fun t ↦ (hqhj_ex t).2.2⟩
  · intro q t
    exact (gaussian_time_diff_R (hbar := hbar) hA (hN_diff t).hasDerivAt
      (hqc_diff t).hasDerivAt (fun i j ↦ (hA_diff i j t).hasDerivAt) q).differentiableAt
  · intro q t
    exact (gaussian_time_diff_S hB (hθ_diff t).hasDerivAt (hqc_diff t).hasDerivAt
      (hpc_diff t).hasDerivAt (fun i j ↦ (hB_diff i j t).hasDerivAt) q).differentiableAt
  · exact fun t ↦ gaussian_contDiff_R t
  · exact fun t ↦ gaussian_contDiff_S t

/-- Positive-definite corollary of `gaussianWavepacket_schrodinger_implies_odes`: normalizable
Gaussian states (`A t` positive definite) automatically satisfy symmetry and invertibility. -/
theorem gaussianWavepacket_schrodinger_implies_odes_of_posDef
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm) {ν Ω g hbar : ℝ} (hhbar : 0 < hbar)
    {N θ : ℝ → ℝ} {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA_pd : ∀ t, (A t).PosDef) (hB : ∀ t, (B t).IsSymm) (hN_pos : ∀ t, 0 < N t)
    (hN_diff : Differentiable ℝ N) (hθ_diff : Differentiable ℝ θ)
    (hqc_diff : Differentiable ℝ qc) (hpc_diff : Differentiable ℝ pc)
    (hA_diff : ∀ i j, Differentiable ℝ (fun t ↦ A t i j))
    (hB_diff : ∀ i j, Differentiable ℝ (fun t ↦ B t i j))
    (hsol : IsSchrodingerSol G (ghostPotential ν Ω g) hbar
      (gaussianWavepacket N A B qc pc θ hbar)) :
    IsGaussianCentreSol G (ghostCurvatureMatrix ν Ω g) qc pc ∧
    IsRealRiccatiSol G (ghostCurvatureMatrix ν Ω g) A B ∧
    (∀ t, HasDerivAt N ((1 / 2 : ℝ) * (G * B t).trace * N t) t) ∧
    (∀ t, HasDerivAt θ
      ((1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)⟫_ℝ -
       (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
         (ghostCurvatureMatrix ν Ω g) (qc t)⟫_ℝ -
       (hbar / 2) * (G * A t).trace) t) :=
  gaussianWavepacket_schrodinger_implies_odes hG hhbar
    (fun t ↦ (hA_pd t).isHermitian.eq) hB hN_pos (fun t ↦ (hA_pd t).det_pos.ne')
    hN_diff hθ_diff hqc_diff hpc_diff hA_diff hB_diff hsol

end GaussianWavepacketAndRiccati

section InternalBohmianDiagnostics

/-- Deviation $u(t) := q_B(t) - q_c(t)$ of a Bohmian trajectory from the Gaussian packet centre
(`PUBohmian.tex:327`). -/
def internalDeviation (qB qc : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := qB t - qc t

theorem internalDeviation_def (qB qc : ℝ → EuclideanSpace ℝ (Fin 2)) :
    internalDeviation qB qc = fun t ↦ qB t - qc t := by rfl

@[simp]
theorem internalDeviation_apply (qB qc : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    internalDeviation qB qc t = qB t - qc t := by rfl

/-- Quantum--classical separation $\Delta(t) := q_B(t) - q_{\mathrm{cl}}(t)$
(`PUBohmian.tex:331`). -/
def quantumClassicalSep (qB qcl : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := qB t - qcl t

theorem quantumClassicalSep_def (qB qcl : ℝ → EuclideanSpace ℝ (Fin 2)) :
    quantumClassicalSep qB qcl = fun t ↦ qB t - qcl t := by rfl

@[simp]
theorem quantumClassicalSep_apply (qB qcl : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    quantumClassicalSep qB qcl t = qB t - qcl t := by rfl

/-- Internal Bohmian flow matrix $M(t) := -G B(t)$ (`\eqref{Mmatrix}`). -/
def internalFlowMatrix (G : Matrix (Fin 2) (Fin 2) ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := -(G * B t)

theorem internalFlowMatrix_def (G : Matrix (Fin 2) (Fin 2) ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    internalFlowMatrix G B = fun t ↦ -(G * B t) := by rfl

@[simp]
theorem internalFlowMatrix_apply (G : Matrix (Fin 2) (Fin 2) ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    internalFlowMatrix G B t = -(G * B t) := by rfl

/-- Symmetric part $S_M(t) := \frac{1}{2}(M(t) + M^\intercal(t))$ (`\eqref{SMmatrix}`). -/
noncomputable def internalSymPart (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (M t + (M t)ᵀ)

theorem internalSymPart_def (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    internalSymPart M = fun t ↦ (1 / 2 : ℝ) • (M t + (M t)ᵀ) := by rfl

@[simp]
theorem internalSymPart_apply (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    internalSymPart M t = (1 / 2 : ℝ) • (M t + (M t)ᵀ) := by rfl

theorem internalSymPart_isSymm (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (internalSymPart M t).IsSymm := by
  ext i j; simp [internalSymPart_apply]; ring

/-- Antisymmetric part $A_M(t) := \frac{1}{2}(M(t) - M^\intercal(t))$ governing rotational
components without changing `‖u(t)‖` (`PUBohmian.tex:356`). -/
noncomputable def internalAntisymPart (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (M t - (M t)ᵀ)

theorem internalAntisymPart_def (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    internalAntisymPart M = fun t ↦ (1 / 2 : ℝ) • (M t - (M t)ᵀ) := by rfl

@[simp]
theorem internalAntisymPart_apply (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    internalAntisymPart M t = (1 / 2 : ℝ) • (M t - (M t)ᵀ) := by rfl

theorem internalFlowMatrix_eq_sym_add_antisym (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    M t = internalSymPart M t + internalAntisymPart M t := by
  ext i j
  simp only [Matrix.add_apply, internalSymPart_apply, internalAntisymPart_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem internalAntisymPart_quad_eq_zero (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (internalAntisymPart M t) v⟫_ℝ = 0 := by
  rw [internalAntisymPart_apply, map_smul, smul_apply, inner_smul_right, map_sub, sub_apply,
    inner_sub_right]
  have hT : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (M t)ᵀ v⟫_ℝ =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (M t) v⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [hT, sub_self, mul_zero]

/-- Curvature mismatch $\Lambda(t) := C - A(t) G A(t)$ (`\eqref{intersecord}`). -/
def curvatureMismatch (C G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := C - A t * G * A t

theorem curvatureMismatch_def (C G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    curvatureMismatch C G A = fun t ↦ C - A t * G * A t := by rfl

@[simp]
theorem curvatureMismatch_apply (C G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    curvatureMismatch C G A t = C - A t * G * A t := by rfl

/-- First-order internal deviation ODE $\dot u = -G B u = M u$ (`\eqref{intfirstord}`). -/
theorem internalDeviation_hasDerivAt {G : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hB : ∀ t, (B t).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t) :
    ∀ t, HasDerivAt (internalDeviation qB qc)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (internalFlowMatrix G B t)
        (internalDeviation qB qc t)) t := by
  intro t
  rw [isBohmianTrajectory_iff] at hqB
  have h1 := hqB t
  rw [gaussianBohmian_guidance (hB t)] at h1
  refine (h1.fun_sub (hqc t)).congr_deriv ?_
  simp only [internalDeviation_apply, internalFlowMatrix_apply, map_neg, map_mul,
    neg_apply, mul_apply_eq_comp, map_sub]
  abel

/-- Norm-squared growth law $\frac{d}{dt}\|u(t)\|^2 = 2 u^\intercal S_M(t) u$
(`\eqref{norm-growth}`). -/
theorem internalDeviation_norm_sq_hasDerivAt {G : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hB : ∀ t, (B t).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t) :
    ∀ t, HasDerivAt (fun τ ↦ ‖internalDeviation qB qc τ‖ ^ 2)
      (2 * ⟪internalDeviation qB qc t,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (internalSymPart (internalFlowMatrix G B) t)
          (internalDeviation qB qc t)⟫_ℝ) t := by
  intro t
  have hu := internalDeviation_hasDerivAt hB hqB hqc t
  have hnorm : (fun τ ↦ ‖internalDeviation qB qc τ‖ ^ 2) =
      fun τ ↦ ⟪internalDeviation qB qc τ, internalDeviation qB qc τ⟫_ℝ :=
    funext fun τ ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hnorm]
  refine (hu.inner (𝕜 := ℝ) hu).congr_deriv ?_
  rw [internalSymPart_apply, map_smul, smul_apply, inner_smul_right, map_add, add_apply,
    inner_add_right]
  have hT : ⟪internalDeviation qB qc t,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (internalFlowMatrix G B t)ᵀ
          (internalDeviation qB qc t)⟫_ℝ =
      ⟪internalDeviation qB qc t,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (internalFlowMatrix G B t)
          (internalDeviation qB qc t)⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [hT, real_inner_comm (Matrix.toEuclideanCLM (𝕜 := ℝ) (internalFlowMatrix G B t)
    (internalDeviation qB qc t)) (internalDeviation qB qc t)]
  ring

/-- Second-order internal acceleration ODE $\ddot u = -G \Lambda u$ (`\eqref{intersecord}`). -/
theorem internalDeviation_second_hasDerivAt {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hB : ∀ t, (B t).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t)
    (hB_dot : ∀ t i j, HasDerivAt (fun τ ↦ B τ i j)
      ((B t * G * B t + curvatureMismatch C G A t) i j) t) :
    ∀ t, HasDerivAt (deriv (internalDeviation qB qc))
      (-Matrix.toEuclideanCLM (𝕜 := ℝ) (G * curvatureMismatch C G A t)
        (internalDeviation qB qc t)) t := by
  intro t
  have hu := internalDeviation_hasDerivAt hB hqB hqc
  have hderiv_eq : deriv (internalDeviation qB qc) =
      fun τ ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) G
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (B τ) (internalDeviation qB qc τ)) := by
    funext τ
    rw [(hu τ).deriv, internalFlowMatrix_apply, map_neg, neg_apply, map_mul, mul_apply_eq_comp]
  have hBu := (hasDerivAt_toEuclideanCLM_of_entrywise (hB_dot t)).clm_apply (hu t)
  have hGBu := (-Matrix.toEuclideanCLM (𝕜 := ℝ) G).hasFDerivAt.comp_hasDerivAt t hBu
  rw [hderiv_eq]
  refine hGBu.congr_deriv ?_
  simp only [neg_apply, internalFlowMatrix_apply, map_add, map_neg, map_mul,
    add_apply, mul_apply_eq_comp]
  abel

theorem internalDeviation_second_hasDerivAt_of_riccati {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hB : ∀ t, (B t).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t)
    (hriccati : IsRealRiccatiSol G C A B) :
    ∀ t, HasDerivAt (deriv (internalDeviation qB qc))
      (-Matrix.toEuclideanCLM (𝕜 := ℝ) (G * curvatureMismatch C G A t)
        (internalDeviation qB qc t)) t := by
  refine internalDeviation_second_hasDerivAt hB hqB hqc fun t i j ↦ ?_
  convert (hriccati t i j).2 using 1
  simp only [curvatureMismatch_apply, Matrix.add_apply, Matrix.sub_apply]; ring

end InternalBohmianDiagnostics

section CurvatureMismatchObstruction

/-- Exact curvature cancellation obstruction (`PUBohmian.tex:369-377`): if
$\Lambda = C - A G A = 0$ with invertible $A$, then $\det C = -(\det A)^2 < 0$, i.e.
$4\nu^2\Omega - g^2 < 0$ (non-confining saddle potential). -/
theorem ghostCurvature_det_neg_of_curvatureMismatch_eq_zero
    {ν Ω g : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (hΛ : ghostCurvatureMatrix ν Ω g - A * ghostKineticMatrix * A = 0) :
    (ghostCurvatureMatrix ν Ω g).det = -(A.det) ^ 2 ∧
      (ghostCurvatureMatrix ν Ω g).det < 0 ∧ 4 * ν ^ 2 * Ω - g ^ 2 < 0 := by
  have hC_eq : ghostCurvatureMatrix ν Ω g = A * ghostKineticMatrix * A := sub_eq_zero.mp hΛ
  have hdet : (ghostCurvatureMatrix ν Ω g).det = -(A.det) ^ 2 := by
    rw [hC_eq, Matrix.det_mul, Matrix.det_mul, ghostKineticMatrix_det]; ring
  have hneg : (ghostCurvatureMatrix ν Ω g).det < 0 := by
    rw [hdet]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hA)
  exact ⟨hdet, hneg, by rwa [← ghostCurvatureMatrix_det ν Ω g]⟩

/-- When $\det C = 4\nu^2\Omega - g^2 > 0$, no real matrix $A$ (even singular) can cancel the
classical curvature via $C = A G A$. -/
theorem curvatureMismatch_ne_zero_of_posDet
    {ν Ω g : ℝ} (hC : 0 < (ghostCurvatureMatrix ν Ω g).det)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ghostCurvatureMatrix ν Ω g - A * ghostKineticMatrix * A ≠ 0 := by
  intro hΛ
  have hC_eq : ghostCurvatureMatrix ν Ω g = A * ghostKineticMatrix * A := sub_eq_zero.mp hΛ
  have hdet : (ghostCurvatureMatrix ν Ω g).det = -(A.det) ^ 2 := by
    rw [hC_eq, Matrix.det_mul, Matrix.det_mul, ghostKineticMatrix_det]; ring
  have hle : (ghostCurvatureMatrix ν Ω g).det ≤ 0 := by
    rw [hdet]; exact neg_nonpos.mpr (sq_nonneg A.det)
  linarith

/-- In particular, if $C$ is positive definite, then $\Lambda = C - A G A \neq 0$ for every
$A$ (`PUBohmian.tex:377`). -/
theorem curvatureMismatch_ne_zero_of_posDef
    {ν Ω g : ℝ} (hC : (ghostCurvatureMatrix ν Ω g).PosDef)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ghostCurvatureMatrix ν Ω g - A * ghostKineticMatrix * A ≠ 0 :=
  curvatureMismatch_ne_zero_of_posDet hC.det_pos A

end CurvatureMismatchObstruction

end Papers.arxiv_2603_15395
