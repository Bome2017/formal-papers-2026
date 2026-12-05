module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Papers.arxiv_2609_07281.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Parametric Lyapunov Equations, Hurwitz Rationality, and Derivative Bounds

This module formalizes the single parametric Lyapunov equation (PLE) theory, parametric Hurwitz
Lyapunov rationality and differentiability infrastructure, trace-versus-Loewner quadratic bounds,
and parametric derivative lower bounds from Section II.C, Section III.B, and Appendix B of
Xie–Zhou (*Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback*, `arXiv:2609.07281v1`):

1. **Rationality, differentiability, and positivity of Hurwitz Lyapunov families**:
   vectorizing $F(\gamma) W(\gamma) + W(\gamma) F(\gamma)^{\mathrm{T}} = -Q(\gamma)$ via
   `Matrix.sylvesterAddLinearMap` and `Matrix.kroneckerSum` proves that $W$ is a rational matrix
   function on any parameter set $S$ where $F, Q$ are rational and $F(\gamma)$ is Hurwitz stable
   (`Papers.«arxiv-2609.07281».isRationalMatrixOn_of_lyapunov` and the transpose variant
   `isRationalMatrixOn_of_transpose_lyapunov`), hence differentiable on open parameter
   domains (`Papers.«arxiv-2609.07281».differentiableAt_of_lyapunov`,
   `differentiableAt_of_transpose_lyapunov`), together with Hurwitz Lyapunov cone
   preservation (`Papers.«arxiv-2609.07281».posSemidef_of_transpose_lyapunov`,
   `posDef_of_transpose_lyapunov`) and the trace-domination Loewner inequality
   $P B B^{\mathrm{T}} P \le \mathrm{tr}(B^{\mathrm{T}} P B) P$
   (`Papers.«arxiv-2609.07281».posSemidef_trace_smul_sub_mul_transpose_mul`).
2. **Single parametric Lyapunov equation**:
   `Papers.«arxiv-2609.07281».IsSinglePLESolution`, the controllability-Gramian representation
   `singlePLEGramian` ($W(\gamma)$), and its inverse `singlePLESol`
   ($P_0(\gamma) = W(\gamma)^{-1}$); equivalence of existence and unique solvability with the
   spectral threshold $\gamma > -2\phi(A)$ under Kalman controllability
   (`Papers.«arxiv-2609.07281».exists_isSinglePLESolution_iff`,
   `Papers.«arxiv-2609.07281».existsUnique_isSinglePLESolution_iff`); rationality on
   $\{\gamma \mid \gamma > -2\phi(A)\}$; exact closed-loop eigenvalue reflection
   $\lambda_i(A - B B^{\mathrm{T}} P_0(\gamma)) = -\lambda_i(A) - \gamma$
   (`eigenvalueMultiset_sub_singlePLESol`); and the closed-form trace identity
   $\mathrm{tr}(B^{\mathrm{T}} P_0(\gamma) B) = n\gamma + 2\,\mathrm{tr}(A) > 0$
   (`Papers.«arxiv-2609.07281».trace_transpose_mul_singlePLESol_mul`,
   `Papers.«arxiv-2609.07281».card_mul_add_two_mul_trace_pos`).
3. **Parametric derivative Lyapunov equation, lower bound, and small-$\gamma$ limit**:
   differentiability of `singlePLESol`, the closed-loop Lyapunov equation for
   $\mathrm{d}P_0 / \mathrm{d}\gamma$ (`deriv_singlePLESol_lyapunov`), the Loewner
   derivative lower bound $\mathrm{d}P_0 / \mathrm{d}\gamma \ge P_0 / (n\gamma + 2\,\mathrm{tr}(A))$
   (`posSemidef_deriv_singlePLESol_sub`) and its $A \mapsto -A$ specialization
   $\mathrm{d}X / \mathrm{d}\gamma \ge X / (n\gamma - 2\,\mathrm{tr}(A))$ for $\gamma > 2\alpha(A)$
   (`Papers.«arxiv-2609.07281».posSemidef_deriv_singlePLESol_neg_sub`), right-hand vanishing
   $\lim_{\gamma \downarrow 0} P_0(\gamma) = 0$ when all eigenvalues of $A$ lie on the imaginary
   axis (`tendsto_singlePLESol_of_isControllableImagAxis`), and a concrete `Fin 2`
   double-integrator non-vacuity witness (`exists_fin_two_isControllableImagAxis`).

## Main declarations

- `Papers.«arxiv-2609.07281».isRationalMatrixOn_of_lyapunov`,
  `Papers.«arxiv-2609.07281».isRationalMatrixOn_of_transpose_lyapunov`,
  `Papers.«arxiv-2609.07281».differentiableAt_of_lyapunov`,
  `Papers.«arxiv-2609.07281».differentiableAt_of_transpose_lyapunov`.
- `posSemidef_of_transpose_lyapunov`, `posDef_of_transpose_lyapunov`,
  `Papers.«arxiv-2609.07281».posSemidef_trace_smul_sub_mul_transpose_mul_of_posSemidef`,
  `Papers.«arxiv-2609.07281».posSemidef_trace_smul_sub_mul_transpose_mul`.
- `IsSinglePLESolution`, `singlePLEGramian`, `singlePLESol`.
- `exists_isSinglePLESolution_iff`, `existsUnique_isSinglePLESolution_iff`,
  `isSinglePLESolution_singlePLESol`, `posDef_singlePLEGramian`,
  `singlePLEGramian_lyapunov`, `eq_singlePLESol_of_isSinglePLESolution`,
  `isRationalMatrixOn_singlePLEGramian`, `isRationalMatrixOn_singlePLESol`.
- `Papers.«arxiv-2609.07281».eigenvalueMultiset_sub_singlePLESol`,
  `Papers.«arxiv-2609.07281».trace_transpose_mul_singlePLESol_mul`,
  `card_mul_add_two_mul_trace_pos`, `card_mul_sub_two_mul_trace_pos`.
- `differentiableAt_singlePLESol`, `deriv_singlePLESol_lyapunov`,
  `Papers.«arxiv-2609.07281».posSemidef_deriv_singlePLESol_sub`,
  `Papers.«arxiv-2609.07281».posSemidef_deriv_singlePLESol_neg_sub`,
  `Papers.«arxiv-2609.07281».tendsto_singlePLESol_of_isControllableImagAxis`,
  `Papers.«arxiv-2609.07281».exists_fin_two_isControllableImagAxis`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- `\label{PLE}`, `\label{lm2}`, `\label{eqgamma}` (lines 256–273): `IsSinglePLESolution`,
  `Papers.«arxiv-2609.07281».singlePLEGramian`, `Papers.«arxiv-2609.07281».singlePLESol`,
  `exists_isSinglePLESolution_iff`, `existsUnique_isSinglePLESolution_iff`,
  `isSinglePLESolution_singlePLESol`, `posDef_singlePLEGramian`,
  `singlePLEGramian_lyapunov`, `eq_singlePLESol_of_isSinglePLESolution`,
  `isRationalMatrixOn_singlePLEGramian`, `isRationalMatrixOn_singlePLESol`,
  `Papers.«arxiv-2609.07281».eigenvalueMultiset_sub_singlePLESol`,
  `Papers.«arxiv-2609.07281».tendsto_singlePLESol_of_isControllableImagAxis`.
- `\label{lyap0}`, `\label{lyap00}` vectorization rationality (lines 355–368):
  `isRationalMatrixOn_of_lyapunov`, `isRationalMatrixOn_of_transpose_lyapunov`,
  `differentiableAt_of_lyapunov`, `differentiableAt_of_transpose_lyapunov`.
- `\label{eqdVleV0}` (line 450):
  `Papers.«arxiv-2609.07281».posSemidef_trace_smul_sub_mul_transpose_mul_of_posSemidef`,
  `Papers.«arxiv-2609.07281».posSemidef_trace_smul_sub_mul_transpose_mul`.
- `\label{eqzb9}` (lines 1249–1261): `Papers.«arxiv-2609.07281».differentiableAt_singlePLESol`,
  `deriv_singlePLESol_lyapunov`, `posSemidef_deriv_singlePLESol_sub`,
  `Papers.«arxiv-2609.07281».posSemidef_deriv_singlePLESol_neg_sub`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Kronecker Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Parametric Hurwitz Lyapunov Rationality, Differentiability, and Trace-Loewner Bounds -/

section HurwitzLyapunovInfrastructure

private lemma isRationalMatrixOn_kroneckerSum {n : Type*} [DecidableEq n]
    {L R : ℝ → Matrix n n ℝ} {S : Set ℝ}
    (hL : IsRationalMatrixOn L S) (hR : IsRationalMatrixOn R S) :
    IsRationalMatrixOn (fun γ ↦ Matrix.kroneckerSum (L γ) (R γ)) S := by
  rw [isRationalMatrixOn_iff] at hL hR ⊢
  intro p q
  have heq : (fun γ ↦ Matrix.kroneckerSum (L γ) (R γ) p q) =
      fun γ ↦ (if p.2 = q.2 then L γ p.1 q.1 else 0) +
        (if p.1 = q.1 then R γ p.2 q.2 else 0) := by
    ext γ
    exact Matrix.kroneckerSum_apply (L γ) (R γ) p q
  rw [heq]
  have h1 : IsRationalFunctionOn (fun γ ↦ if p.2 = q.2 then L γ p.1 q.1 else 0) S := by
    by_cases h2 : p.2 = q.2
    · simpa [h2] using hL p.1 q.1
    · simpa [h2] using isRationalFunctionOn_const 0 S
  have h2 : IsRationalFunctionOn (fun γ ↦ if p.1 = q.1 then R γ p.2 q.2 else 0) S := by
    by_cases h1' : p.1 = q.1
    · simpa [h1'] using hR p.2 q.2
    · simpa [h1'] using isRationalFunctionOn_const 0 S
  exact h1.add h2

section RationalityAndDifferentiability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `F, Q : ℝ → Matrix n n ℝ` are rational on `S`, `F γ` is Hurwitz stable for all `γ ∈ S`,
and `W : ℝ → Matrix n n ℝ` solves `F γ * W γ + W γ * (F γ)ᵀ = -Q γ` on `S`, then `W` is a
rational matrix function on `S`. -/
theorem isRationalMatrixOn_of_lyapunov {F Q W : ℝ → Matrix n n ℝ} {S : Set ℝ}
    (hF : IsRationalMatrixOn F S) (hQ : IsRationalMatrixOn Q S)
    (hHurw : ∀ γ ∈ S, (F γ).IsHurwitzStable)
    (hW : ∀ γ ∈ S, F γ * W γ + W γ * (F γ)ᵀ = -Q γ) :
    IsRationalMatrixOn W S := by
  let K : ℝ → Matrix (n × n) (n × n) ℝ := fun γ ↦ Matrix.kroneckerSum (F γ) (F γ)
  have hK_rat : IsRationalMatrixOn K S := isRationalMatrixOn_kroneckerSum hF hF
  have hK_unit : ∀ γ ∈ S, IsUnit (K γ).det := by
    intro γ hγ
    have hker : ∀ X : Matrix n n ℝ, F γ * X + X * (F γ)ᵀ = 0 → X = 0 :=
      fun _ hX ↦ (hHurw γ hγ).eq_zero_of_mul_add_mul_transpose_eq_zero hX
    exact ((Matrix.sylvesterAddLinearMap_bijective_tfae (F γ) (F γ)).out 4 5).mp hker
  have hK_det_ne : ∀ γ ∈ S, (K γ).det ≠ 0 :=
    fun γ hγ ↦ isUnit_iff_ne_zero.mp (hK_unit γ hγ)
  have hKinv_rat : IsRationalMatrixOn (fun γ ↦ (K γ)⁻¹) S := hK_rat.inv hK_det_ne
  rw [isRationalMatrixOn_iff] at hKinv_rat hQ ⊢
  intro i j
  have hsol_rat : IsRationalFunctionOn
      (fun γ ↦ ∑ pq : n × n, (K γ)⁻¹ (j, i) pq * (-Q γ pq.2 pq.1)) S :=
    isRationalFunctionOn_finset_sum Finset.univ fun pq _ ↦
      (hKinv_rat (j, i) pq).mul (hQ pq.2 pq.1).neg
  refine hsol_rat.congr fun γ hγ ↦ ?_
  have hvec_eq : K γ *ᵥ (W γ).vec = (-Q γ).vec := by
    dsimp only [K]
    rw [← Matrix.vec_sylvesterAddLinearMap, Matrix.sylvesterAddLinearMap_apply, hW γ hγ]
  have hW_vec : (W γ).vec = (K γ)⁻¹ *ᵥ (-Q γ).vec := by
    calc
      (W γ).vec = (1 : Matrix (n × n) (n × n) ℝ) *ᵥ (W γ).vec := (Matrix.one_mulVec _).symm
      _ = ((K γ)⁻¹ * K γ) *ᵥ (W γ).vec := by rw [Matrix.nonsing_inv_mul _ (hK_unit γ hγ)]
      _ = (K γ)⁻¹ *ᵥ (K γ *ᵥ (W γ).vec) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (K γ)⁻¹ *ᵥ (-Q γ).vec := by rw [hvec_eq]
  have hij : W γ i j = (W γ).vec (j, i) := by
    rw [← Matrix.coe_vecLinearEquiv (R := ℝ), Matrix.vecLinearEquiv_apply]
  rw [hij, hW_vec]
  simp only [Matrix.mulVec, dotProduct, ← Matrix.coe_vecLinearEquiv, Matrix.vecLinearEquiv_apply,
    Matrix.neg_apply]

/-- Transpose-convention variant of `isRationalMatrixOn_of_lyapunov`: if `F, Q` are
rational on `S`, `F γ` is Hurwitz stable on `S`, and `(F γ)ᵀ * W γ + W γ * F γ = -Q γ` for all
`γ ∈ S`, then `W` is rational on `S`. -/
theorem isRationalMatrixOn_of_transpose_lyapunov {F Q W : ℝ → Matrix n n ℝ} {S : Set ℝ}
    (hF : IsRationalMatrixOn F S) (hQ : IsRationalMatrixOn Q S)
    (hHurw : ∀ γ ∈ S, (F γ).IsHurwitzStable)
    (hW : ∀ γ ∈ S, (F γ)ᵀ * W γ + W γ * F γ = -Q γ) :
    IsRationalMatrixOn W S :=
  isRationalMatrixOn_of_lyapunov hF.transpose hQ (fun γ hγ ↦ (hHurw γ hγ).transpose)
    fun γ hγ ↦ by simpa only [Matrix.transpose_transpose] using hW γ hγ

/-- Any solution `W` of `F γ * W γ + W γ * (F γ)ᵀ = -Q γ` on an open parameter set `S` where
`F, Q` are rational and `F γ` is Hurwitz stable is differentiable at every `γ ∈ S`. -/
theorem differentiableAt_of_lyapunov {F Q W : ℝ → Matrix n n ℝ} {S : Set ℝ} {γ : ℝ}
    (hF : IsRationalMatrixOn F S) (hQ : IsRationalMatrixOn Q S)
    (hHurw : ∀ γ ∈ S, (F γ).IsHurwitzStable)
    (hW : ∀ γ ∈ S, F γ * W γ + W γ * (F γ)ᵀ = -Q γ)
    (hS : IsOpen S) (hγ : γ ∈ S) :
    DifferentiableAt ℝ W γ :=
  (isRationalMatrixOn_of_lyapunov hF hQ hHurw hW).differentiableAt hS hγ

/-- Transpose-convention variant of `differentiableAt_of_lyapunov`: any solution `W` of
`(F γ)ᵀ * W γ + W γ * F γ = -Q γ` on an open set `S` where `F, Q` are rational and `F γ` is
Hurwitz stable is differentiable at every `γ ∈ S`. -/
theorem differentiableAt_of_transpose_lyapunov {F Q W : ℝ → Matrix n n ℝ} {S : Set ℝ} {γ : ℝ}
    (hF : IsRationalMatrixOn F S) (hQ : IsRationalMatrixOn Q S)
    (hHurw : ∀ γ ∈ S, (F γ).IsHurwitzStable)
    (hW : ∀ γ ∈ S, (F γ)ᵀ * W γ + W γ * F γ = -Q γ)
    (hS : IsOpen S) (hγ : γ ∈ S) :
    DifferentiableAt ℝ W γ :=
  (isRationalMatrixOn_of_transpose_lyapunov hF hQ hHurw hW).differentiableAt hS hγ

end RationalityAndDifferentiability

section PositivityAndTraceBounds

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- If `F` is Hurwitz stable, `Q` is positive semidefinite, and `Fᵀ * X + X * F = -Q`, then `X`
is positive semidefinite. -/
theorem posSemidef_of_transpose_lyapunov {n : Type*} [Fintype n] [DecidableEq n]
    {F Q X : Matrix n n ℝ} (hF : F.IsHurwitzStable)
    (hQ : Q.PosSemidef) (hX : Fᵀ * X + X * F = -Q) :
    X.PosSemidef := by
  let R : Matrix n n ℝ := CFC.sqrt Q
  have hRR : R * Rᵀ = Q := hQ.sqrt_mul_transpose_sqrt
  have hLyap : Fᵀ * X + X * (Fᵀ)ᵀ = -(R * Rᵀ) := by
    rwa [Matrix.transpose_transpose, hRR]
  have hEq : X = Matrix.infiniteControllabilityGramian Fᵀ R :=
    hF.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hLyap
  rw [hEq]
  exact Matrix.posSemidef_infiniteControllabilityGramian Fᵀ R

/-- If `F` is Hurwitz stable, `Q` is positive definite, and `Fᵀ * X + X * F = -Q`, then `X` is
positive definite. -/
theorem posDef_of_transpose_lyapunov {n : Type*} [Fintype n] [DecidableEq n]
    {F Q X : Matrix n n ℝ} (hF : F.IsHurwitzStable)
    (hQ : Q.PosDef) (hX : Fᵀ * X + X * F = -Q) :
    X.PosDef := by
  obtain ⟨C, hC⟩ := hQ.exists_generalLinearGroup_mul_transpose_eq
  have hLyap : Fᵀ * X + X * (Fᵀ)ᵀ = -((C : Matrix n n ℝ) * (C : Matrix n n ℝ)ᵀ) := by
    rwa [Matrix.transpose_transpose, hC]
  have hEq : X = Matrix.infiniteControllabilityGramian Fᵀ (C : Matrix n n ℝ) :=
    hF.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hLyap
  have hctrl : Fᵀ.IsControllable (C : Matrix n n ℝ) := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro _ v hv _ hCv
    have hdet_ne : ((C : Matrix n n ℝ)ᵀ.map (algebraMap ℝ ℂ)).det ≠ 0 := by
      have hmap_eq : (C : Matrix n n ℝ)ᵀ.map (algebraMap ℝ ℂ) =
          (algebraMap ℝ ℂ).mapMatrix (C : Matrix n n ℝ)ᵀ := rfl
      rw [hmap_eq, ← RingHom.map_det, Matrix.det_transpose]
      exact (map_ne_zero_iff (algebraMap ℝ ℂ) (RingHom.injective _)).mpr
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (C : Matrix n n ℝ)).mp C.isUnit))
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hCv)
  rw [hEq]
  exact hF.transpose.posDef_infiniteControllabilityGramian hctrl

private lemma posSemidef_trace_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (M.trace • (1 : Matrix n n ℝ) - M).PosSemidef := by
  cases isEmpty_or_nonempty n
  · have h0 : M.trace • (1 : Matrix n n ℝ) - M = 0 := Subsingleton.elim _ _
    rw [h0]
    exact Matrix.PosSemidef.zero
  · have hH : M.IsHermitian := hM.isHermitian
    have hlmax_le : lambdaMax M ≤ M.trace := by
      have hmem := (isGreatest_lambdaMax_of_isSymm hH.isSymm).1
      rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
      obtain ⟨i, hi⟩ := hmem
      have htr : M.trace = ∑ j : n, hH.eigenvalues j := by
        simpa using hH.trace_eq_sum_eigenvalues
      rw [← hi, htr]
      exact Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH.isSymm.eq]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg]
      let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
      have hx_norm : ‖x‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x, dotProduct, sq]
      calc
        v ⬝ᵥ M *ᵥ v ≤ lambdaMax M * ‖x‖ ^ 2 := quadForm_le_lambdaMax_mul_norm_sq hH.isSymm x
        _ ≤ M.trace * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hlmax_le (sq_nonneg ‖x‖)
        _ = M.trace * (v ⬝ᵥ v) := by rw [hx_norm]

/-- Trace-versus-Loewner bound for positive-semidefinite `P`: for any `B : Matrix n m ℝ`,
`(Bᵀ * P * B).trace • P - P * B * Bᵀ * P` is positive semidefinite. -/
theorem posSemidef_trace_smul_sub_mul_transpose_mul_of_posSemidef {n m : Type*} [Fintype n]
    [Fintype m] {P : Matrix n n ℝ} (B : Matrix n m ℝ) (hP : P.PosSemidef) :
    ((Bᵀ * P * B).trace • P - P * B * Bᵀ * P).PosSemidef := by
  classical
  set S : Matrix n n ℝ := CFC.sqrt P
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hS_conj : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_tr : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_conj
  have hSS : S * S = P := by
    have hmul : S * Sᵀ = P := hP.sqrt_mul_transpose_sqrt
    rwa [hS_tr] at hmul
  let M : Matrix n n ℝ := (Bᵀ * S)ᴴ * (Bᵀ * S)
  have hM_psd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (Bᵀ * S)
  have hM_eq : M = S * (B * Bᵀ) * S := by
    dsimp only [M]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS_tr]
    simp only [Matrix.mul_assoc]
  have hM_tr : M.trace = (Bᵀ * P * B).trace := by
    rw [hM_eq, hP.trace_sqrt_mul_mul_sqrt (B * Bᵀ), Matrix.trace_mul_cycle Bᵀ P B,
      Matrix.mul_assoc]
  have hconj := (posSemidef_trace_smul_one_sub hM_psd).mul_mul_conjTranspose_same S
  have htarget : S * (M.trace • (1 : Matrix n n ℝ) - M) * Sᴴ =
      (Bᵀ * P * B).trace • P - P * B * Bᵀ * P := by
    rw [hS_conj, hM_tr, hM_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hSS]
    congr 1
    calc
      S * (S * (B * Bᵀ) * S) * S = (S * S) * B * Bᵀ * (S * S) := by simp only [Matrix.mul_assoc]
      _ = P * B * Bᵀ * P := by rw [hSS]
  rwa [htarget] at hconj

/-- Trace-versus-Loewner bound for positive-definite `P`: for any `B : Matrix n m ℝ`,
`(Bᵀ * P * B).trace • P - P * B * Bᵀ * P` is positive semidefinite. -/
theorem posSemidef_trace_smul_sub_mul_transpose_mul {n m : Type*} [Fintype n] [Fintype m]
    {P : Matrix n n ℝ} (B : Matrix n m ℝ) (hP : P.PosDef) :
    ((Bᵀ * P * B).trace • P - P * B * Bᵀ * P).PosSemidef :=
  posSemidef_trace_smul_sub_mul_transpose_mul_of_posSemidef B hP.posSemidef

end PositivityAndTraceBounds

end HurwitzLyapunovInfrastructure

/-! ### 2. Single Parametric Lyapunov Equation: Definitions and Spectral/Controllability Helpers -/

section SinglePLEDefs

/-- Predicate stating that `P₀` is a positive-definite solution of the single parametric Lyapunov
equation $A^{\mathrm{T}} P_0 + P_0 A - P_0 B B^{\mathrm{T}} P_0 = -\gamma P_0$. -/
def IsSinglePLESolution {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) (P₀ : Matrix n n ℝ) : Prop :=
  P₀.PosDef ∧ Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀ = -(γ • P₀)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsSinglePLESolution`. -/
theorem isSinglePLESolution_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) (P₀ : Matrix n n ℝ) :
    IsSinglePLESolution A B γ P₀ =
      (P₀.PosDef ∧ Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀ = -(γ • P₀)) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsSinglePLESolution`. -/
@[simp, grind =]
theorem isSinglePLESolution_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} {P₀ : Matrix n n ℝ} :
    IsSinglePLESolution A B γ P₀ ↔
      P₀.PosDef ∧ Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀ = -(γ • P₀) := Iff.rfl

/-- Infinite-horizon controllability Gramian $W(\gamma)$ associated with the single PLE, defined as
`Matrix.infiniteControllabilityGramian (-A - (γ / 2) • 1) B`. -/
noncomputable def singlePLEGramian {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  Matrix.infiniteControllabilityGramian (-A - (γ / 2) • 1) B

/-- Definitional expansion of `Papers.«arxiv-2609.07281».singlePLEGramian`. -/
theorem singlePLEGramian_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    singlePLEGramian A B γ = Matrix.infiniteControllabilityGramian (-A - (γ / 2) • 1) B := rfl

/-- Explicit solution $P_0(\gamma) = W(\gamma)^{-1}$ of the single parametric Lyapunov equation. -/
noncomputable def singlePLESol {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  (singlePLEGramian A B γ)⁻¹

/-- Definitional expansion of `Papers.«arxiv-2609.07281».singlePLESol`. -/
theorem singlePLESol_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    singlePLESol A B γ = (singlePLEGramian A B γ)⁻¹ := rfl

end SinglePLEDefs

section SpectralAndControllabilityHelpers

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Negating the state matrix `A` preserves Kalman controllability `Matrix.IsControllable`. -/
theorem isControllable_neg_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    Matrix.IsControllable (-A) B ↔ Matrix.IsControllable A B := by
  have hneg : ∀ C : Matrix n n ℝ, Matrix.IsControllable C B → Matrix.IsControllable (-C) B := by
    intro C hC
    rw [Matrix.isControllable_real_iff_pbh] at hC ⊢
    intro μ v hv heig
    have hmap : ((-C)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = -((Cᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    have heig' : (Cᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (-μ) • v := by
      rw [hmap, neg_eq_iff_eq_neg, ← neg_smul] at heig
      exact heig
    exact hC (-μ) v hv heig'
  exact ⟨fun h ↦ neg_neg A ▸ hneg (-A) h, hneg A⟩

/-- Shifting `A` by `c • 1` preserves Kalman controllability `Matrix.IsControllable`. -/
theorem isControllable_add_smul_one_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (c : ℝ) :
    Matrix.IsControllable (A + c • (1 : Matrix n n ℝ)) B ↔ Matrix.IsControllable A B := by
  have hshift : ∀ (C : Matrix n n ℝ) (d : ℝ),
      Matrix.IsControllable C B → Matrix.IsControllable (C + d • (1 : Matrix n n ℝ)) B := by
    intro C d hC
    rw [Matrix.isControllable_real_iff_pbh] at hC ⊢
    intro μ v hv heig
    have hmap : ((C + d • (1 : Matrix n n ℝ))ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v =
        (Cᵀ.map (algebraMap ℝ ℂ)) *ᵥ v + (d : ℂ) • v := by
      have hm : (C + d • (1 : Matrix n n ℝ))ᵀ.map (algebraMap ℝ ℂ) =
          Cᵀ.map (algebraMap ℝ ℂ) + (d : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have heig' : (Cᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (μ - (d : ℂ)) • v := by
      rw [hmap] at heig
      rw [sub_smul, eq_sub_iff_add_eq]
      exact heig
    exact hC (μ - (d : ℂ)) v hv heig'
  refine ⟨fun h ↦ ?_, hshift A c⟩
  have h' := hshift (A + c • (1 : Matrix n n ℝ)) (-c) h
  rwa [neg_smul, add_neg_cancel_right] at h'

/-- Subtracting `c • 1` from `A` preserves Kalman controllability `Matrix.IsControllable`. -/
theorem isControllable_sub_smul_one_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (c : ℝ) :
    Matrix.IsControllable (A - c • (1 : Matrix n n ℝ)) B ↔ Matrix.IsControllable A B := by
  rw [sub_eq_add_neg, ← neg_smul, isControllable_add_smul_one_iff]

section NonemptyState

variable [Nonempty n]

/-- On a nonempty state index type, `-A - (γ / 2) • 1` is Hurwitz stable if and only if
`-2 * minEigenvalueRe A < γ`. -/
theorem isHurwitzStable_neg_sub_half_smul_one_iff {A : Matrix n n ℝ} {γ : ℝ} :
    (-A - (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable ↔ -2 * minEigenvalueRe A < γ := by
  rw [← spectralAbscissa_lt_zero_iff_isHurwitzStable, spectralAbscissa_sub_smul_one,
    spectralAbscissa_neg_eq_neg_minEigenvalueRe]
  constructor <;> intro h <;> linarith

/-- On a nonempty state index type, `A - (γ / 2) • 1` is Hurwitz stable if and only if
`2 * spectralAbscissa A < γ`. -/
theorem isHurwitzStable_sub_half_smul_one_iff {A : Matrix n n ℝ} {γ : ℝ} :
    (A - (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable ↔ 2 * spectralAbscissa A < γ := by
  rw [← spectralAbscissa_lt_zero_iff_isHurwitzStable, spectralAbscissa_sub_smul_one]
  constructor <;> intro h <;> linarith

private lemma card_mul_le_multiset_sum {s : Multiset ℝ} {c : ℝ} (hs : ∀ r ∈ s, c ≤ r) :
    (s.card : ℝ) * c ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul, Multiset.sum_cons]
    linarith [hs a (Multiset.mem_cons_self a s),
      ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)]

/-- Lower bound `(Fintype.card n : ℝ) * minEigenvalueRe A ≤ A.trace` on a nonempty state space. -/
theorem card_mul_minEigenvalueRe_le_trace (A : Matrix n n ℝ) :
    (Fintype.card n : ℝ) * minEigenvalueRe A ≤ A.trace := by
  rw [← sum_re_eigenvalueMultiset, ← card_eigenvalueMultiset A]
  have hcard : ((eigenvalueMultiset A).card : ℝ) =
      (((eigenvalueMultiset A).map Complex.re).card : ℝ) := by
    rw [Multiset.card_map]
  rw [hcard]
  refine card_mul_le_multiset_sum fun r hr ↦ ?_
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
  exact minEigenvalueRe_le_re_of_mem_eigenvalueMultiset hμ

/-- Whenever `-2 * minEigenvalueRe A < γ` on a nonempty state space,
`0 < (Fintype.card n : ℝ) * γ + 2 * A.trace`. -/
theorem card_mul_add_two_mul_trace_pos {A : Matrix n n ℝ} {γ : ℝ}
    (hγ : -2 * minEigenvalueRe A < γ) :
    0 < (Fintype.card n : ℝ) * γ + 2 * A.trace := by
  have hcard : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr := card_mul_minEigenvalueRe_le_trace A
  have hmul : (Fintype.card n : ℝ) * (-2 * minEigenvalueRe A) < (Fintype.card n : ℝ) * γ :=
    mul_lt_mul_of_pos_left hγ hcard
  linarith

/-- Whenever `2 * spectralAbscissa A < γ` on a nonempty state space,
`0 < (Fintype.card n : ℝ) * γ - 2 * A.trace`. -/
theorem card_mul_sub_two_mul_trace_pos {A : Matrix n n ℝ} {γ : ℝ}
    (hγ : 2 * spectralAbscissa A < γ) :
    0 < (Fintype.card n : ℝ) * γ - 2 * A.trace := by
  have hγ' : -2 * minEigenvalueRe (-A) < γ := by
    rw [minEigenvalueRe_neg_eq_neg_spectralAbscissa]
    linarith
  simpa [Matrix.trace_neg, sub_eq_add_neg] using card_mul_add_two_mul_trace_pos hγ'

end NonemptyState

end SpectralAndControllabilityHelpers

/-! ### 3. Single PLE Solvability, Rationality, Closed-Loop Spectrum, and Trace -/

section SinglePLETheory

/-- Any positive-definite solution `P₀` of `IsSinglePLESolution A B γ P₀` conjugates `-Aᵀ` to the
shifted closed-loop matrix `A - B * Bᵀ * P₀ + γ • 1`, i.e.
`A - B * Bᵀ * P₀ = P₀⁻¹ * (-Aᵀ) * P₀ - γ • 1`. -/
theorem IsSinglePLESolution.sub_mul_transpose_mul_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A P₀ : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hP₀ : IsSinglePLESolution A B γ P₀) :
    A - B * Bᵀ * P₀ = P₀⁻¹ * (-Aᵀ) * P₀ - γ • (1 : Matrix n n ℝ) := by
  obtain ⟨hpd, hple⟩ := isSinglePLESolution_iff.mp hP₀
  have hunit : IsUnit P₀.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hmul := congrArg (P₀⁻¹ * ·) hple
  have hlhs : P₀⁻¹ * (Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀) =
      P₀⁻¹ * Aᵀ * P₀ + (A - B * Bᵀ * P₀) := by
    rw [Matrix.mul_sub, Matrix.mul_add]
    have h1 : P₀⁻¹ * (P₀ * A) = A := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P₀ hunit, Matrix.one_mul]
    have h2 : P₀⁻¹ * (P₀ * B * Bᵀ * P₀) = B * Bᵀ * P₀ := by
      calc
        P₀⁻¹ * (P₀ * B * Bᵀ * P₀) = (P₀⁻¹ * P₀) * (B * Bᵀ * P₀) := by
          simp only [Matrix.mul_assoc]
        _ = B * Bᵀ * P₀ := by rw [Matrix.nonsing_inv_mul P₀ hunit, Matrix.one_mul]
    rw [h1, h2, ← Matrix.mul_assoc P₀⁻¹ Aᵀ P₀]
    abel
  have hrhs : P₀⁻¹ * -(γ • P₀) = -(γ • (1 : Matrix n n ℝ)) := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.nonsing_inv_mul P₀ hunit]
  rw [hlhs, hrhs] at hmul
  calc
    A - B * Bᵀ * P₀ = -(γ • (1 : Matrix n n ℝ)) - P₀⁻¹ * Aᵀ * P₀ := eq_sub_of_add_eq' hmul
    _ = P₀⁻¹ * (-Aᵀ) * P₀ - γ • (1 : Matrix n n ℝ) := by
      rw [Matrix.mul_neg, Matrix.neg_mul]
      abel

/-- Exact trace identity `(Bᵀ * P₀ * B).trace = (Fintype.card n : ℝ) * γ + 2 * A.trace` for any
solution `P₀` of `IsSinglePLESolution A B γ P₀`. -/
theorem IsSinglePLESolution.trace_transpose_mul_mul {n m : Type*} [Fintype n] [Fintype m]
    {A P₀ : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} (hP₀ : IsSinglePLESolution A B γ P₀) :
    (Bᵀ * P₀ * B).trace = (Fintype.card n : ℝ) * γ + 2 * A.trace := by
  classical
  have hunit : IsUnit P₀.det :=
    isUnit_iff_ne_zero.mpr (isSinglePLESolution_iff.mp hP₀).1.det_pos.ne'
  have htr := congrArg Matrix.trace hP₀.sub_mul_transpose_mul_eq
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  have hconj_tr : (P₀⁻¹ * (-Aᵀ) * P₀).trace = -A.trace := by
    rw [Matrix.trace_mul_cycle P₀⁻¹ (-Aᵀ) P₀, Matrix.mul_nonsing_inv P₀ hunit, Matrix.one_mul,
      Matrix.trace_neg, Matrix.trace_transpose]
  have hB_tr : (B * Bᵀ * P₀).trace = (Bᵀ * P₀ * B).trace := by
    rw [Matrix.trace_mul_cycle Bᵀ P₀ B, Matrix.mul_assoc]
  rw [hconj_tr, hB_tr] at htr
  linarith

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Closed-loop complex eigenvalue multiset for any solution `P₀` of
`IsSinglePLESolution A B γ P₀`: every eigenvalue `μ` of `A` maps to `-μ - γ`. -/
theorem IsSinglePLESolution.eigenvalueMultiset_sub {A P₀ : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hP₀ : IsSinglePLESolution A B γ P₀) :
    eigenvalueMultiset (A - B * Bᵀ * P₀) =
      (eigenvalueMultiset A).map (fun μ ↦ -μ - (γ : ℂ)) := by
  have hunit : IsUnit P₀.det :=
    isUnit_iff_ne_zero.mpr (isSinglePLESolution_iff.mp hP₀).1.det_pos.ne'
  rw [hP₀.sub_mul_transpose_mul_eq, eigenvalueMultiset_sub_smul_one,
    eigenvalueMultiset_conj_of_isUnit hunit, eigenvalueMultiset_neg, eigenvalueMultiset_transpose,
    Multiset.map_map]
  rfl

private lemma inv_lyapunov_of_isSinglePLESolution {A P₀ : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hP₀ : IsSinglePLESolution A B γ P₀) :
    (-A - (γ / 2) • (1 : Matrix n n ℝ)) * P₀⁻¹ +
      P₀⁻¹ * (-A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ = -(B * Bᵀ) := by
  obtain ⟨hpd, hple⟩ := isSinglePLESolution_iff.mp hP₀
  have hunit : IsUnit P₀.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv_r : P₀ * P₀⁻¹ = 1 := Matrix.mul_nonsing_inv P₀ hunit
  have hinv_l : P₀⁻¹ * P₀ = 1 := Matrix.nonsing_inv_mul P₀ hunit
  have hsandwich := congrArg (fun M ↦ P₀⁻¹ * M * P₀⁻¹) hple
  have hlhs : P₀⁻¹ * (Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀) * P₀⁻¹ =
      P₀⁻¹ * Aᵀ + A * P₀⁻¹ - B * Bᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    have h1 : P₀⁻¹ * (Aᵀ * P₀) * P₀⁻¹ = P₀⁻¹ * Aᵀ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv_r, Matrix.mul_one]
    have h2 : P₀⁻¹ * (P₀ * A) * P₀⁻¹ = A * P₀⁻¹ := by
      rw [← Matrix.mul_assoc P₀⁻¹ P₀ A, hinv_l, Matrix.one_mul]
    have h3 : P₀⁻¹ * (P₀ * B * Bᵀ * P₀) * P₀⁻¹ = B * Bᵀ := by
      calc
        P₀⁻¹ * (P₀ * B * Bᵀ * P₀) * P₀⁻¹ =
            (P₀⁻¹ * P₀) * (B * Bᵀ) * (P₀ * P₀⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B * Bᵀ := by rw [hinv_l, hinv_r, Matrix.one_mul, Matrix.mul_one]
    rw [h1, h2, h3]
  have hrhs : P₀⁻¹ * -(γ • P₀) * P₀⁻¹ = -(γ • P₀⁻¹) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hinv_l, Matrix.one_mul]
  rw [hlhs, hrhs] at hsandwich
  have hexpand : (-A - (γ / 2) • (1 : Matrix n n ℝ)) * P₀⁻¹ +
      P₀⁻¹ * (-A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ =
      -(P₀⁻¹ * Aᵀ + A * P₀⁻¹) - γ • P₀⁻¹ := by
    rw [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexpand]
  have hsum : P₀⁻¹ * Aᵀ + A * P₀⁻¹ = -(γ • P₀⁻¹) + B * Bᵀ := sub_eq_iff_eq_add.mp hsandwich
  rw [hsum]
  abel

section NonemptySinglePLE

variable [Nonempty n]

/-- For `-2 * minEigenvalueRe A < γ`, `singlePLEGramian A B γ` satisfies the linear Lyapunov
equation `(A + (γ / 2) • 1) * W + W * (A + (γ / 2) • 1)ᵀ = B * Bᵀ`. -/
theorem singlePLEGramian_lyapunov {A : Matrix n n ℝ} (B : Matrix n m ℝ) {γ : ℝ}
    (hγ : -2 * minEigenvalueRe A < γ) :
    (A + (γ / 2) • (1 : Matrix n n ℝ)) * singlePLEGramian A B γ +
      singlePLEGramian A B γ * (A + (γ / 2) • (1 : Matrix n n ℝ))ᵀ = B * Bᵀ := by
  have hH : (-A - (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable :=
    isHurwitzStable_neg_sub_half_smul_one_iff.mpr hγ
  have hlyap := hH.mul_infiniteControllabilityGramian_add_mul_transpose B
  rw [← singlePLEGramian_def] at hlyap
  have hneg := congrArg Neg.neg hlyap
  have hlhs : -((-A - (γ / 2) • (1 : Matrix n n ℝ)) * singlePLEGramian A B γ +
      singlePLEGramian A B γ * (-A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ) =
      (A + (γ / 2) • (1 : Matrix n n ℝ)) * singlePLEGramian A B γ +
        singlePLEGramian A B γ * (A + (γ / 2) • (1 : Matrix n n ℝ))ᵀ := by
    have hF : -(-A - (γ / 2) • (1 : Matrix n n ℝ)) = A + (γ / 2) • (1 : Matrix n n ℝ) := by abel
    rw [neg_add, ← Matrix.neg_mul, ← Matrix.mul_neg, ← Matrix.transpose_neg, hF]
  rwa [hlhs, neg_neg] at hneg

/-- For controllable `(A, B)` and `-2 * minEigenvalueRe A < γ`, `singlePLEGramian A B γ` is
positive definite. -/
theorem posDef_singlePLEGramian {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    (singlePLEGramian A B γ).PosDef := by
  rw [singlePLEGramian_def]
  have hH : (-A - (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable :=
    isHurwitzStable_neg_sub_half_smul_one_iff.mpr hγ
  have hctrl : (-A - (γ / 2) • (1 : Matrix n n ℝ)).IsControllable B :=
    (isControllable_sub_smul_one_iff (γ / 2)).mpr (isControllable_neg_iff.mpr hAB)
  exact hH.posDef_infiniteControllabilityGramian hctrl

/-- For controllable `(A, B)` and `-2 * minEigenvalueRe A < γ`, `singlePLESol A B γ` is positive
definite. -/
theorem posDef_singlePLESol {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    (singlePLESol A B γ).PosDef := by
  rw [singlePLESol_def]
  exact (posDef_singlePLEGramian hAB hγ).inv

/-- Right-inverse identity `singlePLEGramian A B γ * singlePLESol A B γ = 1` for controllable
`(A, B)` and `-2 * minEigenvalueRe A < γ`. -/
theorem singlePLEGramian_mul_singlePLESol {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    singlePLEGramian A B γ * singlePLESol A B γ = 1 := by
  rw [singlePLESol_def]
  exact Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (posDef_singlePLEGramian hAB hγ).det_pos.ne')

/-- Left-inverse identity `singlePLESol A B γ * singlePLEGramian A B γ = 1` for controllable
`(A, B)` and `-2 * minEigenvalueRe A < γ`. -/
theorem singlePLESol_mul_singlePLEGramian {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    singlePLESol A B γ * singlePLEGramian A B γ = 1 := by
  rw [singlePLESol_def]
  exact Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (posDef_singlePLEGramian hAB hγ).det_pos.ne')

/-- For controllable `(A, B)` and `-2 * minEigenvalueRe A < γ`, `singlePLESol A B γ` solves the
single parametric Lyapunov equation `IsSinglePLESolution A B γ`. -/
theorem isSinglePLESolution_singlePLESol {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    IsSinglePLESolution A B γ (singlePLESol A B γ) := by
  rw [isSinglePLESolution_iff]
  refine ⟨posDef_singlePLESol hAB hγ, ?_⟩
  set W := singlePLEGramian A B γ
  set P₀ := singlePLESol A B γ
  have hWP : W * P₀ = 1 := singlePLEGramian_mul_singlePLESol hAB hγ
  have hPW : P₀ * W = 1 := singlePLESol_mul_singlePLEGramian hAB hγ
  have hlyap := congrArg (fun M ↦ P₀ * M * P₀) (singlePLEGramian_lyapunov B hγ)
  have hlhs : P₀ * ((A + (γ / 2) • (1 : Matrix n n ℝ)) * W +
      W * (A + (γ / 2) • (1 : Matrix n n ℝ))ᵀ) * P₀ =
      Aᵀ * P₀ + P₀ * A + γ • P₀ := by
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : P₀ * ((A + (γ / 2) • (1 : Matrix n n ℝ)) * W) * P₀ =
        P₀ * A + (γ / 2) • P₀ := by
      calc
        P₀ * ((A + (γ / 2) • (1 : Matrix n n ℝ)) * W) * P₀ =
            P₀ * (A + (γ / 2) • (1 : Matrix n n ℝ)) * (W * P₀) := by simp only [Matrix.mul_assoc]
        _ = P₀ * A + (γ / 2) • P₀ := by
          rw [hWP, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    have h2 : P₀ * (W * (A + (γ / 2) • (1 : Matrix n n ℝ))ᵀ) * P₀ =
        Aᵀ * P₀ + (γ / 2) • P₀ := by
      rw [← Matrix.mul_assoc P₀ W _, hPW, Matrix.one_mul, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.smul_mul,
        Matrix.one_mul]
    rw [h1, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hrhs : P₀ * (B * Bᵀ) * P₀ = P₀ * B * Bᵀ * P₀ := by simp only [Matrix.mul_assoc]
  rw [hlhs, hrhs] at hlyap
  calc
    Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀ =
        (Aᵀ * P₀ + P₀ * A) - (Aᵀ * P₀ + P₀ * A + γ • P₀) := by rw [hlyap]
    _ = -(γ • P₀) := by abel

/-- Uniqueness on `{γ | -2 * minEigenvalueRe A < γ}`: any solution `P₀` of
`IsSinglePLESolution A B γ P₀` for `-2 * minEigenvalueRe A < γ` equals `singlePLESol A B γ`. -/
theorem eq_singlePLESol_of_isSinglePLESolution {A P₀ : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hγ : -2 * minEigenvalueRe A < γ) (hP₀ : IsSinglePLESolution A B γ P₀) :
    P₀ = singlePLESol A B γ := by
  have hH : (-A - (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable :=
    isHurwitzStable_neg_sub_half_smul_one_iff.mpr hγ
  have hW_eq : P₀⁻¹ = singlePLEGramian A B γ := by
    rw [singlePLEGramian_def]
    exact hH.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
      (inv_lyapunov_of_isSinglePLESolution hP₀)
  have hunit : IsUnit P₀.det :=
    isUnit_iff_ne_zero.mpr (isSinglePLESolution_iff.mp hP₀).1.det_pos.ne'
  rw [singlePLESol_def, ← hW_eq, Matrix.nonsing_inv_nonsing_inv P₀ hunit]

/-- Converse spectral threshold for the single PLE: if `(A, B)` is controllable and
`IsSinglePLESolution A B γ P₀` holds, then `-2 * minEigenvalueRe A < γ`. -/
theorem lt_of_isSinglePLESolution {A P₀ : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hP₀ : IsSinglePLESolution A B γ P₀) :
    -2 * minEigenvalueRe A < γ := by
  rw [← isHurwitzStable_neg_sub_half_smul_one_iff]
  set F : Matrix n n ℝ := -A - (γ / 2) • (1 : Matrix n n ℝ)
  set W : Matrix n n ℝ := P₀⁻¹
  have hW_pd : W.PosDef := (isSinglePLESolution_iff.mp hP₀).1.inv
  have hW_symm : Wᵀ = W := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW_pd.isHermitian.eq
  have hW_lyap : F * W + W * Fᵀ = -(B * Bᵀ) := inv_lyapunov_of_isSinglePLESolution hP₀
  have hF_ctrl : F.IsControllable B :=
    (isControllable_sub_smul_one_iff (γ / 2)).mpr (isControllable_neg_iff.mpr hAB)
  have hobs : Matrix.IsObservable Fᵀ Bᵀ :=
    Matrix.isControllable_iff_isObservable_transpose_field.mp hF_ctrl
  have hdiss : ∀ v : n → ℝ,
      v ⬝ᵥ W *ᵥ ((Fᵀ - (0 : Matrix n m ℝ) * Bᵀ) *ᵥ v) ≤
        -∑ s : m, (1 / 2 : ℝ) * ((Bᵀ *ᵥ v) s) ^ 2 := by
    intro v
    rw [Matrix.zero_mul, sub_zero]
    have hquad := congrArg (fun M ↦ v ⬝ᵥ M *ᵥ v) hW_lyap
    have hlhs : v ⬝ᵥ (F * W + W * Fᵀ) *ᵥ v = 2 * (v ⬝ᵥ W *ᵥ (Fᵀ *ᵥ v)) := by
      have h1 : v ⬝ᵥ (F * W) *ᵥ v = v ⬝ᵥ W *ᵥ (Fᵀ *ᵥ v) := by
        calc
          v ⬝ᵥ (F * W) *ᵥ v = v ⬝ᵥ F *ᵥ (W *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = (v ᵥ* F) ⬝ᵥ (W *ᵥ v) := Matrix.dotProduct_mulVec v F (W *ᵥ v)
          _ = (Fᵀ *ᵥ v) ⬝ᵥ (W *ᵥ v) := by rw [← Matrix.mulVec_transpose]
          _ = ((Fᵀ *ᵥ v) ᵥ* W) ⬝ᵥ v := Matrix.dotProduct_mulVec (Fᵀ *ᵥ v) W v
          _ = (Wᵀ *ᵥ (Fᵀ *ᵥ v)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
          _ = (W *ᵥ (Fᵀ *ᵥ v)) ⬝ᵥ v := by rw [hW_symm]
          _ = v ⬝ᵥ W *ᵥ (Fᵀ *ᵥ v) := dotProduct_comm _ _
      rw [Matrix.add_mulVec, dotProduct_add, h1, Matrix.mulVec_mulVec v W Fᵀ]
      ring
    have hrhs : v ⬝ᵥ -(B * Bᵀ) *ᵥ v = -∑ s : m, ((Bᵀ *ᵥ v) s) ^ 2 := by
      rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ (sq ((Bᵀ *ᵥ v) s)).symm
    rw [hlhs, hrhs] at hquad
    have hsum : -∑ s : m, (1 / 2 : ℝ) * ((Bᵀ *ᵥ v) s) ^ 2 =
        -(1 / 2 : ℝ) * ∑ s : m, ((Bᵀ *ᵥ v) s) ^ 2 := by
      rw [← Finset.mul_sum, neg_mul]
    rw [hsum]
    linarith
  have hFT_hurw : (Fᵀ - (0 : Matrix n m ℝ) * Bᵀ).IsHurwitzStable :=
    Matrix.isHurwitzStable_sub_mul_of_dissipation_of_isObservable hW_pd
      (fun _ ↦ by norm_num) hobs hdiss
  rw [Matrix.zero_mul, sub_zero] at hFT_hurw
  simpa only [Matrix.transpose_transpose] using hFT_hurw.transpose

/-- For controllable `(A, B)`, the single PLE admits a positive-definite solution if and only if
`-2 * minEigenvalueRe A < γ`. -/
theorem exists_isSinglePLESolution_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) :
    (∃ P₀, IsSinglePLESolution A B γ P₀) ↔ -2 * minEigenvalueRe A < γ :=
  ⟨fun ⟨_, hP₀⟩ ↦ lt_of_isSinglePLESolution hAB hP₀,
    fun hγ ↦ ⟨singlePLESol A B γ, isSinglePLESolution_singlePLESol hAB hγ⟩⟩

/-- **Existence and uniqueness criterion for the single PLE**: for controllable `(A, B)`, the
single PLE has a unique positive-definite solution if and only if `-2 * minEigenvalueRe A < γ`. -/
theorem existsUnique_isSinglePLESolution_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) :
    (∃! P₀, IsSinglePLESolution A B γ P₀) ↔ -2 * minEigenvalueRe A < γ := by
  refine ⟨fun ⟨_, hP₀, _⟩ ↦ lt_of_isSinglePLESolution hAB hP₀, fun hγ ↦ ?_⟩
  exact ⟨singlePLESol A B γ, isSinglePLESolution_singlePLESol hAB hγ,
    fun _ hP₀ ↦ eq_singlePLESol_of_isSinglePLESolution hγ hP₀⟩

/-- `singlePLEGramian A B` is a rational matrix function on `{γ : ℝ | -2 * minEigenvalueRe A < γ}`.
-/
theorem isRationalMatrixOn_singlePLEGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsRationalMatrixOn (singlePLEGramian A B) {γ : ℝ | -2 * minEigenvalueRe A < γ} := by
  let S : Set ℝ := {γ : ℝ | -2 * minEigenvalueRe A < γ}
  let F : ℝ → Matrix n n ℝ := fun γ ↦ -A - (γ / 2) • (1 : Matrix n n ℝ)
  have hF_rat : IsRationalMatrixOn F S := by
    have hhalf : IsRationalFunctionOn (fun γ : ℝ ↦ γ / 2) S :=
      ((isRationalFunctionOn_id S).const_mul (1 / 2)).congr fun γ _ ↦ by ring
    have hshift : IsRationalMatrixOn (fun γ ↦ (γ / 2) • (1 : Matrix n n ℝ)) S :=
      IsRationalMatrixOn.smul hhalf (isRationalMatrixOn_const 1 S)
    exact (isRationalMatrixOn_const (-A) S).sub hshift
  have hQ_rat : IsRationalMatrixOn (fun _ : ℝ ↦ B * Bᵀ) S :=
    isRationalMatrixOn_const (B * Bᵀ) S
  have hHurw : ∀ γ ∈ S, (F γ).IsHurwitzStable :=
    fun _ hγ ↦ isHurwitzStable_neg_sub_half_smul_one_iff.mpr hγ
  have hLyap : ∀ γ ∈ S, F γ * singlePLEGramian A B γ + singlePLEGramian A B γ * (F γ)ᵀ =
      -(B * Bᵀ) := by
    intro γ hγ
    rw [singlePLEGramian_def]
    exact (hHurw γ hγ).mul_infiniteControllabilityGramian_add_mul_transpose B
  exact isRationalMatrixOn_of_lyapunov hF_rat hQ_rat hHurw hLyap

/-- For controllable `(A, B)`, `singlePLESol A B` is a rational matrix function on
`{γ : ℝ | -2 * minEigenvalueRe A < γ}`. -/
theorem isRationalMatrixOn_singlePLESol {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : Matrix.IsControllable A B) :
    IsRationalMatrixOn (singlePLESol A B) {γ : ℝ | -2 * minEigenvalueRe A < γ} := by
  have hdet : ∀ γ ∈ {γ : ℝ | -2 * minEigenvalueRe A < γ},
      (singlePLEGramian A B γ).det ≠ 0 :=
    fun _ hγ ↦ (posDef_singlePLEGramian hAB hγ).det_pos.ne'
  exact ((isRationalMatrixOn_singlePLEGramian A B).inv hdet).congr fun γ _ ↦
    (singlePLESol_def A B γ).symm

/-- Closed-loop complex eigenvalue multiset for `singlePLESol A B γ`: for controllable `(A, B)` and
`-2 * minEigenvalueRe A < γ`,
`eigenvalueMultiset (A - B * Bᵀ * singlePLESol A B γ) =
  (eigenvalueMultiset A).map (fun μ ↦ -μ - (γ : ℂ))`. -/
theorem eigenvalueMultiset_sub_singlePLESol {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    eigenvalueMultiset (A - B * Bᵀ * singlePLESol A B γ) =
      (eigenvalueMultiset A).map (fun μ ↦ -μ - (γ : ℂ)) :=
  (isSinglePLESolution_singlePLESol hAB hγ).eigenvalueMultiset_sub

/-- Closed-form trace `(Bᵀ * singlePLESol A B γ * B).trace = (Fintype.card n : ℝ) * γ + 2 * A.trace`
for controllable `(A, B)` and `-2 * minEigenvalueRe A < γ`. -/
theorem trace_transpose_mul_singlePLESol_mul {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    (Bᵀ * singlePLESol A B γ * B).trace = (Fintype.card n : ℝ) * γ + 2 * A.trace :=
  (isSinglePLESolution_singlePLESol hAB hγ).trace_transpose_mul_mul

end NonemptySinglePLE

end SinglePLETheory

/-! ### 4. Derivative Lyapunov Equation, Lower Bound, and Small-$\gamma$ Limit -/

section DerivativeAndSmallGamma

open scoped Matrix.Norms.Elementwise

section MatrixDerivHelpers

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {M : ℝ → Matrix l m ℝ} {N : ℝ → Matrix m n ℝ} {M' : Matrix l m ℝ} {N' : Matrix m n ℝ}
    {γ : ℝ} (hM : HasDerivAt M M' γ) (hN : HasDerivAt N N' γ) :
    HasDerivAt (fun s ↦ M s * N s) (M' * N γ + M γ * N') γ := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ ?_
  have hMi : ∀ j : m, HasDerivAt (fun s ↦ M s i j) (M' i j) γ :=
    fun j ↦ (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j
  have hNk : ∀ j : m, HasDerivAt (fun s ↦ N s j k) (N' j k) γ :=
    fun j ↦ (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hN) j)) k
  have hsum : HasDerivAt (fun s ↦ ∑ j : m, M s i j * N s j k)
      (∑ j : m, (M' i j * N γ j k + M γ i j * N' j k)) γ :=
    HasDerivAt.fun_sum fun j _ ↦ (hMi j).mul (hNk j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_smul {l n : Type*} [Finite l] [Finite n]
    {f : ℝ → ℝ} {M : ℝ → Matrix l n ℝ} {f' : ℝ} {M' : Matrix l n ℝ} {γ : ℝ}
    (hf : HasDerivAt f f' γ) (hM : HasDerivAt M M' γ) :
    HasDerivAt (fun s ↦ f s • M s) (f' • M γ + f γ • M') γ := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hMij : HasDerivAt (fun s ↦ M s i j) (M' i j) γ :=
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j
  simpa only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hf.fun_mul hMij

private lemma hasDerivAt_matrix_neg {l n : Type*} [Finite l] [Finite n]
    {M : ℝ → Matrix l n ℝ} {M' : Matrix l n ℝ} {γ : ℝ} (hM : HasDerivAt M M' γ) :
    HasDerivAt (fun s ↦ -M s) (-M') γ := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hMij : HasDerivAt (fun s ↦ M s i j) (M' i j) γ :=
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j
  simpa only [Matrix.neg_apply, Pi.neg_def] using hMij.neg

private lemma hasDerivAt_quadForm {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {γ : ℝ} (hM : HasDerivAt M M' γ) (v : n → ℝ) :
    HasDerivAt (fun s ↦ v ⬝ᵥ M s *ᵥ v) (v ⬝ᵥ M' *ᵥ v) γ := by
  have hMij : ∀ i j : n, HasDerivAt (fun s ↦ M s i j) (M' i j) γ :=
    fun i j ↦ (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j
  have hsum : HasDerivAt (fun s ↦ ∑ i : n, v i * ∑ j : n, M s i j * v j)
      (∑ i : n, v i * ∑ j : n, M' i j * v j) γ :=
    HasDerivAt.fun_sum fun i _ ↦
      (HasDerivAt.fun_sum fun j _ ↦ (hMij i j).mul_const (v j)).const_mul (v i)
  simpa only [dotProduct, Matrix.mulVec] using hsum

end MatrixDerivHelpers

section DerivativeLowerBound

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- `singlePLEGramian A B` is differentiable at every `γ` satisfying `-2 * minEigenvalueRe A < γ`.
-/
theorem differentiableAt_singlePLEGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) {γ : ℝ}
    (hγ : -2 * minEigenvalueRe A < γ) :
    DifferentiableAt ℝ (singlePLEGramian A B) γ :=
  (isRationalMatrixOn_singlePLEGramian A B).differentiableAt isOpen_Ioi hγ

/-- For controllable `(A, B)`, `singlePLESol A B` is differentiable at every `γ` satisfying
`-2 * minEigenvalueRe A < γ`. -/
theorem differentiableAt_singlePLESol {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    DifferentiableAt ℝ (singlePLESol A B) γ :=
  (isRationalMatrixOn_singlePLESol hAB).differentiableAt isOpen_Ioi hγ

/-- For controllable `(A, B)` and `-2 * minEigenvalueRe A < γ`, the closed-loop shifted matrix
`A - B * Bᵀ * singlePLESol A B γ + (γ / 2) • 1` is Hurwitz stable. -/
theorem isHurwitzStable_sub_singlePLESol_add_half_smul_one {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    (A - B * Bᵀ * singlePLESol A B γ + (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  rw [← spectralAbscissa_lt_zero_iff_isHurwitzStable, spectralAbscissa_add_smul_one]
  set P₀ := singlePLESol A B γ
  have hP₀ := isSinglePLESolution_singlePLESol hAB hγ
  have hunit : IsUnit P₀.det := isUnit_iff_ne_zero.mpr (posDef_singlePLESol hAB hγ).det_pos.ne'
  rw [hP₀.sub_mul_transpose_mul_eq, spectralAbscissa_sub_smul_one,
    spectralAbscissa_conj_of_isUnit hunit, spectralAbscissa_neg_eq_neg_minEigenvalueRe,
    minEigenvalueRe_transpose]
  linarith

/-- Closed-loop Lyapunov equation satisfied by `deriv (singlePLESol A B) γ`: for controllable
`(A, B)` and `-2 * minEigenvalueRe A < γ`, letting
`A_cl = A - B * Bᵀ * singlePLESol A B γ + (γ / 2) • 1`, we have
`A_clᵀ * deriv (singlePLESol A B) γ + deriv (singlePLESol A B) γ * A_cl = -singlePLESol A B γ`. -/
theorem deriv_singlePLESol_lyapunov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    (A - B * Bᵀ * singlePLESol A B γ + (γ / 2) • (1 : Matrix n n ℝ))ᵀ *
        deriv (singlePLESol A B) γ +
      deriv (singlePLESol A B) γ *
        (A - B * Bᵀ * singlePLESol A B γ + (γ / 2) • (1 : Matrix n n ℝ)) =
      -singlePLESol A B γ := by
  set P₀ : ℝ → Matrix n n ℝ := singlePLESol A B
  set P₀' : Matrix n n ℝ := deriv P₀ γ
  have hP₀ : HasDerivAt P₀ P₀' γ := (differentiableAt_singlePLESol hAB hγ).hasDerivAt
  have hP₀_symm : (P₀ γ)ᵀ = P₀ γ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_singlePLESol hAB hγ).isHermitian.eq
  have hd_left1 : HasDerivAt (fun s ↦ Aᵀ * P₀ s) (Aᵀ * P₀') γ := by
    simpa only [Matrix.zero_mul, zero_add] using hasDerivAt_matrix_mul (hasDerivAt_const γ Aᵀ) hP₀
  have hd_left2 : HasDerivAt (fun s ↦ P₀ s * A) (P₀' * A) γ := by
    simpa only [Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul hP₀ (hasDerivAt_const γ A)
  have hd_quad1 : HasDerivAt (fun s ↦ P₀ s * (B * Bᵀ)) (P₀' * (B * Bᵀ)) γ := by
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivAt_matrix_mul hP₀ (hasDerivAt_const γ (B * Bᵀ))
  have hd_quad : HasDerivAt (fun s ↦ P₀ s * B * Bᵀ * P₀ s)
      (P₀' * B * Bᵀ * P₀ γ + P₀ γ * B * Bᵀ * P₀') γ := by
    have hq := hasDerivAt_matrix_mul hd_quad1 hP₀
    simpa only [Matrix.mul_assoc] using hq
  have hd_lhs : HasDerivAt (fun s ↦ Aᵀ * P₀ s + P₀ s * A - P₀ s * B * Bᵀ * P₀ s)
      (Aᵀ * P₀' + P₀' * A - (P₀' * B * Bᵀ * P₀ γ + P₀ γ * B * Bᵀ * P₀')) γ :=
    (hd_left1.add hd_left2).sub hd_quad
  have hd_rhs : HasDerivAt (fun s ↦ -(s • P₀ s)) (-(P₀ γ + γ • P₀')) γ := by
    simpa only [one_smul] using
      hasDerivAt_matrix_neg (hasDerivAt_matrix_smul (hasDerivAt_id' γ) hP₀)
  have hev : (fun s ↦ Aᵀ * P₀ s + P₀ s * A - P₀ s * B * Bᵀ * P₀ s) =ᶠ[𝓝 γ]
      fun s ↦ -(s • P₀ s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hγ] with s hs
    exact (isSinglePLESolution_iff.mp (isSinglePLESolution_singlePLESol hAB hs)).2
  have hderiv_eq :
      Aᵀ * P₀' + P₀' * A - (P₀' * B * Bᵀ * P₀ γ + P₀ γ * B * Bᵀ * P₀') =
        -(P₀ γ + γ • P₀') :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hAclT : (A - B * Bᵀ * P₀ γ + (γ / 2) • (1 : Matrix n n ℝ))ᵀ =
      Aᵀ - P₀ γ * B * Bᵀ + (γ / 2) • (1 : Matrix n n ℝ) := by
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    congr 2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP₀_symm,
      Matrix.mul_assoc]
  rw [hAclT]
  have hexpand :
      (Aᵀ - P₀ γ * B * Bᵀ + (γ / 2) • (1 : Matrix n n ℝ)) * P₀' +
        P₀' * (A - B * Bᵀ * P₀ γ + (γ / 2) • (1 : Matrix n n ℝ)) =
      (Aᵀ * P₀' + P₀' * A - (P₀' * B * Bᵀ * P₀ γ + P₀ γ * B * Bᵀ * P₀')) + γ • P₀' := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    have hmul1 : P₀' * (B * Bᵀ * P₀ γ) = P₀' * B * Bᵀ * P₀ γ := by simp only [Matrix.mul_assoc]
    rw [hmul1]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexpand, hderiv_eq]
  abel

/-- **Parametric derivative lower bound for the single PLE**: for controllable `(A, B)` and
`-2 * minEigenvalueRe A < γ`,
`deriv (singlePLESol A B) γ - ((Fintype.card n * γ + 2 * A.trace)⁻¹) • singlePLESol A B γ` is
positive semidefinite. -/
theorem posSemidef_deriv_singlePLESol_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : -2 * minEigenvalueRe A < γ) :
    (deriv (singlePLESol A B) γ -
      (((Fintype.card n : ℝ) * γ + 2 * A.trace)⁻¹) • singlePLESol A B γ).PosSemidef := by
  set P₀ := singlePLESol A B γ
  set P₀' := deriv (singlePLESol A B) γ
  set A_cl := A - B * Bᵀ * P₀ + (γ / 2) • (1 : Matrix n n ℝ)
  set τ : ℝ := (Fintype.card n : ℝ) * γ + 2 * A.trace
  have hτ_pos : 0 < τ := card_mul_add_two_mul_trace_pos hγ
  have hτ_eq : (Bᵀ * P₀ * B).trace = τ := trace_transpose_mul_singlePLESol_mul hAB hγ
  have hP₀_pd : P₀.PosDef := posDef_singlePLESol hAB hγ
  have hP₀_symm : P₀ᵀ = P₀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP₀_pd.isHermitian.eq
  have hP₀_ple : Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀ = -(γ • P₀) :=
    (isSinglePLESolution_iff.mp (isSinglePLESolution_singlePLESol hAB hγ)).2
  have hAcl_P₀ : A_clᵀ * P₀ + P₀ * A_cl = -(P₀ * B * Bᵀ * P₀) := by
    have hAclT : A_clᵀ = Aᵀ - P₀ * B * Bᵀ + (γ / 2) • (1 : Matrix n n ℝ) := by
      dsimp only [A_cl]
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
      congr 2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP₀_symm,
        Matrix.mul_assoc]
    calc
      A_clᵀ * P₀ + P₀ * A_cl =
          (Aᵀ * P₀ + P₀ * A - P₀ * B * Bᵀ * P₀) + γ • P₀ - P₀ * B * Bᵀ * P₀ := by
        rw [hAclT]
        dsimp only [A_cl]
        rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        have hmul : P₀ * (B * Bᵀ * P₀) = P₀ * B * Bᵀ * P₀ := by simp only [Matrix.mul_assoc]
        rw [hmul]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      _ = -(γ • P₀) + γ • P₀ - P₀ * B * Bᵀ * P₀ := by rw [hP₀_ple]
      _ = -(P₀ * B * Bᵀ * P₀) := by abel
  have hAcl_P₀' : A_clᵀ * P₀' + P₀' * A_cl = -P₀ := deriv_singlePLESol_lyapunov hAB hγ
  have hQ_psd : (τ • P₀ - P₀ * B * Bᵀ * P₀).PosSemidef := by
    rw [← hτ_eq]
    exact posSemidef_trace_smul_sub_mul_transpose_mul B hP₀_pd
  have hcomb : A_clᵀ * (τ • P₀' - P₀) + (τ • P₀' - P₀) * A_cl =
      -(τ • P₀ - P₀ * B * Bᵀ * P₀) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc
      τ • (A_clᵀ * P₀') - A_clᵀ * P₀ + (τ • (P₀' * A_cl) - P₀ * A_cl) =
          τ • (A_clᵀ * P₀' + P₀' * A_cl) - (A_clᵀ * P₀ + P₀ * A_cl) := by
        rw [smul_add]
        abel
      _ = τ • (-P₀) - -(P₀ * B * Bᵀ * P₀) := by rw [hAcl_P₀', hAcl_P₀]
      _ = -(τ • P₀ - P₀ * B * Bᵀ * P₀) := by rw [smul_neg]; abel
  have hscaled_psd : (τ • P₀' - P₀).PosSemidef :=
    posSemidef_of_transpose_lyapunov (isHurwitzStable_sub_singlePLESol_add_half_smul_one hAB hγ)
      hQ_psd hcomb
  have hsmul_eq : τ⁻¹ • (τ • P₀' - P₀) = P₀' - τ⁻¹ • P₀ := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
  rw [← hsmul_eq]
  exact hscaled_psd.smul (inv_nonneg.mpr hτ_pos.le)

/-- For controllable `(A, B)`, `singlePLESol (-A) B` is differentiable at every `γ` satisfying
`2 * spectralAbscissa A < γ`. -/
theorem differentiableAt_singlePLESol_neg {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : 2 * spectralAbscissa A < γ) :
    DifferentiableAt ℝ (singlePLESol (-A) B) γ := by
  have hγ' : -2 * minEigenvalueRe (-A) < γ := by
    rw [minEigenvalueRe_neg_eq_neg_spectralAbscissa]
    linarith
  exact differentiableAt_singlePLESol (isControllable_neg_iff.mpr hAB) hγ'

/-- **Negated-drift derivative lower bound**: for controllable `(A, B)` and
`2 * spectralAbscissa A < γ`, the solution $X(\gamma) = P_0(-A, B, \gamma)$ satisfies
`deriv (singlePLESol (-A) B) γ - ((Fintype.card n * γ - 2 * A.trace)⁻¹) • singlePLESol (-A) B γ`
positive semidefinite. -/
theorem posSemidef_deriv_singlePLESol_neg_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) (hγ : 2 * spectralAbscissa A < γ) :
    (deriv (singlePLESol (-A) B) γ -
      (((Fintype.card n : ℝ) * γ - 2 * A.trace)⁻¹) • singlePLESol (-A) B γ).PosSemidef := by
  have hγ' : -2 * minEigenvalueRe (-A) < γ := by
    rw [minEigenvalueRe_neg_eq_neg_spectralAbscissa]
    linarith
  simpa only [Matrix.trace_neg, mul_neg, ← sub_eq_add_neg] using
    posSemidef_deriv_singlePLESol_sub (isControllable_neg_iff.mpr hAB) hγ'

end DerivativeLowerBound

section SmallGammaLimit

/-- **Small-$\gamma$ vanishing of the single PLE solution**: if `(A, B)` is controllable and all
complex eigenvalues of `A` lie on the imaginary axis (`IsControllableImagAxis A B`), then
`singlePLESol A B γ → 0` as `γ → 0⁺`. -/
theorem tendsto_singlePLESol_of_isControllableImagAxis {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} (h : IsControllableImagAxis A B) :
    Filter.Tendsto (singlePLESol A B) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  cases isEmpty_or_nonempty n
  · refine tendsto_const_nhds.congr fun γ ↦ ?_
    exact Subsingleton.elim 0 (singlePLESol A B γ)
  · have hAB : Matrix.IsControllable A B := (isControllableImagAxis_iff.mp h).1
    have hphi : minEigenvalueRe A = 0 := h.minEigenvalueRe_eq_zero
    have htr : A.trace = 0 := h.trace_eq_zero
    let N : ℝ := (Fintype.card n : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hNinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
    have hquad_tendsto : ∀ v : n → ℝ,
        Filter.Tendsto (fun γ ↦ v ⬝ᵥ singlePLESol A B γ *ᵥ v)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      intro v
      let q : ℝ → ℝ := fun γ ↦ v ⬝ᵥ singlePLESol A B γ *ᵥ v
      let q' : ℝ → ℝ := fun γ ↦ v ⬝ᵥ deriv (singlePLESol A B) γ *ᵥ v
      let g : ℝ → ℝ := fun γ ↦ γ ^ (-N⁻¹) * q γ
      let g' : ℝ → ℝ := fun γ ↦ γ ^ (-N⁻¹) * (q' γ - (N * γ)⁻¹ * q γ)
      have hg_deriv : ∀ γ ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' γ) γ := by
        intro γ hγ_mem
        have hγ_pos : 0 < γ := hγ_mem
        have hγ_ple : -2 * minEigenvalueRe A < γ := by linarith [hphi]
        have hq_deriv : HasDerivAt q (q' γ) γ :=
          hasDerivAt_quadForm (differentiableAt_singlePLESol hAB hγ_ple).hasDerivAt v
        have hrpow_deriv : HasDerivAt (fun s : ℝ ↦ s ^ (-N⁻¹))
            (-N⁻¹ * γ ^ (-N⁻¹ - 1)) γ :=
          Real.hasDerivAt_rpow_const (Or.inl hγ_pos.ne')
        refine (hrpow_deriv.mul hq_deriv).congr_deriv ?_
        have hrpow_sub : γ ^ (-N⁻¹ - 1) = γ ^ (-N⁻¹) * γ⁻¹ := by
          rw [Real.rpow_sub hγ_pos, Real.rpow_one, div_eq_mul_inv]
        dsimp only [g']
        rw [hrpow_sub, mul_inv]
        ring
      have hg'_nonneg : ∀ γ ∈ Set.Ioi (0 : ℝ), 0 ≤ g' γ := by
        intro γ hγ_mem
        have hγ_pos : 0 < γ := hγ_mem
        have hγ_ple : -2 * minEigenvalueRe A < γ := by linarith [hphi]
        have hpsd := posSemidef_deriv_singlePLESol_sub hAB hγ_ple
        rw [htr, mul_zero, add_zero] at hpsd
        have hdiff_nn : 0 ≤ q' γ - (N * γ)⁻¹ * q γ := by
          have hnn := hpsd.dotProduct_mulVec_nonneg v
          simpa only [q, q', N, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul] using hnn
        exact mul_nonneg (Real.rpow_nonneg hγ_pos.le _) hdiff_nn
      have hg_mono : MonotoneOn g (Set.Ioi (0 : ℝ)) := by
        have hcont : ContinuousOn g (Set.Ioi (0 : ℝ)) :=
          fun γ hγ ↦ (hg_deriv γ hγ).continuousAt.continuousWithinAt
        have hderiv_within : ∀ γ ∈ interior (Set.Ioi (0 : ℝ)),
            HasDerivWithinAt g (g' γ) (interior (Set.Ioi (0 : ℝ))) γ := by
          rw [isOpen_Ioi.interior_eq]
          exact fun γ hγ ↦ (hg_deriv γ hγ).hasDerivWithinAt
        exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont hderiv_within
          (by rwa [isOpen_Ioi.interior_eq])
      have hrpow_tendsto : Filter.Tendsto (fun γ : ℝ ↦ γ ^ N⁻¹ * q 1)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont0 : ContinuousAt (fun γ : ℝ ↦ γ ^ N⁻¹) 0 :=
          Real.continuousAt_rpow_const 0 N⁻¹ (Or.inr hNinv_pos.le)
        have hlim0 : Filter.Tendsto (fun γ : ℝ ↦ γ ^ N⁻¹)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ N⁻¹)) :=
          hcont0.tendsto.mono_left nhdsWithin_le_nhds
        rw [Real.zero_rpow hNinv_pos.ne'] at hlim0
        simpa only [zero_mul] using hlim0.mul_const (q 1)
      refine squeeze_zero' ?_ ?_ hrpow_tendsto
      · filter_upwards [self_mem_nhdsWithin] with γ hγ_mem
        have hγ_pos : 0 < γ := hγ_mem
        have hγ_ple : -2 * minEigenvalueRe A < γ := by linarith [hphi]
        simpa only [q, star_trivial] using
          (posDef_singlePLESol hAB hγ_ple).posSemidef.dotProduct_mulVec_nonneg v
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with γ hγ
        have hγ_pos : 0 < γ := hγ.1
        have hgle : g γ ≤ g 1 := hg_mono hγ_pos zero_lt_one hγ.2
        have hg1 : g 1 = q 1 := by simp [g]
        rw [hg1] at hgle
        have hmul := mul_le_mul_of_nonneg_left hgle (Real.rpow_nonneg hγ_pos.le N⁻¹)
        have hcancel : γ ^ N⁻¹ * (γ ^ (-N⁻¹) * q γ) = q γ := by
          rw [← mul_assoc, ← Real.rpow_add hγ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        rwa [hcancel] at hmul
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    let ei : n → ℝ := Pi.single i 1
    let ej : n → ℝ := Pi.single j 1
    have hpolar : ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0),
        singlePLESol A B γ i j =
          (1 / 2 : ℝ) *
            (((ei + ej) ⬝ᵥ singlePLESol A B γ *ᵥ (ei + ej)) -
              (ei ⬝ᵥ singlePLESol A B γ *ᵥ ei) -
              (ej ⬝ᵥ singlePLESol A B γ *ᵥ ej)) := by
      filter_upwards [self_mem_nhdsWithin] with γ hγ_mem
      have hγ_pos : 0 < γ := hγ_mem
      have hγ_ple : -2 * minEigenvalueRe A < γ := by linarith [hphi]
      set P := singlePLESol A B γ
      have hPsymm : P j i = P i j := by
        have hsymm : Pᵀ = P := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (posDef_singlePLESol hAB hγ_ple).isHermitian.eq
        exact congr_fun₂ hsymm i j
      have hii : ei ⬝ᵥ P *ᵥ ei = P i i := by simp [ei]
      have hjj : ej ⬝ᵥ P *ᵥ ej = P j j := by simp [ej]
      have hij : ei ⬝ᵥ P *ᵥ ej = P i j := by simp [ei, ej]
      have hji : ej ⬝ᵥ P *ᵥ ei = P j i := by simp [ei, ej]
      have hsum : (ei + ej) ⬝ᵥ P *ᵥ (ei + ej) = P i i + P i j + P j i + P j j := by
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hii, hij, hji, hjj]
        ring
      rw [hsum, hii, hjj, hPsymm]
      ring
    have hrhs_tendsto :
        Filter.Tendsto
          (fun γ ↦ (1 / 2 : ℝ) *
            (((ei + ej) ⬝ᵥ singlePLESol A B γ *ᵥ (ei + ej)) -
              (ei ⬝ᵥ singlePLESol A B γ *ᵥ ei) -
              (ej ⬝ᵥ singlePLESol A B γ *ᵥ ej)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using
        (((hquad_tendsto (ei + ej)).sub (hquad_tendsto ei)).sub (hquad_tendsto ej)).const_mul
          (1 / 2 : ℝ)
    exact hrhs_tendsto.congr' (hpolar.mono fun _ hEq ↦ hEq.symm)

end SmallGammaLimit

end DerivativeAndSmallGamma

/-! ### 5. Concrete `Fin 2` Double-Integrator Non-Vacuity Witness -/

section FinTwoWitness

/-- Non-vacuity witness on `Fin 2`: the `2 × 2` double-integrator pair `(A, B)` satisfies
`IsControllableImagAxis A B`, so for every `γ > 0`, `singlePLESol A B γ` is the unique solution of
`IsSinglePLESolution A B γ`, obeys the derivative lower bound, and converges to `0` as `γ → 0⁺`. -/
theorem exists_fin_two_isControllableImagAxis :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      IsControllableImagAxis A B ∧
        (∀ γ > 0, ∃! P₀, IsSinglePLESolution A B γ P₀) ∧
        Filter.Tendsto (singlePLESol A B) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    have hv1 : v 1 = 0 := by
      have h0 := congrFun hBv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply] at h0
      simpa [B] using h0
    have hv0 : v 0 = 0 := by
      have h1 := congrFun hAv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply] at h1
      simpa [A, hv1] using h1
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have himag : ∀ μ ∈ eigenvalueMultiset A, μ.re = 0 := by
    intro μ hμ
    rw [mem_eigenvalueMultiset_iff_aeval_charpoly] at hμ
    have hchar : A.charpoly = Polynomial.X ^ 2 := by
      rw [Matrix.charpoly_fin_two]
      have htr : A.trace = 0 := by simp [A, Matrix.trace]
      have hdet : A.det = 0 := by simp [A, Matrix.det_fin_two]
      simp [htr, hdet]
    rw [hchar, map_pow, Polynomial.aeval_X, sq_eq_zero_iff] at hμ
    simp [hμ]
  have hIA : IsControllableImagAxis A B := isControllableImagAxis_iff.mpr ⟨hctrl, himag⟩
  refine ⟨A, B, hIA, ?_, tendsto_singlePLESol_of_isControllableImagAxis hIA⟩
  intro γ hγ
  rw [existsUnique_isSinglePLESolution_iff hctrl, hIA.minEigenvalueRe_eq_zero]
  linarith

end FinTwoWitness

end Papers.arxiv_2609_07281
