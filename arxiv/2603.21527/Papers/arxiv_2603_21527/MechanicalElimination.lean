module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21527.ConstraintManifold
public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Mechanical Elimination of Redundant Dimensionless Quantities

Formalization of Section 3.3 of Umpei Miyamoto, *A linear-algebraic formulation of dimensional
analysis with constraints* (`arXiv:2603.21527v2`), establishing the reduced constraint matrix
`C = J E (Eᵀ E)⁻¹`, the integrated constant-`C` relation `C ln π = c`, and Gauss-Jordan
row-echelon reduction. See `Papers.arxiv_2603_21527.LocalElimination` for the local nonlinear
implicit-function elimination theorems.

## Main declarations

- `Papers.arxiv_2603_21527.mulVec_row_jacobian_eq_zero_of_scaleInvariant`: each row `j_k` of a
  scale-invariant Jacobian satisfies `A j_k = 0` (Eq. 39).
- `Papers.arxiv_2603_21527.exists_mul_transpose_eq_of_scaleInvariant`,
  `Papers.arxiv_2603_21527.reducedConstraintMatrix_mul_transpose`,
  `Papers.arxiv_2603_21527.eq_reducedConstraintMatrix_of_mul_transpose_eq`: existence and
  uniqueness of `C = J E (Eᵀ E)⁻¹` (defined in `Defs.lean`) satisfying `J = C Eᵀ` (Eqs. 40–41).
- `Papers.arxiv_2603_21527.mulVec_reducedConstraintMatrix_mulVec_transpose`,
  `Papers.arxiv_2603_21527.toEuclideanLin_reducedConstraintMatrix_comp_transpose`,
  `Papers.arxiv_2603_21527.reducedConstraintMatrix_deriv_logVec_piVec_eq_zero`: linear and curve
  forms of `C δ(ln π) = 0` (Eqs. 42–43).
- `Papers.arxiv_2603_21527.reducedConstraintMatrix_mulVec_logVec_piVec_const_of_constant`,
  `Papers.arxiv_2603_21527.reducedConstraintMatrix_mulVec_logVec_piVec_const_on_Icc`: integrated
  constant-`C` relation `C ln π = c` on connected open domains and along constraint curves
  (Eq. 44).
- `Papers.arxiv_2603_21527.rank_reducedConstraintMatrix_eq_rank_mul`,
  `Papers.arxiv_2603_21527.rank_reducedConstraintMatrix`,
  `Papers.arxiv_2603_21527.effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix`: equality
  `rank C = rank J` and `d_eff = d - rank C` (Eq. 45).
- `Papers.arxiv_2603_21527.pivotCoord_eq_neg_sum_freeCoords_of_mulVec_eq_zero`,
  `Papers.arxiv_2603_21527.kerMulVecLinEquivFreeCols`,
  `Papers.arxiv_2603_21527.isUnit_submatrix_pivotColumns`,
  `Papers.arxiv_2603_21527.exists_rowReduce_freeAndPivot_of_reducedConstraintMatrix`: Steps 1–4
  Gauss-Jordan row reduction of `C` expressing pivot coordinates via free coordinates and
  identifying the invertible `ℓ × ℓ` pivot submatrix.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2603.21527v2`, Section 3.3):
  - Equations (39)–(41): `mulVec_row_jacobian_eq_zero_of_scaleInvariant`,
    `exists_mul_transpose_eq_of_scaleInvariant`, `reducedConstraintMatrix_mul_transpose`,
    `eq_reducedConstraintMatrix_of_mul_transpose_eq`.
  - Equations (42)–(43): `mulVec_reducedConstraintMatrix_mulVec_transpose`,
    `toEuclideanLin_reducedConstraintMatrix_comp_transpose`,
    `reducedConstraintMatrix_deriv_logVec_piVec_eq_zero`.
  - Equation (44): `reducedConstraintMatrix_mulVec_logVec_piVec_const_of_constant`,
    `reducedConstraintMatrix_mulVec_logVec_piVec_const_on_Icc`.
  - Equation (45): `rank_reducedConstraintMatrix_eq_rank_mul`, `rank_reducedConstraintMatrix`,
    `effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix`.
  - Steps 1–4: `pivotCoord_eq_neg_sum_freeCoords_of_mulVec_eq_zero`,
    `kerMulVecLinEquivFreeCols`, `isUnit_submatrix_pivotColumns`,
    `exists_rowReduce_freeAndPivot_of_reducedConstraintMatrix`.

## Formalization notes

None in Section 3.3.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Matrix Module Set Topology
open scoped Matrix

/-! ### Factorization `J = C Eᵀ` and the reduced constraint matrix `C = J E (Eᵀ E)⁻¹` -/

section ReducedMatrix

/-- If `J` is scale-invariant (`im Aᵀ ≤ ker J`), then every row of `J` (i.e. every column `j_k`
of `Jᵀ`) lies in `ker A`, satisfying `A *ᵥ j_k = 0`. -/
theorem mulVec_row_jacobian_eq_zero_of_scaleInvariant {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) (i : Fin l) :
    A *ᵥ J i = 0 := by
  have hmul : J * Aᵀ = 0 :=
    (isScaleInvariantJacobian_iff_mul_transpose_eq_zero A J).1 hJA
  ext r
  have h0 := congrFun (congrFun hmul i) r
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h0
  simpa [Matrix.mulVec, dotProduct, mul_comm] using h0

/-- Under `im Aᵀ ≤ ker J`, every row of `J` lies in `ker A = im E`, so there exists
`C : Matrix (Fin l) (Fin d) ℝ` with `C * Eᵀ = J`. -/
theorem exists_mul_transpose_eq_of_scaleInvariant {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) :
    ∃ C : Matrix (Fin l) (Fin d) ℝ, C * Eᵀ = J := by
  have hrow : ∀ i : Fin l, ∃ c : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin E c = WithLp.toLp 2 (J i) := fun i ↦ by
    have hker : WithLp.toLp 2 (J i) ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
      rw [LinearMap.mem_ker]
      exact (WithLp.equiv 2 (Fin m → ℝ)).injective
        (mulVec_row_jacobian_eq_zero_of_scaleInvariant hJA i)
    rw [← hE.range_toEuclideanLin_eq_ker] at hker
    exact hker
  choose c hc using hrow
  refine ⟨Matrix.of fun i k ↦ c i k, ?_⟩
  ext i j
  have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hc i)
  change ∑ k : Fin d, (c i k) * E j k = J i j
  simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm] using hcol

/-- Uniqueness of the reduced constraint matrix `C`: any matrix satisfying `C * Eᵀ = J` equals
`J E (Eᵀ E)⁻¹` (Eq. 41). -/
theorem eq_reducedConstraintMatrix_of_mul_transpose_eq {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {J : Matrix (Fin l) (Fin n) ℝ}
    {C : Matrix (Fin l) (Fin d) ℝ} (hCE : C * Eᵀ = J) :
    C = reducedConstraintMatrix J E := by
  have hinv : (Eᵀ * E) * (Eᵀ * E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hE.isUnit_transpose_mul_self)
  calc C = C * 1 := (Matrix.mul_one C).symm
    _ = C * ((Eᵀ * E) * (Eᵀ * E)⁻¹) := by rw [hinv]
    _ = (C * Eᵀ) * E * (Eᵀ * E)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = J * E * (Eᵀ * E)⁻¹ := by rw [hCE]
    _ = reducedConstraintMatrix J E := rfl

/-- Factorization `C Eᵀ = J` for `C = reducedConstraintMatrix J E` under scale invariance
(Eq. 40). -/
theorem reducedConstraintMatrix_mul_transpose {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) :
    reducedConstraintMatrix J E * Eᵀ = J := by
  obtain ⟨C, hCE⟩ := exists_mul_transpose_eq_of_scaleInvariant hE hJA
  rwa [← eq_reducedConstraintMatrix_of_mul_transpose_eq hE hCE]

/-- Pullback of the linearized constraint to dimensionless coordinates:
`C (Eᵀ δy) = J δy` (Eq. 43). -/
theorem mulVec_reducedConstraintMatrix_mulVec_transpose {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) (dy : Fin n → ℝ) :
    reducedConstraintMatrix J E *ᵥ (Eᵀ *ᵥ dy) = J *ᵥ dy := by
  rw [Matrix.mulVec_mulVec, reducedConstraintMatrix_mul_transpose hE hJA]

/-- Linear-map composition form of `C Eᵀ = J` on Euclidean spaces. -/
theorem toEuclideanLin_reducedConstraintMatrix_comp_transpose {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) :
    (Matrix.toEuclideanLin (reducedConstraintMatrix J E)).comp (Matrix.toEuclideanLin Eᵀ) =
      Matrix.toEuclideanLin J := by
  ext dy i
  exact congrFun (mulVec_reducedConstraintMatrix_mulVec_transpose hE hJA (WithLp.ofLp dy)) i

/-- Along any differentiable curve `x(t)` in `ℝ_{>0}^n` remaining on `ψ(ln x(s)) = 0` near `t`
with scale-invariant Jacobian at `ln x(t)`, the velocity of `ln π(x(t))` satisfies
`C (d/dt ln π(x(t))) = 0` (Eq. 43). -/
theorem reducedConstraintMatrix_deriv_logVec_piVec_eq_zero {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {x : ℝ → Fin n → ℝ} {t : ℝ} (hx_pos : IsPosVec (x t))
    (hx_diff : DifferentiableAt ℝ x t)
    (hψ_diff : DifferentiableAt ℝ ψ (logVec (x t)))
    (hJA : IsScaleInvariantJacobian A (jacobianMatrix ψ (logVec (x t))))
    (hcurve : ∀ᶠ s in 𝓝 t, ψ (logVec (x s)) = 0) :
    reducedConstraintMatrix (jacobianMatrix ψ (logVec (x t))) E *ᵥ
      WithLp.ofLp (deriv (fun s ↦ logVec (piVec E (x s))) t) = 0 := by
  have hpos_ev : ∀ᶠ s in 𝓝 t, IsPosVec (x s) :=
    hx_diff.continuousAt.eventually ((isOpen_isPosVec n).mem_nhds hx_pos)
  have hlog_at : DifferentiableAt ℝ (logVec (n := n)) (x t) :=
    (contDiffOn_logVec.contDiffAt ((isOpen_isPosVec n).mem_nhds hx_pos)).differentiableAt
      one_ne_zero
  have hlog_x : DifferentiableAt ℝ (fun s ↦ logVec (x s)) t := hlog_at.comp t hx_diff
  have hpi_ev : (fun s ↦ logVec (piVec E (x s))) =ᶠ[𝓝 t]
      fun s ↦ Matrix.toEuclideanLin Eᵀ (logVec (x s)) := by
    filter_upwards [hpos_ev] with s hs
    exact logVec_piVec E hs
  let LEt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin Eᵀ).toContinuousLinearMap
  have hLderiv : HasDerivAt (fun s ↦ LEt (logVec (x s)))
      (LEt (deriv (fun s ↦ logVec (x s)) t)) t :=
    LEt.hasFDerivAt.comp_hasDerivAt t hlog_x.hasDerivAt
  have hpi_deriv : deriv (fun s ↦ logVec (piVec E (x s))) t =
      Matrix.toEuclideanLin Eᵀ (deriv (fun s ↦ logVec (x s)) t) := by
    rw [hpi_ev.deriv_eq]
    exact hLderiv.deriv
  have hψ_deriv0 : fderiv ℝ ψ (logVec (x t)) (deriv (fun s ↦ logVec (x s)) t) = 0 := by
    have hcomp := hψ_diff.hasFDerivAt.comp_hasDerivAt t hlog_x.hasDerivAt
    have hconst : HasDerivAt (fun s ↦ ψ (logVec (x s))) 0 t :=
      (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin l))).congr_of_eventuallyEq hcurve
    exact hcomp.unique hconst
  have hJ_deriv0 : jacobianMatrix ψ (logVec (x t)) *ᵥ
      WithLp.ofLp (deriv (fun s ↦ logVec (x s)) t) = 0 := by
    have h0 := congrArg WithLp.ofLp hψ_deriv0
    have hlin := congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) ↦
      WithLp.ofLp (L (deriv (fun s ↦ logVec (x s)) t)))
      (toEuclideanLin_jacobianMatrix ψ (logVec (x t)))
    exact hlin.trans h0
  rw [hpi_deriv]
  change reducedConstraintMatrix (jacobianMatrix ψ (logVec (x t))) E *ᵥ
      (Eᵀ *ᵥ WithLp.ofLp (deriv (fun s ↦ logVec (x s)) t)) = 0
  rw [mulVec_reducedConstraintMatrix_mulVec_transpose hE hJA, hJ_deriv0]

private lemma fderiv_eq_toEuclideanLin_mul_transpose {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {z : EuclideanSpace ℝ (Fin n)}
    (hscale : IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {C : Matrix (Fin l) (Fin d) ℝ}
    (hC : reducedConstraintMatrix (jacobianMatrix ψ z) E = C) :
    fderiv ℝ ψ z = (Matrix.toEuclideanLin (C * Eᵀ)).toContinuousLinearMap := by
  ext v i
  have hCE : C * Eᵀ = jacobianMatrix ψ z := by
    rw [← hC]
    exact reducedConstraintMatrix_mul_transpose hE hscale
  rw [hCE]
  have hlin := congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) ↦
    (L v) i) (toEuclideanLin_jacobianMatrix ψ z)
  exact hlin.symm

/-- When `reducedConstraintMatrix (jacobianMatrix ψ z) E = C` is constant on an open
preconnected domain `U` with scale-invariant differentiable constraint `ψ`, `C ln π(x)` takes a
constant value `c` across `{x | IsPosVec x ∧ logVec x ∈ U ∧ ψ (logVec x) = 0}` (Eq. 44). -/
theorem reducedConstraintMatrix_mulVec_logVec_piVec_const_of_constant {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_pre : IsPreconnected U)
    (hψ : DifferentiableOn ℝ ψ U)
    (hscale : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {C : Matrix (Fin l) (Fin d) ℝ}
    (hC : ∀ z ∈ U, reducedConstraintMatrix (jacobianMatrix ψ z) E = C) :
    ∃ c : Fin l → ℝ, ∀ x : Fin n → ℝ,
      IsPosVec x → logVec x ∈ U → ψ (logVec x) = 0 →
        C *ᵥ WithLp.ofLp (logVec (piVec E x)) = c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, fun _ _ hxU _ ↦ hxU.elim⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (Matrix.toEuclideanLin (C * Eᵀ)).toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) := fun y ↦ ψ y - L y
  have hg_diff : DifferentiableOn ℝ g U := hψ.sub L.differentiable.differentiableOn
  have hg_fderiv : Set.EqOn (fderiv ℝ g) 0 U := fun z hz ↦ by
    have hψz : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
      (hψ.differentiableAt (hU_open.mem_nhds hz)).hasFDerivAt
    have hf : fderiv ℝ ψ z = L :=
      fderiv_eq_toEuclideanLin_mul_transpose hE (hscale z hz) (hC z hz)
    have hgz : HasFDerivAt g (fderiv ℝ ψ z - L) z := hψz.sub L.hasFDerivAt
    rw [hf, sub_self] at hgz
    exact hgz.fderiv
  refine ⟨-WithLp.ofLp (g y₀), fun x hx hxU hψx ↦ ?_⟩
  have hconst : g (logVec x) = g y₀ :=
    hU_open.is_const_of_fderiv_eq_zero hU_pre hg_diff hg_fderiv hxU hy₀
  have hL : L (logVec x) = -g y₀ := by
    have hsub : ψ (logVec x) - L (logVec x) = g y₀ := hconst
    rw [hψx, zero_sub] at hsub
    exact neg_eq_iff_eq_neg.mp hsub
  calc C *ᵥ WithLp.ofLp (logVec (piVec E x))
      = C *ᵥ (Eᵀ *ᵥ WithLp.ofLp (logVec x)) := by
          rw [logVec_piVec E hx]
          rfl
    _ = (C * Eᵀ) *ᵥ WithLp.ofLp (logVec x) := Matrix.mulVec_mulVec _ _ _
    _ = WithLp.ofLp (L (logVec x)) := rfl
    _ = -WithLp.ofLp (g y₀) := by rw [hL]; rfl

/-- Along any differentiable curve `x : ℝ → Fin n → ℝ` on `[a, b]` lying in `ℝ_{>0}^n` and on a
constant level `ψ (logVec (x s)) = c₀` where the reduced constraint matrix `C` is constant,
`C ln π(x)` is constant across `[a, b]` (Eq. 44). -/
theorem reducedConstraintMatrix_mulVec_logVec_piVec_const_on_Icc {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → Fin n → ℝ}
    {C : Matrix (Fin l) (Fin d) ℝ} {c₀ : EuclideanSpace ℝ (Fin l)}
    (hx_pos : ∀ s ∈ Set.Icc a b, IsPosVec (x s))
    (hx_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ x s)
    (hψ_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ ψ (logVec (x s)))
    (hscale : ∀ s ∈ Set.Icc a b,
      IsScaleInvariantJacobian A (jacobianMatrix ψ (logVec (x s))))
    (hC : ∀ s ∈ Set.Icc a b,
      reducedConstraintMatrix (jacobianMatrix ψ (logVec (x s))) E = C)
    (hcurve : ∀ s ∈ Set.Icc a b, ψ (logVec (x s)) = c₀) :
    C *ᵥ WithLp.ofLp (logVec (piVec E (x b))) =
      C *ᵥ WithLp.ofLp (logVec (piVec E (x a))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (Matrix.toEuclideanLin (C * Eᵀ)).toContinuousLinearMap
  let G : ℝ → EuclideanSpace ℝ (Fin l) := fun s ↦ L (logVec (x s))
  have hG_eq : ∀ s ∈ Set.Icc a b,
      WithLp.ofLp (G s) = C *ᵥ WithLp.ofLp (logVec (piVec E (x s))) := fun s hs ↦ by
    change (C * Eᵀ) *ᵥ WithLp.ofLp (logVec (x s)) = _
    rw [← Matrix.mulVec_mulVec, logVec_piVec E (hx_pos s hs)]
    rfl
  have hlog_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ (fun t ↦ logVec (x t)) s :=
    fun s hs ↦ by
      have hlog_at : DifferentiableAt ℝ (logVec (n := n)) (x s) :=
        (contDiffOn_logVec.contDiffAt
          ((isOpen_isPosVec n).mem_nhds (hx_pos s hs))).differentiableAt one_ne_zero
      exact hlog_at.comp s (hx_diff s hs)
  have hG_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ G s := fun s hs ↦
    L.differentiableAt.comp s (hlog_diff s hs)
  have hG_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt G 0 s := fun s hs ↦ by
    have hs' : s ∈ Set.Icc a b := Ioo_subset_Icc_self hs
    have hcurve_ev : ∀ᶠ t in 𝓝 s, ψ (logVec (x t)) = c₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact hcurve t (Ioo_subset_Icc_self ht)
    have hcomp := (hψ_diff s hs').hasFDerivAt.comp_hasDerivAt s (hlog_diff s hs').hasDerivAt
    have hconst : HasDerivAt (fun t ↦ ψ (logVec (x t))) 0 s :=
      (hasDerivAt_const s c₀).congr_of_eventuallyEq hcurve_ev
    have h0 : fderiv ℝ ψ (logVec (x s)) (deriv (fun t ↦ logVec (x t)) s) = 0 :=
      hcomp.unique hconst
    have hf : fderiv ℝ ψ (logVec (x s)) = L :=
      fderiv_eq_toEuclideanLin_mul_transpose hE (hscale s hs') (hC s hs')
    rw [hf] at h0
    have hL : HasDerivAt G (L (deriv (fun t ↦ logVec (x t)) s)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (hlog_diff s hs').hasDerivAt
    rwa [h0] at hL
  rw [← hG_eq b (right_mem_Icc.2 hab), ← hG_eq a (left_mem_Icc.2 hab)]
  ext i
  let p : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ := EuclideanSpace.proj i
  let fi : ℝ → ℝ := fun s ↦ p (G s)
  have hfi_cont : ContinuousOn fi (Set.Icc a b) := fun s hs ↦
    (p.continuous.continuousAt.comp (hG_diff s hs).continuousAt).continuousWithinAt
  have hfi_diff : DifferentiableOn ℝ fi (Set.Ioo a b) := fun s hs ↦
    (p.differentiableAt.comp s (hG_diff s (Ioo_subset_Icc_self hs))).differentiableWithinAt
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope fi hlt hfi_cont hfi_diff
  have hderiv_i : HasDerivAt fi 0 s := by
    have hp : HasDerivAt fi (p 0) s := p.hasFDerivAt.comp_hasDerivAt s (hG_deriv s hs)
    rwa [map_zero] at hp
  rw [hderiv_i.deriv] at hslope
  have hsub0 : fi b - fi a = 0 :=
    (div_eq_zero_iff.1 hslope.symm).resolve_right (sub_ne_zero.2 hlt.ne')
  exact sub_eq_zero.1 hsub0

/-- Even without scale invariance, `rank C = rank (J E)` because `(Eᵀ E)⁻¹` is invertible. -/
theorem rank_reducedConstraintMatrix_eq_rank_mul {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    (reducedConstraintMatrix J E).rank = (J * E).rank := by
  have hinv : (Eᵀ * E)⁻¹ * (Eᵀ * E) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hE.isUnit_transpose_mul_self)
  have hmul : reducedConstraintMatrix J E * (Eᵀ * E) = J * E := by
    rw [reducedConstraintMatrix_def, Matrix.mul_assoc, hinv, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · exact Matrix.rank_mul_le_left (J * E) (Eᵀ * E)⁻¹
  · rw [← hmul]
    exact Matrix.rank_mul_le_left (reducedConstraintMatrix J E) (Eᵀ * E)

/-- For a scale-invariant constraint, `rank C = rank J` (Section 3.3). -/
theorem rank_reducedConstraintMatrix {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) :
    (reducedConstraintMatrix J E).rank = J.rank := by
  refine le_antisymm ?_ ?_
  · rw [rank_reducedConstraintMatrix_eq_rank_mul hE]
    exact Matrix.rank_mul_le_left J E
  · calc J.rank = (reducedConstraintMatrix J E * Eᵀ).rank :=
        congrArg Matrix.rank (reducedConstraintMatrix_mul_transpose hE hJA).symm
      _ ≤ (reducedConstraintMatrix J E).rank :=
        Matrix.rank_mul_le_left (reducedConstraintMatrix J E) Eᵀ

/-- Effective dimensionless count in terms of the reduced constraint matrix:
`d_eff = d - rank C` (Eq. 45). -/
theorem effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    effectiveDimlessCount J E = d - (reducedConstraintMatrix J E).rank := by
  rw [effectiveDimlessCount_eq_sub_rank, rank_reducedConstraintMatrix_eq_rank_mul hE]

end ReducedMatrix

/-! ### Step 4: Gauss-Jordan row reduction of `C`, free columns, and pivot elimination -/

section RowEchelonReduction

/-- Explicit pivot-variable elimination formula from Step 4: for every `v` satisfying `C *ᵥ v = 0`,
each pivot coordinate `v (pivotColumn C i)` is linearly determined by the free coordinates via
the negated entries of the reduced row echelon form `TauCeti.rowReduceMatrix`. -/
theorem pivotCoord_eq_neg_sum_freeCoords_of_mulVec_eq_zero {F : Type*} [Field F] [DecidableEq F]
    {l d : ℕ} {C : Matrix (Fin l) (Fin d) F} {v : Fin d → F} (hv : C *ᵥ v = 0)
    (i : Fin (TauCeti.rowReduce (List.ofFn C)).length) :
    v (TauCeti.pivotColumn (List.ofFn C) i) =
      - ∑ k : {k : Fin d // TauCeti.IsFreeColumn (List.ofFn C) k},
          TauCeti.rowReduceMatrix (List.ofFn C) i k.1 * v k.1 := by
  have hsum := TauCeti.eq_sum_smul_kernelVector_of_mulVec_eq_zero C hv
  have hpt := congrFun hsum (TauCeti.pivotColumn (List.ofFn C) i)
  rw [Finset.sum_apply] at hpt
  rw [hpt, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, TauCeti.kernelVector_pivotColumn k.2 i, smul_eq_mul, mul_neg, mul_comm]

/-- Linear isomorphism between arbitrary choices of values on the free columns of `C` and `ker C`,
identifying the free columns as an independent parameterization of the solution space. -/
noncomputable def kerMulVecLinEquivFreeCols {F : Type*} [Field F] [DecidableEq F] {l d : ℕ}
    (C : Matrix (Fin l) (Fin d) F) :
    ({k : Fin d // TauCeti.IsFreeColumn (List.ofFn C) k} → F) ≃ₗ[F]
      LinearMap.ker C.mulVecLin where
  toFun w := ⟨∑ k : {k : Fin d // TauCeti.IsFreeColumn (List.ofFn C) k},
      w k • TauCeti.kernelVector (List.ofFn C) k.1, by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact TauCeti.mulVec_kernelVector C k.1⟩
  invFun v k := v.1 k.1
  left_inv w := by
    ext k
    change (∑ k' : {k' : Fin d // TauCeti.IsFreeColumn (List.ofFn C) k'},
      w k' • TauCeti.kernelVector (List.ofFn C) k'.1) k.1 = w k
    rw [Finset.sum_apply, Finset.sum_eq_single k
      (fun k' _ hne ↦ by
        rw [Pi.smul_apply, TauCeti.kernelVector_apply_of_isFreeColumn k.2,
          ite_eq_right fun h ↦ hne (Subtype.ext h.symm), smul_zero])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    rw [Pi.smul_apply, TauCeti.kernelVector_apply_of_isFreeColumn k.2,
      ite_eq_left rfl, smul_eq_mul, mul_one]
  right_inv v := by
    ext c
    have hv : C *ᵥ v.1 = 0 := by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using v.2
    exact (congrFun (TauCeti.eq_sum_smul_kernelVector_of_mulVec_eq_zero C hv) c).symm
  map_add' w₁ w₂ := by
    ext c
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' a w := by
    ext c
    simp [Finset.smul_sum, smul_smul]

/-- When `C : Matrix (Fin l) (Fin d) F` has full row rank `C.rank = l`, Gauss-Jordan reduction
records `l` distinct pivot columns whose `l × l` submatrix `C.submatrix id pivIdx` is
invertible. -/
theorem isUnit_submatrix_pivotColumns {F : Type*} [Field F] [DecidableEq F] {l d : ℕ}
    (C : Matrix (Fin l) (Fin d) F) (hCrank : C.rank = l) :
    have hlen : (TauCeti.rowReduce (List.ofFn C)).length = l :=
      (TauCeti.length_rowReduce_ofFn C).trans hCrank
    let pivIdx : Fin l → Fin d := fun i ↦ TauCeti.pivotColumn (List.ofFn C) (i.cast hlen.symm)
    Function.Injective pivIdx ∧ IsUnit (C.submatrix id pivIdx) := by
  intro hlen pivIdx
  have hinj : Function.Injective pivIdx := by
    intro i j hij
    have hcast := TauCeti.pivotColumn_injective (List.ofFn C) hij
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  refine ⟨hinj, ?_⟩
  refine Matrix.mulVec_injective_iff_isUnit.1 ?_
  intro v₁ v₂ hv
  have hv0 : (C.submatrix id pivIdx) *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  let v := v₁ - v₂
  let w : Fin d → F := fun c ↦
    if hc : ∃ i : Fin l, pivIdx i = c then v hc.choose else 0
  have hw_piv : ∀ i : Fin l, w (pivIdx i) = v i := fun i ↦ by
    change (if hc : ∃ j : Fin l, pivIdx j = pivIdx i then v hc.choose else 0) = v i
    split_ifs with hc
    · exact congrArg v (hinj hc.choose_spec)
    · exact absurd ⟨i, rfl⟩ hc
  have hw_free : ∀ c : Fin d, TauCeti.IsFreeColumn (List.ofFn C) c → w c = 0 := fun c hc ↦ by
    change (if h : ∃ i : Fin l, pivIdx i = c then v h.choose else 0) = 0
    split_ifs with h
    · exfalso
      obtain ⟨i, rfl⟩ := h
      exact TauCeti.not_isFreeColumn_pivotColumn (List.ofFn C) (i.cast hlen.symm) hc
    · rfl
  have himg : Finset.univ.filter (fun c : Fin d ↦ ¬ TauCeti.IsFreeColumn (List.ofFn C) c) =
      Finset.image pivIdx Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      TauCeti.not_isFreeColumn_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.cast hlen, ?_⟩
      simp [pivIdx]
    · rintro ⟨i, rfl⟩
      exact ⟨i.cast hlen.symm, rfl⟩
  have hCw : C *ᵥ w = 0 := by
    ext r
    change ∑ c : Fin d, C r c * w c = 0
    rw [← Finset.sum_filter_add_sum_filter_not (p := fun c ↦ TauCeti.IsFreeColumn (List.ofFn C) c)]
    have hs1 : ∑ c ∈ Finset.univ.filter (TauCeti.IsFreeColumn (List.ofFn C)),
        C r c * w c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [hw_free c (Finset.mem_filter.1 hc).2, mul_zero]
    have hs2 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ TauCeti.IsFreeColumn (List.ofFn C) c),
        C r c * w c = ((C.submatrix id pivIdx) *ᵥ v) r := by
      rw [himg, Finset.sum_image fun x _ y _ h ↦ hinj h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw_piv i]
      rfl
    rw [hs1, zero_add, hs2]
    exact congrFun hv0 r
  have hw0 : w = 0 := by
    rw [TauCeti.eq_sum_smul_kernelVector_of_mulVec_eq_zero C hCw]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hw_free k.1 k.2, zero_smul]
  have hv_zero : v = 0 := by
    ext i
    have hi := congrFun hw0 (pivIdx i)
    rwa [hw_piv i] at hi
  exact sub_eq_zero.1 hv_zero

/-- Step 4 reduction applied to the real reduced constraint matrix `C = reducedConstraintMatrix J E`
without extra decidability parameters: there exist a reduced row-echelon matrix `R` of rank
`C.rank`, injective pivot and free column maps partitioning `Fin d` with `d_eff` free columns, and
an explicit elimination formula expressing every pivot coordinate in terms of free coordinates. -/
theorem exists_rowReduce_freeAndPivot_of_reducedConstraintMatrix {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    let C := reducedConstraintMatrix J E
    ∃ (r : ℕ) (R : Matrix (Fin r) (Fin d) ℝ)
      (pivIdx : Fin r → Fin d) (freeIdx : Fin (effectiveDimlessCount J E) → Fin d),
      r = C.rank ∧
      R.IsReducedRowEchelon ∧
      Function.Injective pivIdx ∧
      Function.Injective freeIdx ∧
      Disjoint (Set.range freeIdx) (Set.range pivIdx) ∧
      Set.range freeIdx ∪ Set.range pivIdx = Set.univ ∧
      (∀ v : Fin d → ℝ, C *ᵥ v = 0 ↔ ∀ i : Fin r, R i ⬝ᵥ v = 0) ∧
      (∀ v : Fin d → ℝ, C *ᵥ v = 0 → ∀ i : Fin r,
        v (pivIdx i) =
          - ∑ k : Fin (effectiveDimlessCount J E), R i (freeIdx k) * v (freeIdx k)) := by
  classical
  let C := reducedConstraintMatrix J E
  let L := List.ofFn C
  let r := (TauCeti.rowReduce L).length
  have hr : r = C.rank := TauCeti.length_rowReduce_ofFn C
  let R : Matrix (Fin r) (Fin d) ℝ := TauCeti.rowReduceMatrix L
  let pivIdx : Fin r → Fin d := fun i ↦ TauCeti.pivotColumn L i
  have hcard : Fintype.card {k : Fin d // TauCeti.IsFreeColumn L k} =
      effectiveDimlessCount J E := by
    rw [TauCeti.card_isFreeColumn C, effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix hE]
  let eFree : Fin (effectiveDimlessCount J E) ≃
      {k : Fin d // TauCeti.IsFreeColumn L k} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let freeIdx : Fin (effectiveDimlessCount J E) → Fin d := fun k ↦ (eFree k).1
  have hpiv_inj : Function.Injective pivIdx := TauCeti.pivotColumn_injective L
  have hfree_inj : Function.Injective freeIdx :=
    Subtype.val_injective.comp eFree.injective
  have hdisj : Disjoint (Set.range freeIdx) (Set.range pivIdx) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨i, hi⟩
    have hfree : TauCeti.IsFreeColumn L (freeIdx k) := (eFree k).2
    change TauCeti.pivotColumn L i = freeIdx k at hi
    rw [← hi] at hfree
    exact TauCeti.not_isFreeColumn_pivotColumn L i hfree
  have hunion : Set.range freeIdx ∪ Set.range pivIdx = Set.univ := by
    ext c
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hc : TauCeti.IsFreeColumn L c
    · left
      exact ⟨eFree.symm ⟨c, hc⟩, by simp [freeIdx]⟩
    · right
      obtain ⟨i, hi⟩ := (TauCeti.not_isFreeColumn_iff L).1 hc
      exact ⟨i, hi⟩
  refine ⟨r, R, pivIdx, freeIdx, hr, TauCeti.isReducedRowEchelon_rowReduceMatrix L,
    hpiv_inj, hfree_inj, hdisj, hunion, TauCeti.mulVec_eq_zero_iff_rowReduceMatrix C, ?_⟩
  intro v hv i
  have hpiv := pivotCoord_eq_neg_sum_freeCoords_of_mulVec_eq_zero hv i
  rw [hpiv]
  congr 1
  exact (Fintype.sum_equiv eFree _ _ fun _ ↦ rfl).symm

end RowEchelonReduction

end Papers.arxiv_2603_21527
