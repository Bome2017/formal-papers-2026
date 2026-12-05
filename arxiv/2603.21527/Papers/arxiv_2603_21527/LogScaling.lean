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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2603_21527.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear-Algebraic Formulation of Dimensional Analysis in Logarithmic Coordinates

Formalization of Sections 2.1, 2.2, and 2.4 of Umpei Miyamoto, *A linear-algebraic formulation of
dimensional analysis with constraints* (`arXiv:2603.21527v2`), building on
`Papers.arxiv_2603_21527.Defs`. See `PendulumAndFallingMotion` for Sections 1 and 2.3.

## Main declarations

- `isOpen_isPosVec`, `log_monomial_eq_inner`, `log_monomial_expVec_add_sub`,
  `hasFDerivAt_log_monomial_expVec`: logarithmic coordinate isomorphism `y = ln x` (Eqs. 2–5).
- `inner_toEuclideanLin_transpose_eq`, `forall_inner_toEuclideanLin_transpose_eq_zero_iff`,
  `monomial_scale_invariant_iff`, `finrank_ker_toEuclideanLin`: unit rescalings, infinitesimal
  scaling adjoint, and `dim ker A = n - rank A` (Eqs. 6–9).
- `toEuclideanLin_transpose_eq_adjoint`, `orthogonal_range_transpose_eq_ker`,
  `orthogonal_ker_eq_range_transpose`, `isCompl_range_transpose_ker`: orthogonal decomposition
  `ℝ^n = im Aᵀ ⊕ ker A` (Eq. 21).
- `exists_isKernelBasisMatrix`, `IsKernelBasisMatrix.basis`,
  `IsKernelBasisMatrix.coe_basis_apply`, `isKernelBasisMatrix_of_basis`,
  `IsKernelBasisMatrix.existsUnique_decomp`, `buckingham_pi_theorem`, `buckingham_pi_relation`,
  `buckingham_pi_theorem_contDiffOn`, `buckingham_pi_relation_contDiffOn`,
  `logScaling_nondegenerate_witness`: `Module.Basis` bridge for `E`, decomposition
  `δy = Aᵀ λ + E η`, algebraic and `C^r` Buckingham `π`-theorems (Eqs. 10, 22–23), and witness.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Module Matrix Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Positive quantities, monomials, and logarithmic coordinates -/

section LogCoordinates

/-- The open orthant `{x : Fin n → ℝ | ∀ j, 0 < x j}` is open in `Fin n → ℝ`. -/
theorem isOpen_isPosVec (n : ℕ) : IsOpen {x : Fin n → ℝ | IsPosVec x} := by
  have heq : {x : Fin n → ℝ | IsPosVec x} =
      ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext x; simp [isPosVec_apply]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)

theorem isPosVec_expVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : IsPosVec (expVec y) :=
  isPosVec_apply.2 fun j ↦ Real.exp_pos (y j)

@[simp]
theorem logVec_expVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : logVec (expVec y) = y := by
  ext j; simp

theorem expVec_logVec {n : ℕ} {x : Fin n → ℝ} (hx : IsPosVec x) :
    expVec (logVec x) = x := by
  ext j; simp [Real.exp_log (hx j)]

theorem injOn_logVec (n : ℕ) : Set.InjOn (logVec (n := n)) {x | IsPosVec x} := by
  intro x₁ hx₁ x₂ hx₂ h
  rw [← expVec_logVec hx₁, ← expVec_logVec hx₂, h]

/-- Smoothness of `expVec : EuclideanSpace ℝ (Fin n) → Fin n → ℝ`. -/
theorem contDiff_expVec {n : ℕ} {r : ℕ∞ω} :
    ContDiff ℝ r (expVec (n := n)) := by
  refine contDiff_pi.2 fun j ↦ ?_
  let coord : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  exact Real.contDiff_exp.comp coord.contDiff

/-- Smoothness of `logVec` on the positive orthant `{x : Fin n → ℝ | IsPosVec x}`. -/
theorem contDiffOn_logVec {n : ℕ} {r : ℕ∞ω} :
    ContDiffOn ℝ r (logVec (n := n)) {x | IsPosVec x} := by
  have hpi : ContDiffOn ℝ r (fun x : Fin n → ℝ ↦ fun j ↦ Real.log (x j)) {x | IsPosVec x} :=
    contDiffOn_pi.2 fun j x hx ↦ (ContDiffAt.log
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt
      (hx j).ne').contDiffWithinAt
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi

/-- A power-product monomial evaluated at positive quantities is strictly positive. -/
theorem monomial_pos {n : ℕ} {x : Fin n → ℝ} (hx : IsPosVec x) (v : Fin n → ℝ) :
    0 < monomial x v := by
  rw [monomial_def]
  exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx j) (v j)

/-- Log-monomial identity `ln(x^v) = ⟪v, ln x⟫`. -/
theorem log_monomial_eq_inner {n : ℕ} {x : Fin n → ℝ} (hx : IsPosVec x) (v : Fin n → ℝ) :
    Real.log (monomial x v) = ⟪WithLp.toLp 2 v, logVec x⟫ := by
  rw [monomial_def, Real.log_prod fun j _ ↦ (Real.rpow_pos_of_pos (hx j) (v j)).ne',
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_rpow (hx j), real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

/-- Monomial evaluated in logarithmic coordinates: `(exp y)^v = exp ⟪v, y⟫`. -/
theorem monomial_expVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    monomial (expVec y) v = Real.exp ⟪WithLp.toLp 2 v, y⟫ := by
  apply Real.log_injOn_pos (monomial_pos (isPosVec_expVec y) v) (Real.exp_pos _)
  rw [log_monomial_eq_inner (isPosVec_expVec y) v, logVec_expVec, Real.log_exp]

/-- Logarithmic differential of a monomial: `D_y (ln ((exp y)^v)) = ⟪v, ·⟫`. -/
theorem hasFDerivAt_log_monomial_expVec {n : ℕ} (v : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.log (monomial (expVec z) v))
      (innerSL ℝ (WithLp.toLp 2 v)) y := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.log (monomial (expVec z) v)) =
      ⇑(innerSL ℝ (WithLp.toLp 2 v)) := by
    ext z
    exact (log_monomial_eq_inner (isPosVec_expVec z) v).trans (by rw [logVec_expVec]; rfl)
  rw [hfun]
  exact (innerSL ℝ (WithLp.toLp 2 v)).hasFDerivAt

/-- Change in `ln (x^v)` under a logarithmic shift `y ↦ y + δy` (Eq. 5). -/
theorem log_monomial_expVec_add_sub {n : ℕ} (y dy : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    Real.log (monomial (expVec (y + dy)) v) - Real.log (monomial (expVec y) v) =
      ⟪WithLp.toLp 2 v, dy⟫ := by
  rw [monomial_expVec, monomial_expVec, Real.log_exp, Real.log_exp, inner_add_right,
    add_sub_cancel_left]

end LogCoordinates

/-! ### Scaling action, kernel of the dimension matrix, and orthogonal decomposition -/

section ScalingAndDecomposition

theorem scaleFactors_eq_exp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    scaleFactors A lam j = Real.exp ((Matrix.toEuclideanLin Aᵀ lam) j) := by
  rw [scaleFactors_apply]
  have hprod : ∏ i : Fin m, Real.exp (lam i) ^ A i j =
      ∏ i : Fin m, Real.exp (lam i * A i j) :=
    Finset.prod_congr rfl fun i _ ↦ (Real.exp_mul (lam i) (A i j)).symm
  rw [hprod, ← Real.exp_sum]
  congr 1
  change ∑ i : Fin m, lam i * A i j = (Aᵀ *ᵥ WithLp.ofLp lam) j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (lam i) (A i j)

theorem isPosVec_scaleQuantities {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) {x : Fin n → ℝ} (hx : IsPosVec x) :
    IsPosVec (scaleQuantities A lam x) := isPosVec_apply.2 fun j ↦ by
  rw [scaleQuantities_apply, scaleFactors_eq_exp]
  exact mul_pos (Real.exp_pos _) (hx j)

/-- Log-coordinate translation law: `ln(scaleQuantities A λ x) = ln x + Aᵀ λ` (Eq. 7). -/
theorem logVec_scaleQuantities {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) {x : Fin n → ℝ} (hx : IsPosVec x) :
    logVec (scaleQuantities A lam x) = logVec x + Matrix.toEuclideanLin Aᵀ lam := by
  ext j
  simp only [PiLp.add_apply, logVec_apply, scaleQuantities_apply, scaleFactors_eq_exp,
    Real.log_mul (Real.exp_pos _).ne' (hx j).ne', Real.log_exp, add_comm]

/-- Over `ℝ`, the adjoint of `Matrix.toEuclideanLin A` is `Matrix.toEuclideanLin Aᵀ`. -/
theorem toEuclideanLin_transpose_eq_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.toEuclideanLin Aᵀ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      LinearMap.adjoint (Matrix.toEuclideanLin A) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) A)

/-- Infinitesimal scaling adjoint identity `⟪v, Aᵀ λ⟫ = ⟪A v, λ⟫` (Eq. 8). -/
theorem inner_toEuclideanLin_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    ⟪v, Matrix.toEuclideanLin Aᵀ lam⟫ = ⟪Matrix.toEuclideanLin A v, lam⟫ := by
  rw [toEuclideanLin_transpose_eq_adjoint A, LinearMap.adjoint_inner_right]

/-- Infinitesimal scale invariance `⟪v, Aᵀ λ⟫ = 0` for all `λ` iff `v ∈ ker A` (Eq. 8). -/
theorem forall_inner_toEuclideanLin_transpose_eq_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ lam : EuclideanSpace ℝ (Fin m), ⟪v, Matrix.toEuclideanLin Aᵀ lam⟫ = 0) ↔
      v ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
  simp_rw [inner_toEuclideanLin_transpose_eq]
  constructor
  · intro h
    rw [LinearMap.mem_ker]
    have h0 := h (Matrix.toEuclideanLin A v)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  · intro hv lam
    rw [LinearMap.mem_ker.1 hv, inner_zero_left]

/-- Exponential scaling of a general monomial: `(scaleQuantities A λ x)^v = exp ⟪A v, λ⟫ * x^v`. -/
theorem monomial_scaleQuantities {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) {x : Fin n → ℝ} (hx : IsPosVec x) (v : Fin n → ℝ) :
    monomial (scaleQuantities A lam x) v =
      Real.exp ⟪Matrix.toEuclideanLin A (WithLp.toLp 2 v), lam⟫ * monomial x v := by
  have hpos1 := monomial_pos (isPosVec_scaleQuantities A lam hx) v
  have hpos2 : 0 < Real.exp ⟪Matrix.toEuclideanLin A (WithLp.toLp 2 v), lam⟫ *
      monomial x v := mul_pos (Real.exp_pos _) (monomial_pos hx v)
  apply Real.log_injOn_pos hpos1 hpos2
  rw [log_monomial_eq_inner (isPosVec_scaleQuantities A lam hx),
    logVec_scaleQuantities A lam hx, inner_add_right,
    Real.log_mul (Real.exp_pos _).ne' (monomial_pos hx v).ne', Real.log_exp,
    log_monomial_eq_inner hx v, add_comm]
  congr 1
  exact inner_toEuclideanLin_transpose_eq A (WithLp.toLp 2 v) lam

/-- A monomial `x^v` is invariant under all fundamental unit rescalings if and only if
`v ∈ ker A` (Eq. 8). -/
theorem monomial_scale_invariant_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      monomial (scaleQuantities A lam x) v = monomial x v) ↔
      WithLp.toLp 2 v ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
  constructor
  · intro hinv
    rw [LinearMap.mem_ker]
    have hspec := hinv (Matrix.toEuclideanLin A (WithLp.toLp 2 v)) (fun _ ↦ 1) (fun _ ↦ one_pos)
    rw [monomial_scaleQuantities A _ (fun _ ↦ one_pos) v] at hspec
    have hmon1 : monomial (fun _ : Fin n ↦ (1 : ℝ)) v = 1 := by simp [monomial_def]
    rw [hmon1, mul_one, Real.exp_eq_one_iff, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at hspec
    exact hspec
  · intro hv lam x hx
    rw [LinearMap.mem_ker] at hv
    rw [monomial_scaleQuantities A lam hx v, hv, inner_zero_left, Real.exp_zero, one_mul]

/-- Equivalence between `ker (toEuclideanLin A)` and `ker A.mulVecLin`. -/
noncomputable def kerToEuclideanLinEquivMulVecLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.ker (Matrix.toEuclideanLin A) ≃ₗ[ℝ] LinearMap.ker A.mulVecLin where
  toFun v := ⟨WithLp.ofLp v.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact congrArg WithLp.ofLp (LinearMap.mem_ker.1 v.2)⟩
  invFun v := ⟨WithLp.toLp 2 v.1, by
    rw [LinearMap.mem_ker]
    exact (WithLp.equiv 2 (Fin m → ℝ)).injective (LinearMap.mem_ker.1 v.2)⟩
  left_inv v := by ext; rfl
  right_inv v := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension formula `dim (ker A) = n - rank A` (Buckingham π-theorem count, Eq. 9). -/
theorem finrank_ker_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin A)) = dimlessCount A := by
  rw [(kerToEuclideanLinEquivMulVecLin A).finrank_eq, TauCeti.finrank_ker_mulVecLin,
    dimlessCount_eq]

/-- Orthogonal complement of `im Aᵀ` is `ker A` (Eq. 21). -/
theorem orthogonal_range_transpose_eq_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (LinearMap.range (Matrix.toEuclideanLin Aᵀ))ᗮ = LinearMap.ker (Matrix.toEuclideanLin A) := by
  rw [toEuclideanLin_transpose_eq_adjoint A, ← LinearMap.orthogonal_ker,
    Submodule.orthogonal_orthogonal]

/-- Orthogonal complement of `ker A` is `im Aᵀ` (Eq. 21). -/
theorem orthogonal_ker_eq_range_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ = LinearMap.range (Matrix.toEuclideanLin Aᵀ) := by
  rw [toEuclideanLin_transpose_eq_adjoint A, LinearMap.orthogonal_ker]

/-- Orthogonal direct-sum decomposition `ℝ^n = im Aᵀ ⊕ ker A` (Eq. 21). -/
theorem isCompl_range_transpose_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompl (LinearMap.range (Matrix.toEuclideanLin Aᵀ))
      (LinearMap.ker (Matrix.toEuclideanLin A)) := by
  rw [← orthogonal_range_transpose_eq_ker A]
  exact (LinearMap.range (Matrix.toEuclideanLin Aᵀ)).isCompl_orthogonal

end ScalingAndDecomposition

/-! ### Kernel basis matrix `E`, variation decomposition, and the Buckingham π-theorem -/

section BuckinghamPi

/-- Explicit existence of a kernel basis matrix via computable Gauss-Jordan elimination. -/
theorem exists_isKernelBasisMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ E : Matrix (Fin n) (Fin (dimlessCount A)) ℝ, IsKernelBasisMatrix A E := by
  classical
  let d : ℕ := dimlessCount A
  have hcard : Fintype.card {j : Fin n // TauCeti.IsFreeColumn (List.ofFn A) j} = d :=
    TauCeti.card_isFreeColumn A
  let idx : Fin d ≃ {j : Fin n // TauCeti.IsFreeColumn (List.ofFn A) j} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let E : Matrix (Fin n) (Fin d) ℝ :=
    Matrix.of fun r k ↦ TauCeti.kernelVector (List.ofFn A) (idx k).1 r
  refine ⟨E, rfl, ?_, ?_⟩
  · ext i k
    have hmul := TauCeti.mulVec_kernelVector A (idx k).1
    simpa [E, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hmul i
  · rw [← Matrix.rank_transpose]
    have hli : LinearIndependent ℝ Eᵀ.row := by
      have hli0 := (TauCeti.linearIndependent_kernelVector A).comp idx idx.injective
      convert hli0 using 1
      ext k r
      simp [E]
    exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin d)

namespace IsKernelBasisMatrix

variable {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}

/-- The Gram matrix `Eᵀ * E` of a kernel basis matrix is invertible. -/
theorem isUnit_transpose_mul_self (hE : IsKernelBasisMatrix A E) : IsUnit (Eᵀ * E) := by
  classical
  have hrank : (Eᵀ * E).rank = Fintype.card (Fin d) := by
    rw [Matrix.rank_transpose_mul_self, hE.rank_eq, Fintype.card_fin]
  have hmul : Function.Injective (Eᵀ * E).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (Eᵀ * E)).1 hrank
  exact Matrix.mulVec_injective_iff_isUnit.1 hmul

private theorem injective_toEuclideanLin (hE : IsKernelBasisMatrix A E) :
    Function.Injective (Matrix.toEuclideanLin E) := by
  have hmul : Function.Injective E.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective E).1 (hE.rank_eq.trans (Fintype.card_fin d).symm)
  intro u v huv
  exact (WithLp.equiv 2 (Fin d → ℝ)).injective (hmul (congrArg WithLp.ofLp huv))

/-- The columns of a kernel basis matrix `E` span `ker A` inside `EuclideanSpace ℝ (Fin n)`. -/
theorem range_toEuclideanLin_eq_ker (hE : IsKernelBasisMatrix A E) :
    LinearMap.range (Matrix.toEuclideanLin E) = LinearMap.ker (Matrix.toEuclideanLin A) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨eta, rfl⟩
    rw [LinearMap.mem_ker]
    exact (WithLp.equiv 2 (Fin m → ℝ)).injective <| by
      change A *ᵥ (E *ᵥ WithLp.ofLp eta) = 0
      rw [Matrix.mulVec_mulVec, hE.mul_eq_zero, Matrix.zero_mulVec]
  · rw [LinearMap.finrank_range_of_inj hE.injective_toEuclideanLin, finrank_euclideanSpace_fin,
      finrank_ker_toEuclideanLin A, hE.dim_eq]

/-- Orthogonality of `im Aᵀ` and `im E = ker A`: `Eᵀ * Aᵀ = 0`. -/
theorem transpose_mul_transpose_eq_zero (hE : IsKernelBasisMatrix A E) : Eᵀ * Aᵀ = 0 := by
  rw [← Matrix.transpose_mul, hE.mul_eq_zero, Matrix.transpose_zero]

/-- Explicit coordinate decomposition `y = Aᵀ λ + E η` with unique `η = (Eᵀ E)⁻¹ Eᵀ y` and
unique `im Aᵀ` component `Aᵀ λ` (Eq. 23). -/
theorem existsUnique_decomp (hE : IsKernelBasisMatrix A E) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (eta : EuclideanSpace ℝ (Fin d)),
      y = Matrix.toEuclideanLin Aᵀ lam + Matrix.toEuclideanLin E eta ∧
      eta = Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) y ∧
      ∀ (lam' : EuclideanSpace ℝ (Fin m)) (eta' : EuclideanSpace ℝ (Fin d)),
        y = Matrix.toEuclideanLin Aᵀ lam' + Matrix.toEuclideanLin E eta' →
        eta' = eta ∧ Matrix.toEuclideanLin Aᵀ lam' = Matrix.toEuclideanLin Aᵀ lam := by
  have hcompl := isCompl_range_transpose_ker A
  rw [← hE.range_toEuclideanLin_eq_ker] at hcompl
  obtain ⟨⟨u, ⟨lam, hlam⟩⟩, ⟨v, ⟨eta, heta⟩⟩, huv⟩ :=
    Submodule.existsUnique_add_of_isCompl hcompl y
  have heta_formula : ∀ (lam' : EuclideanSpace ℝ (Fin m)) (eta' : EuclideanSpace ℝ (Fin d)),
      y = Matrix.toEuclideanLin Aᵀ lam' + Matrix.toEuclideanLin E eta' →
      eta' = Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) y := by
    intro lam' eta' hy'
    have happly : Matrix.toEuclideanLin Eᵀ y = Matrix.toEuclideanLin (Eᵀ * E) eta' := by
      have h0 : Eᵀ *ᵥ (Aᵀ *ᵥ WithLp.ofLp lam') = 0 := by
        rw [Matrix.mulVec_mulVec, hE.transpose_mul_transpose_eq_zero, Matrix.zero_mulVec]
      apply (WithLp.equiv 2 (Fin d → ℝ)).injective
      change Eᵀ *ᵥ WithLp.ofLp y = (Eᵀ * E) *ᵥ WithLp.ofLp eta'
      rw [hy', WithLp.ofLp_add, Matrix.mulVec_add]
      change Eᵀ *ᵥ (Aᵀ *ᵥ WithLp.ofLp lam') + Eᵀ *ᵥ (E *ᵥ WithLp.ofLp eta') = _
      rw [h0, zero_add, Matrix.mulVec_mulVec]
    have hinv : (Eᵀ * E)⁻¹ * (Eᵀ * E) = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hE.isUnit_transpose_mul_self)
    apply (WithLp.equiv 2 (Fin d → ℝ)).injective
    calc WithLp.ofLp eta' = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ WithLp.ofLp eta' :=
          (Matrix.one_mulVec _).symm
      _ = ((Eᵀ * E)⁻¹ * (Eᵀ * E)) *ᵥ WithLp.ofLp eta' := by rw [hinv]
      _ = (Eᵀ * E)⁻¹ *ᵥ (WithLp.ofLp (Matrix.toEuclideanLin (Eᵀ * E) eta')) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Eᵀ * E)⁻¹ *ᵥ (Eᵀ *ᵥ WithLp.ofLp y) := by rw [← happly]; rfl
      _ = ((Eᵀ * E)⁻¹ * Eᵀ) *ᵥ WithLp.ofLp y := Matrix.mulVec_mulVec _ _ _
  have heta_eq : eta = Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) y :=
    heta_formula lam eta (by rw [hlam, heta]; exact huv.1.symm)
  refine ⟨lam, eta, (by rw [hlam, heta]; exact huv.1.symm), heta_eq, fun lam' eta' hy' ↦ ?_⟩
  have heta'_eq : eta' = eta := (heta_formula lam' eta' hy').trans heta_eq.symm
  subst heta'_eq
  have h1 : Matrix.toEuclideanLin Aᵀ lam' = Matrix.toEuclideanLin Aᵀ lam := by
    have hsub : Matrix.toEuclideanLin Aᵀ lam' + Matrix.toEuclideanLin E eta' =
        Matrix.toEuclideanLin Aᵀ lam + Matrix.toEuclideanLin E eta' := by
      rw [← hy', hlam, heta]; exact huv.1.symm
    exact add_right_cancel hsub
  exact ⟨rfl, h1⟩

/-- Scaling directions `Aᵀ λ` and dimensionless variations `E η` are mutually orthogonal in
`EuclideanSpace ℝ (Fin n)`. -/
theorem inner_toEuclideanLin_transpose_kernelBasis_eq_zero (hE : IsKernelBasisMatrix A E)
    (lam : EuclideanSpace ℝ (Fin m)) (eta : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin Aᵀ lam, Matrix.toEuclideanLin E eta⟫ = 0 := by
  have hmem : Matrix.toEuclideanLin E eta ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
    rw [← hE.range_toEuclideanLin_eq_ker]
    exact ⟨eta, rfl⟩
  rw [← orthogonal_range_transpose_eq_ker A] at hmem
  exact hmem _ ⟨lam, rfl⟩

/-- Canonical `Module.Basis` of `ker (Matrix.toEuclideanLin A)` formed by the columns of `E`
(Eq. 10 & Eq. 22). -/
noncomputable def basis (hE : IsKernelBasisMatrix A E) :
    Module.Basis (Fin d) ℝ (LinearMap.ker (Matrix.toEuclideanLin A)) := by
  refine Module.Basis.mk
    (v := fun k : Fin d ↦ ⟨Matrix.toEuclideanLin E (WithLp.toLp 2 (Pi.single k 1)),
      hE.range_toEuclideanLin_eq_ker ▸ ⟨WithLp.toLp 2 (Pi.single k 1), rfl⟩⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : Matrix.toEuclideanLin E
        (∑ i : Fin d, c i • WithLp.toLp 2 (Pi.single i (1 : ℝ))) = 0 := by
      simpa [map_sum, map_smul] using congrArg Subtype.val hc
    have h1 := hE.injective_toEuclideanLin (h0.trans (map_zero _).symm)
    have hk : (∑ i : Fin d, c i • (WithLp.toLp 2 (Pi.single i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin d))) k = 0 := by
      rw [h1]
      rfl
    simpa [Pi.single_apply] using hk
  · rintro ⟨x, hx⟩ _
    obtain ⟨eta, rfl⟩ := hE.range_toEuclideanLin_eq_ker.symm ▸ hx
    have heta : eta = ∑ k : Fin d, eta k • WithLp.toLp 2 (Pi.single k (1 : ℝ)) := by
      ext k
      simp [Pi.single_apply]
    have hx_eq : (⟨Matrix.toEuclideanLin E eta, hx⟩ :
        LinearMap.ker (Matrix.toEuclideanLin A)) =
        ∑ k : Fin d, eta k • ⟨Matrix.toEuclideanLin E (WithLp.toLp 2 (Pi.single k 1)),
          hE.range_toEuclideanLin_eq_ker ▸ ⟨WithLp.toLp 2 (Pi.single k 1), rfl⟩⟩ := by
      ext j
      have h0 : Matrix.toEuclideanLin E eta =
          ∑ k : Fin d, eta k • Matrix.toEuclideanLin E (WithLp.toLp 2 (Pi.single k (1 : ℝ))) := by
        conv_lhs => rw [heta]
        simp only [map_sum, map_smul]
      simpa [map_sum, map_smul] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) h0
    rw [hx_eq]
    exact Submodule.sum_smul_mem _ _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩

@[simp]
theorem coe_basis_apply (hE : IsKernelBasisMatrix A E) (k : Fin d) (j : Fin n) :
    (hE.basis k : EuclideanSpace ℝ (Fin n)) j = E j k := by
  rw [basis, Module.Basis.coe_mk]
  change (E *ᵥ Pi.single k (1 : ℝ)) j = E j k
  simp [Matrix.mulVec_single]

end IsKernelBasisMatrix

/-- Any basis `b` of `ker (Matrix.toEuclideanLin A)` indexed by `Fin d` assembles columnwise into a
kernel basis matrix `E` (Eq. 10 & Eq. 22). -/
theorem isKernelBasisMatrix_of_basis {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Module.Basis (Fin d) ℝ (LinearMap.ker (Matrix.toEuclideanLin A))) :
    IsKernelBasisMatrix A (Matrix.of fun j k ↦ (b k : EuclideanSpace ℝ (Fin n)) j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← finrank_ker_toEuclideanLin A, Module.finrank_eq_card_basis b, Fintype.card_fin]
  · ext i k
    have hk := LinearMap.mem_ker.1 (b k).2
    have hki : (A *ᵥ WithLp.ofLp (b k : EuclideanSpace ℝ (Fin n))) i = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hk
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hki
  · rw [← Matrix.rank_transpose]
    have hli : LinearIndependent ℝ
        (Matrix.of fun j k ↦ (b k : EuclideanSpace ℝ (Fin n)) j)ᵀ.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hc' : ∑ i : Fin d, c i • (b i : LinearMap.ker (Matrix.toEuclideanLin A)) = 0 := by
        ext j
        simpa using congrFun hc j
      exact Fintype.linearIndependent_iff.1 b.linearIndependent c hc' k
    exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin d)

theorem isPosVec_piVec {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) {x : Fin n → ℝ}
    (hx : IsPosVec x) : IsPosVec (piVec E x) :=
  isPosVec_apply.2 fun k ↦ by rw [piVec_apply]; exact monomial_pos hx (Eᵀ k)

/-- Logarithmic relation `ln π = Eᵀ y` (Eq. 42). -/
theorem logVec_piVec {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) {x : Fin n → ℝ}
    (hx : IsPosVec x) :
    logVec (piVec E x) = Matrix.toEuclideanLin Eᵀ (logVec x) := by
  ext k
  rw [logVec_apply, piVec_apply, log_monomial_eq_inner hx (Eᵀ k), PiLp.inner_apply]
  change ∑ j : Fin n, (logVec x j) * (Eᵀ k j) = (Eᵀ *ᵥ WithLp.ofLp (logVec x)) k
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Dimensionless combinations `π(x)` are invariant under fundamental unit rescalings whenever
`A * E = 0`. -/
theorem piVec_scale_invariant {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {E : Matrix (Fin n) (Fin d) ℝ} (hAE : A * E = 0)
    (lam : EuclideanSpace ℝ (Fin m)) {x : Fin n → ℝ} (hx : IsPosVec x) :
    piVec E (scaleQuantities A lam x) = piVec E x := by
  ext k
  have hker : WithLp.toLp 2 (Eᵀ k) ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
    rw [LinearMap.mem_ker]
    exact (WithLp.equiv 2 (Fin m → ℝ)).injective <| by
      ext i
      change (A *ᵥ Eᵀ k) i = 0
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hAE i) k
  exact (monomial_scale_invariant_iff A (Eᵀ k)).2 hker lam x hx

theorem isPosVec_piLift {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) (p : Fin d → ℝ) :
    IsPosVec (piLift E p) := by
  rw [piLift_def]
  exact isPosVec_expVec _

theorem piVec_piLift_eq_self {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {E : Matrix (Fin n) (Fin d) ℝ} (hE : IsKernelBasisMatrix A E)
    {p : Fin d → ℝ} (hp : IsPosVec p) :
    piVec E (piLift E p) = p := by
  apply injOn_logVec d (isPosVec_piVec E (isPosVec_piLift E p)) hp
  rw [logVec_piVec E (isPosVec_piLift E p), piLift_def, logVec_expVec]
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  change Eᵀ *ᵥ ((E * (Eᵀ * E)⁻¹) *ᵥ WithLp.ofLp (logVec p)) = WithLp.ofLp (logVec p)
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hE.isUnit_transpose_mul_self),
    Matrix.one_mulVec]

theorem piLift_piVec_eq_scaleQuantities {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {E : Matrix (Fin n) (Fin d) ℝ} (hE : IsKernelBasisMatrix A E)
    {x : Fin n → ℝ} (hx : IsPosVec x) :
    ∃ lam : EuclideanSpace ℝ (Fin m),
      piLift E (piVec E x) = scaleQuantities A lam x := by
  obtain ⟨lam, eta, hy, heta, _⟩ := hE.existsUnique_decomp (logVec x)
  refine ⟨-lam, ?_⟩
  apply injOn_logVec n (isPosVec_piLift E (piVec E x)) (isPosVec_scaleQuantities A (-lam) hx)
  rw [piLift_def, logVec_expVec, logVec_piVec E hx, logVec_scaleQuantities A (-lam) hx]
  have h1 : Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹) (Matrix.toEuclideanLin Eᵀ (logVec x)) =
      Matrix.toEuclideanLin E eta := by
    rw [heta]
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change (E * (Eᵀ * E)⁻¹) *ᵥ (Eᵀ *ᵥ WithLp.ofLp (logVec x)) =
      E *ᵥ (((Eᵀ * E)⁻¹ * Eᵀ) *ᵥ WithLp.ofLp (logVec x))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, hy, map_neg]
  abel

/-- **Buckingham `π`-theorem**: every scaling-invariant relation `G(x)` on positive physical
variables `x ∈ ℝ_{>0}^n` reduces via a kernel basis `E` of `ker A` to `G(x) = F(π(x))`, with
explicit reconstruction `F(π) = G(exp(E (Eᵀ E)⁻¹ ln π))`. -/
theorem buckingham_pi_theorem {m n d : ℕ} {β : Type*}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (G : (Fin n → ℝ) → β)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      G (scaleQuantities A lam x) = G x) :
    ∃ F : (Fin d → ℝ) → β,
      (∀ x : Fin n → ℝ, IsPosVec x → G x = F (piVec E x)) ∧
      (∀ p : Fin d → ℝ, IsPosVec p → F p = G (piLift E p)) := by
  refine ⟨fun p ↦ G (piLift E p), fun x hx ↦ ?_, fun _ _ ↦ rfl⟩
  obtain ⟨lam, hlam⟩ := piLift_piVec_eq_scaleQuantities hE hx
  dsimp only
  rw [hlam, hinv lam x hx]

/-- **Buckingham `π`-theorem for zero-set relations (Eq. 10)**: if a relation `G x = 0` on
`ℝ_{>0}^n` is invariant under unit rescalings, then `G x = 0 ↔ F (piVec E x) = 0` for
`F p := G (piLift E p)`. -/
theorem buckingham_pi_relation {m n d : ℕ} {β : Type*} [Zero β]
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (G : (Fin n → ℝ) → β)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      (G (scaleQuantities A lam x) = 0 ↔ G x = 0)) :
    ∃ F : (Fin d → ℝ) → β,
      (∀ x : Fin n → ℝ, IsPosVec x → (G x = 0 ↔ F (piVec E x) = 0)) ∧
      (∀ p : Fin d → ℝ, IsPosVec p → F p = G (piLift E p)) := by
  refine ⟨fun p ↦ G (piLift E p), fun x hx ↦ ?_, fun _ _ ↦ rfl⟩
  obtain ⟨lam, hlam⟩ := piLift_piVec_eq_scaleQuantities hE hx
  dsimp only
  rw [hlam, hinv lam x hx]

private theorem contDiffOn_piLift {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) {r : ℕ∞ω} :
    ContDiffOn ℝ r (piLift E) {p | IsPosVec p} := by
  have hpi : piLift E = fun p ↦ expVec (Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹) (logVec p)) :=
    funext (piLift_def E)
  have hlin : ContDiff ℝ r
      (Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹)).toContinuousLinearMap :=
    ContinuousLinearMap.contDiff _
  rw [hpi]
  exact contDiff_expVec.comp_contDiffOn (hlin.comp_contDiffOn contDiffOn_logVec)

/-- **Smooth Buckingham `π`-theorem**: if `G` is `C^r` on the positive orthant and scaling
invariant, then the reduced function `F(π) = G(exp(E (Eᵀ E)⁻¹ ln π))` is `C^r` on `ℝ_{>0}^d`. -/
theorem buckingham_pi_theorem_contDiffOn {m n d : ℕ} {E_cod : Type*}
    [NormedAddCommGroup E_cod] [NormedSpace ℝ E_cod]
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {r : ℕ∞ω} {G : (Fin n → ℝ) → E_cod}
    (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      G (scaleQuantities A lam x) = G x) :
    ContDiffOn ℝ r (fun p ↦ G (piLift E p)) {p | IsPosVec p} ∧
      ∀ x : Fin n → ℝ, IsPosVec x → G x = G (piLift E (piVec E x)) := by
  refine ⟨hG.comp (contDiffOn_piLift E) fun p _ ↦ isPosVec_piLift E p, fun x hx ↦ ?_⟩
  obtain ⟨lam, hlam⟩ := piLift_piVec_eq_scaleQuantities hE hx
  rw [hlam, hinv lam x hx]

/-- **Smooth zero-set Buckingham `π`-theorem (Eq. 10 in `C^r` regularity)**: if `G` is `C^r` on
`ℝ_{>0}^n` and its zero set is scaling invariant, then `F(π) = G(exp(E (Eᵀ E)⁻¹ ln π))` is `C^r`
on `ℝ_{>0}^d` and `G x = 0 ↔ F (piVec E x) = 0`. -/
theorem buckingham_pi_relation_contDiffOn {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {E : Matrix (Fin n) (Fin d) ℝ} (hE : IsKernelBasisMatrix A E) {r : ℕ∞ω}
    {G : (Fin n → ℝ) → ℝ} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      (G (scaleQuantities A lam x) = 0 ↔ G x = 0)) :
    ContDiffOn ℝ r (fun p ↦ G (piLift E p)) {p | IsPosVec p} ∧
      ∀ x : Fin n → ℝ, IsPosVec x → (G x = 0 ↔ G (piLift E (piVec E x)) = 0) := by
  refine ⟨hG.comp (contDiffOn_piLift E) fun p _ ↦ isPosVec_piLift E p, fun x hx ↦ ?_⟩
  obtain ⟨lam, hlam⟩ := piLift_piVec_eq_scaleQuantities hE hx
  rw [hlam, hinv lam x hx]

/-- Unconditional non-degenerate Section 2 witness with `m = 2`, `n = 4`, `d = 2`, non-orthonormal
kernel basis matrix `Eᵀ * E ≠ 1`, nontrivial dimension matrix `A`, positive `x`, and smooth
scale-invariant observable `G`. -/
theorem logScaling_nondegenerate_witness :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (E : Matrix (Fin 4) (Fin 2) ℝ)
      (x : Fin 4 → ℝ) (G : (Fin 4 → ℝ) → ℝ),
      A ≠ 0 ∧ A.rank = 2 ∧ IsKernelBasisMatrix A E ∧ Eᵀ * E ≠ 1 ∧
      IsPosVec x ∧ ContDiffOn ℝ ω G {z | IsPosVec z} ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 2)) (z : Fin 4 → ℝ), IsPosVec z →
        G (scaleQuantities A lam z) = G z) ∧
      G x = G (piLift E (piVec E x)) ∧
      ∃ z : Fin 4 → ℝ, IsPosVec z ∧ G z ≠ G x := by
  let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 1, 0, 1], ![0, 1, 1, 2]]
  let E : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, -2], ![1, 0], ![0, 1]]
  let x : Fin 4 → ℝ := ![2, 3, 5, 7]
  let G : (Fin 4 → ℝ) → ℝ := fun z ↦ z 0 * z 2 / z 1 + z 0 * z 3 / z 1 ^ 2
  have hAne : A ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hliA : LinearIndependent ℝ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [A] using congrFun hc 0
    · simpa [A] using congrFun hc 2
  have hArank : A.rank = 2 := (LinearIndependent.rank_matrix hliA).trans (Fintype.card_fin 2)
  have hE : IsKernelBasisMatrix A E := by
    refine ⟨by rw [dimlessCount_eq, hArank], ?_, ?_⟩
    · ext i k
      fin_cases i <;> fin_cases k
      · simp [A, E, Matrix.mul_apply, Fin.sum_univ_four]
      · simp [A, E, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
      · simp [A, E, Matrix.mul_apply, Fin.sum_univ_four]
      · simp [A, E, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [← Matrix.rank_transpose]
      have hliE : LinearIndependent ℝ Eᵀ.row := by
        rw [Fintype.linearIndependent_iff]
        intro c hc k
        fin_cases k
        · simpa [E] using congrFun hc 2
        · simpa [E] using congrFun hc 3
      exact (LinearIndependent.rank_matrix hliE).trans (Fintype.card_fin 2)
  have hnonorth : Eᵀ * E ≠ 1 := by
    intro h
    have h00 : (Eᵀ * E) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
    simp [E, Matrix.mul_apply, Fin.sum_univ_four] at h00
  have hx : IsPosVec x := fun j ↦ by fin_cases j <;> norm_num [x]
  have hG : ContDiffOn ℝ ω G {z | IsPosVec z} := by
    let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j
    refine ContDiffOn.add ?_ ?_
    · exact ((p 0).contDiff.contDiffOn.mul (p 2).contDiff.contDiffOn).div
        (p 1).contDiff.contDiffOn fun z hz ↦ (hz 1).ne'
    · exact ((p 0).contDiff.contDiffOn.mul (p 3).contDiff.contDiffOn).div
        ((p 1).contDiff.contDiffOn.pow 2) fun z hz ↦ (pow_pos (hz 1) 2).ne'
  have hG_eq : ∀ z : Fin 4 → ℝ, IsPosVec z → G z = piVec E z 0 + piVec E z 1 := by
    intro z hz
    have h0 : piVec E z 0 = z 0 * z 2 / z 1 := by
      rw [piVec_apply, monomial_def, Fin.prod_univ_four]
      have e0 : (Eᵀ 0) 0 = (1 : ℝ) := by simp [E]
      have e1 : (Eᵀ 0) 1 = (-1 : ℝ) := by simp [E]
      have e2 : (Eᵀ 0) 2 = (1 : ℝ) := by simp [E]
      have e3 : (Eᵀ 0) 3 = (0 : ℝ) := by simp [E]
      rw [e0, e1, e2, e3, Real.rpow_one, Real.rpow_neg (hz 1).le, Real.rpow_one,
        Real.rpow_one, Real.rpow_zero]
      ring
    have h1 : piVec E z 1 = z 0 * z 3 / z 1 ^ 2 := by
      rw [piVec_apply, monomial_def, Fin.prod_univ_four]
      have e0 : (Eᵀ 1) 0 = (1 : ℝ) := by simp [E]
      have e1 : (Eᵀ 1) 1 = (-2 : ℝ) := by simp [E]
      have e2 : (Eᵀ 1) 2 = (0 : ℝ) := by simp [E]
      have e3 : (Eᵀ 1) 3 = (1 : ℝ) := by simp [E]
      rw [e0, e1, e2, e3, Real.rpow_one,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hz 1).le,
        Real.rpow_natCast, Real.rpow_zero, Real.rpow_one]
      ring
    rw [h0, h1]
  have hinv : ∀ (lam : EuclideanSpace ℝ (Fin 2)) (z : Fin 4 → ℝ), IsPosVec z →
      G (scaleQuantities A lam z) = G z := by
    intro lam z hz
    rw [hG_eq _ (isPosVec_scaleQuantities A lam hz),
      piVec_scale_invariant hE.mul_eq_zero lam hz, ← hG_eq z hz]
  refine ⟨A, E, x, G, hAne, hArank, hE, hnonorth, hx, hG, hinv,
    (buckingham_pi_theorem_contDiffOn hE hG hinv).2 x hx,
    fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
  norm_num [G, x]

end BuckinghamPi

end Papers.arxiv_2603_21527
