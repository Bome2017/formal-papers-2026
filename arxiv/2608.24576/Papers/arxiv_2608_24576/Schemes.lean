module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie, "Efficient
   Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic
   simulations", arXiv:2608.24576 (v1), https://arxiv.org/abs/2608.24576v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import Papers.arxiv_2608_24576.Defs
public import Papers.arxiv_2608_24576.FiniteDifference
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.PosDef

/-!
# BDF3 Semi-Implicit Micromagnetic Schemes A and B

Formalizes the BDF3 temporal discretization, third-order extrapolation (`O(k^3)` accuracy),
pointwise sphere projection, block cross-product Laplacian operators, and Schemes A and B
linear systems from `arXiv:2608.24576v1`, under standard Lean axioms.

## Source correspondence
`BDF3_Scheme_DE_no_tilde_algebra.tex`:
- Section 2.2 (`\label{scheme-third-order}`, lines 336–385): `bdf3Combo`,
  `bdf3Combo_sub_eq_scaled_bdf3`, `bdf3_isConsistentOfOrder_three`, `extrapolate3`,
  `extrapolate3_sub_isBigO`, `projectUnit`, `schemeAMat`, `schemeAMat_block_apply`,
  `schemeAPrintedH`, `schemeAPrintedS`, `schemeAMat_eq_printedH_add_printedS`, `schemeARHS`,
  `schemeA_step_iff_mulVec_eq`, `schemeARHSRepaired`, `schemeARHS_repaired_eq_bdf3_llgExpanded`.
- Section 2.3 (`\label{proposed}`, lines 387–481): `crossProductMatrix_sq_eq`, `schemeBMat`,
  `schemeBMat_block_apply`, `schemeBPrintedH`, `schemeBPrintedH_block_apply`, `schemeBPrintedS`,
  `schemeBMat_eq_printedH_add_printedS`, `schemeBRHS`, `schemeB_step_iff_mulVec_eq`.
- Remark 2.1 (lines 487–493): `extrapolate3_unit_not_unit_example`,
  `remark_damping_inner_laplacian_ne_neg_gradSq`, `remark_schemeA_ne_schemeB`,
  `remark_schemeA_rhs_ne_schemeB_rhs`.

## Formalization notes
See `Papers/arxiv_2608_24576/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2608_24576/SchemeConvergence.lean` for HSS convergence, strict accretivity, and
counterexamples for source discrepancies:
- Sec. 2.2 (lines 343, 357 vs. `\label{eq-model}`): `schemeARHS` preserves the printed sign
  `+⟪mHat, fHat⟫` (with factor `k * α` on `fHat`), while `schemeARHSRepaired` uses `-⟪mHat, fHat⟫`
  matching `\label{eq-model}` (`schemeARHS_repaired_eq_bdf3_llgExpanded`).
- Sec. 2.2 (line 371) and Sec. 2.3 (line 464): printed text writes `A = H₁ + S₂` / `H₁` for
  `H₂`; the exact splittings are `schemeAMat_eq_printedH_add_printedS` and
  `schemeBMat_eq_printedH_add_printedS`.
- Sec. 2.3 (lines 442, 455, 468): the `(1, 2)` (printed `(2, 3)`) block entry is
  `mHat i 1 * mHat i 2` (`schemeBMat_block_apply`, `schemeBPrintedH_block_apply`).
- Remark 2.1 (lines 490–491): exact discrete comparisons are given in
  `remark_damping_inner_laplacian_ne_neg_gradSq`, `remark_schemeA_ne_schemeB`, and
  `remark_schemeA_rhs_ne_schemeB_rhs`.
-/

public section
open Filter Matrix
open scoped Asymptotics Topology

namespace Papers.arxiv_2608_24576

/-! ### BDF3 Stencil, Third-Order Extrapolation, and Pointwise Sphere Projection -/

section TimeDiscretization
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma norm_toLp_e0 : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have h : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))]

private lemma norm_toLp_e1 : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have h : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))]

/-- Unnormalized BDF3 time-difference stencil `(11/6) m̃ - 3 m₂ + (3/2) m₁ - (1/3) m₀`. -/
noncomputable def bdf3Combo (m₀ m₁ m₂ mTilde : E) : E :=
  (11 / 6 : ℝ) • mTilde - (3 : ℝ) • m₂ + (3 / 2 : ℝ) • m₁ - (1 / 3 : ℝ) • m₀
theorem bdf3Combo_def : bdf3Combo (E := E) = fun m₀ m₁ m₂ mTilde ↦
    (11 / 6 : ℝ) • mTilde - (3 : ℝ) • m₂ + (3 / 2 : ℝ) • m₁ - (1 / 3 : ℝ) • m₀ := by rfl
@[simp, grind =] theorem bdf3Combo_apply (m₀ m₁ m₂ mTilde : E) : bdf3Combo m₀ m₁ m₂ mTilde =
    (11 / 6 : ℝ) • mTilde - (3 : ℝ) • m₂ + (3 / 2 : ℝ) • m₁ - (1 / 3 : ℝ) • m₀ := by rfl

/-- Exact bridge from `bdf3Combo` to `LinearMultistep.bdf3.multistepDefect` scaled by `11 / 6`. -/
theorem bdf3Combo_sub_eq_scaled_bdf3 (y y' : ℝ → E) (t k : ℝ) :
    bdf3Combo (y t) (y (t + k)) (y (t + 2 * k)) (y (t + 3 * k)) - k • y' (t + 3 * k) =
      (11 / 6 : ℝ) • LinearMultistep.bdf3.multistepDefect y y' t k := by
  rw [bdf3Combo_apply, LinearMultistep.multistepDefect_apply, Fin.sum_univ_four,
    show LinearMultistep.bdf3.alpha 0 = -2 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 1 = 9 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 2 = -18 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 3 = 1 from rfl, show LinearMultistep.bdf3.beta 0 = 0 from rfl,
    show LinearMultistep.bdf3.beta 1 = 0 from rfl, show LinearMultistep.bdf3.beta 2 = 0 from rfl,
    show LinearMultistep.bdf3.beta 3 = 6 / 11 from rfl]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, one_mul, mul_zero, zero_smul,
    sub_zero, smul_add, smul_sub, smul_smul]; norm_num; module

/-- The canonical BDF3 linear multistep method has consistency order `3`. -/
theorem bdf3_isConsistentOfOrder_three : LinearMultistep.bdf3.IsConsistentOfOrder 3 :=
  LinearMultistep.isConsistentOfOrder_bdf3

/-- Third-order one-sided extrapolation `3 v₂ - 3 v₁ + v₀` from three uniform time levels. -/
noncomputable def extrapolate3 (v₀ v₁ v₂ : E) : E := (3 : ℝ) • v₂ - (3 : ℝ) • v₁ + v₀
theorem extrapolate3_def :
    extrapolate3 (E := E) = fun v₀ v₁ v₂ ↦ (3 : ℝ) • v₂ - (3 : ℝ) • v₁ + v₀ := by rfl
@[simp, grind =] theorem extrapolate3_apply (v₀ v₁ v₂ : E) :
    extrapolate3 v₀ v₁ v₂ = (3 : ℝ) • v₂ - (3 : ℝ) • v₁ + v₀ := by rfl

/-- `extrapolate3` reproduces every quadratic polynomial `t ↦ a t² + b t + c` exactly. -/
theorem extrapolate3_quadratic_exact (a b c t k : ℝ) :
    let P : ℝ → ℝ := fun s ↦ a * s ^ 2 + b * s + c
    extrapolate3 (P t) (P (t + k)) (P (t + 2 * k)) = P (t + 3 * k) := by
  dsimp only; rw [extrapolate3_apply]; simp only [smul_eq_mul]; ring

theorem extrapolate3_const (v : E) : extrapolate3 v v v = v := by rw [extrapolate3_apply]; module

/-- Third-order `O(k^3)` truncation accuracy of `extrapolate3` for `ContDiff ℝ 3` functions. -/
theorem extrapolate3_sub_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (t : ℝ) :
    (fun k : ℝ ↦ extrapolate3 (u t) (u (t + k)) (u (t + 2 * k)) - u (t + 3 * k)) =O[𝓝 0]
      (· ^ 3) := by
  let R : ℝ → ℝ := fun y ↦ u y - taylorWithinEval u 2 Set.univ t y
  have htay : R =O[𝓝 t] (fun y : ℝ ↦ (y - t) ^ 3) :=
    ((taylor_isLittleO_univ (x₀ := t) (n := 3) hu).isBigO.add
      ((Asymptotics.isBigO_refl (fun y : ℝ ↦ (y - t) ^ 3) (𝓝 t)).const_mul_left
        ((Nat.factorial 3 : ℝ)⁻¹ * iteratedDerivWithin 3 u Set.univ t))).congr_left
      fun y ↦ by dsimp only [R]; rw [taylorWithinEval_succ, smul_eq_mul]; ring
  have hR : ∀ m : ℝ, (fun k : ℝ ↦ R (t + m * k)) =O[𝓝 0] (· ^ 3) := fun m ↦ by
    have hten : Tendsto (fun k : ℝ ↦ t + m * k) (𝓝 0) (𝓝 t) := by
      simpa using ((continuous_id.const_mul m).const_add t).tendsto 0
    exact (htay.comp_tendsto hten).trans
      (((Asymptotics.isBigO_refl (· ^ 3) (𝓝 (0 : ℝ))).const_mul_left (m ^ 3)).congr_left
        fun k ↦ by dsimp; ring)
  refine ((((hR 2).const_mul_left 3).sub ((hR 1).const_mul_left 3)).add (hR 0) |>.sub
    (hR 3)).congr_left fun k ↦ ?_
  dsimp only [R]
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, one_mul, zero_mul, add_zero, add_sub_cancel_left, smul_eq_mul, extrapolate3_apply]
  ring

/-- Extrapolating three unit vectors via `extrapolate3` need not preserve unit Euclidean norm. -/
theorem extrapolate3_unit_not_unit_example :
    ∃ m₀ m₁ m₂ : EuclideanSpace ℝ (Fin 3),
      ‖m₀‖ = 1 ∧ ‖m₁‖ = 1 ∧ ‖m₂‖ = 1 ∧ ‖extrapolate3 m₀ m₁ m₂‖ ≠ 1 := by
  refine ⟨WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    norm_toLp_e0, norm_toLp_e0, norm_toLp_e1, fun h ↦ ?_⟩
  have hsq : ‖extrapolate3 (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0])‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [extrapolate3_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsq; norm_num at hsq

/-- Pointwise unit-sphere normalization `m̃_j / ‖m̃_j‖` on a spatial grid `J`. -/
noncomputable def projectUnit {J : Type*} (m : J → EuclideanSpace ℝ (Fin 3)) (j : J) :
    EuclideanSpace ℝ (Fin 3) := (‖m j‖)⁻¹ • m j
theorem projectUnit_def {J : Type*} (m : J → EuclideanSpace ℝ (Fin 3)) :
    projectUnit m = fun j ↦ (‖m j‖)⁻¹ • m j := by rfl
@[simp, grind =] theorem projectUnit_apply {J : Type*} (m : J → EuclideanSpace ℝ (Fin 3))
    (j : J) : projectUnit m j = (‖m j‖)⁻¹ • m j := by rfl
theorem norm_projectUnit_eq_one {J : Type*} {m : J → EuclideanSpace ℝ (Fin 3)} {j : J}
    (hm : m j ≠ 0) : ‖projectUnit m j‖ = 1 := by
  rw [projectUnit_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
end TimeDiscretization

/-! ### Block Grid Indexing and Cross-Product Matrix Operators -/

section BlockOperators
variable {J : Type*}

/-- Stack a grid-valued 3D vector field `J → EuclideanSpace ℝ (Fin 3)` into `Fin 3 × J → ℝ`. -/
def gridToBlock (m : J → EuclideanSpace ℝ (Fin 3)) : Fin 3 × J → ℝ := fun p ↦ m p.2 p.1
theorem gridToBlock_def : gridToBlock (J := J) = fun m p ↦ m p.2 p.1 := by rfl
@[simp, grind =] theorem gridToBlock_apply (m : J → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) (j : J) :
    gridToBlock m (a, j) = m j a := by rfl

/-- Unstack a block vector `Fin 3 × J → ℝ` back to a grid-valued 3D vector field. -/
def blockToGrid (x : Fin 3 × J → ℝ) : J → EuclideanSpace ℝ (Fin 3) :=
  fun j ↦ WithLp.toLp 2 fun a ↦ x (a, j)
theorem blockToGrid_def :
    blockToGrid (J := J) = fun x j ↦ WithLp.toLp 2 fun a ↦ x (a, j) := by rfl
@[simp, grind =] theorem blockToGrid_apply (x : Fin 3 × J → ℝ) (j : J) (a : Fin 3) :
    blockToGrid x j a = x (a, j) := by rfl
@[simp] theorem gridToBlock_blockToGrid (x : Fin 3 × J → ℝ) :
    gridToBlock (blockToGrid x) = x := by ext ⟨a, j⟩; rfl
@[simp] theorem blockToGrid_gridToBlock (m : J → EuclideanSpace ℝ (Fin 3)) :
    blockToGrid (gridToBlock m) = m := by ext j a; rfl

/-- Exact formula for `(TauCeti.crossProductMatrix ℝ v.ofLp)²`, whose `(1, 2)` and `(2, 1)` entries
both equal `v 1 * v 2`. -/
theorem crossProductMatrix_sq_eq (v : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.crossProductMatrix ℝ v.ofLp * TauCeti.crossProductMatrix ℝ v.ofLp =
      ![![-(v 1 ^ 2 + v 2 ^ 2), v 0 * v 1, v 0 * v 2],
        ![v 0 * v 1, -(v 0 ^ 2 + v 2 ^ 2), v 1 * v 2],
        ![v 0 * v 2, v 1 * v 2, -(v 0 ^ 2 + v 1 ^ 2)]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply] <;> ring

theorem crossProductMatrix_sq_mulVec (v : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ v.ofLp * TauCeti.crossProductMatrix ℝ v.ofLp) *ᵥ w =
      (vec3Cross v (vec3Cross v (WithLp.toLp 2 w))).ofLp := by
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, ofLp_vec3Cross, ofLp_vec3Cross]

theorem isSymm_crossProductMatrix_sq (v : EuclideanSpace ℝ (Fin 3)) :
    (TauCeti.crossProductMatrix ℝ v.ofLp * TauCeti.crossProductMatrix ℝ v.ofLp).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, neg_mul_neg]

theorem posSemidef_neg_crossProductMatrix_sq (v : EuclideanSpace ℝ (Fin 3)) :
    (-(TauCeti.crossProductMatrix ℝ v.ofLp * TauCeti.crossProductMatrix ℝ v.ofLp)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      (isSymm_crossProductMatrix_sq v).eq]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.vecMul_transpose, TauCeti.transpose_crossProductMatrix, Matrix.vecMul_neg,
      dotProduct_neg, neg_neg]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Block-diagonal discrete Laplacian `I₃ ⊗ Δ_h` on `Fin 3 × J`. -/
def blockLaplacian (Δh : Matrix J J ℝ) : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Δh p.2 q.2 else 0
theorem blockLaplacian_def (Δh : Matrix J J ℝ) :
    blockLaplacian Δh = Matrix.of fun p q ↦ if p.1 = q.1 then Δh p.2 q.2 else 0 := by rfl
@[simp, grind =] theorem blockLaplacian_apply (Δh : Matrix J J ℝ) (p q : Fin 3 × J) :
    blockLaplacian Δh p q = if p.1 = q.1 then Δh p.2 q.2 else 0 := by rfl

/-- Pointwise cross-product Laplacian block matrix `mHat × Δ_h` on `Fin 3 × J`. -/
def crossLaplacianMat (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
  Matrix.of fun p q ↦ TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp p.1 q.1 * Δh p.2 q.2
theorem crossLaplacianMat_def (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    crossLaplacianMat mHat Δh =
      Matrix.of fun p q ↦ TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp p.1 q.1 * Δh p.2 q.2 := by
  rfl
@[simp, grind =] theorem crossLaplacianMat_apply (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) (p q : Fin 3 × J) :
    crossLaplacianMat mHat Δh p q =
      TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp p.1 q.1 * Δh p.2 q.2 := by rfl

/-- Pointwise double-cross-product Laplacian block matrix `mHat × (mHat × Δ_h)` on `Fin 3 × J`. -/
def doubleCrossLaplacianMat (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
  Matrix.of fun p q ↦
    (TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp *
      TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp) p.1 q.1 * Δh p.2 q.2
theorem doubleCrossLaplacianMat_def (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    doubleCrossLaplacianMat mHat Δh = Matrix.of fun p q ↦
      (TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp *
        TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp) p.1 q.1 * Δh p.2 q.2 := by rfl
@[simp, grind =] theorem doubleCrossLaplacianMat_apply (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) (p q : Fin 3 × J) : doubleCrossLaplacianMat mHat Δh p q =
      (TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp *
        TauCeti.crossProductMatrix ℝ (mHat p.2).ofLp) p.1 q.1 * Δh p.2 q.2 := by rfl

theorem blockLaplacian_mulVec [Fintype J] (Δh : Matrix J J ℝ)
    (m : J → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) (j : J) :
    (blockLaplacian Δh *ᵥ gridToBlock m) (a, j) = (Δh *ᵥ fun i ↦ m i a) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockLaplacian_apply,
    gridToBlock_apply, ite_mul, zero_mul]; rw [Finset.sum_comm]; simp

theorem crossLaplacianMat_mulVec [Fintype J] (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) (m : J → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) (j : J) :
    (crossLaplacianMat mHat Δh *ᵥ gridToBlock m) (a, j) =
      vec3Cross (mHat j) (WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ m i b) j) a := by
  rw [ofLp_vec3Cross, ← congrFun (TauCeti.crossProductMatrix_mulVec (mHat j).ofLp
    (fun b ↦ (Δh *ᵥ fun i ↦ m i b) j)) a]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, crossLaplacianMat_apply,
    gridToBlock_apply, Finset.mul_sum, mul_assoc]

theorem doubleCrossLaplacianMat_mulVec [Fintype J] (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) (m : J → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) (j : J) :
    (doubleCrossLaplacianMat mHat Δh *ᵥ gridToBlock m) (a, j) =
      vec3Cross (mHat j) (vec3Cross (mHat j)
        (WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ m i b) j)) a := by
  rw [← congrFun (crossProductMatrix_sq_mulVec (mHat j) (fun b ↦ (Δh *ᵥ fun i ↦ m i b) j)) a]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, doubleCrossLaplacianMat_apply,
    gridToBlock_apply, Finset.mul_sum, mul_assoc]

theorem isSymm_blockLaplacian {Δh : Matrix J J ℝ} (hΔ : Δh.IsSymm) :
    (blockLaplacian Δh).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, blockLaplacian_apply, hΔ.apply p.2 q.2, eq_comm]

private lemma isSymm_of_neg_posSemidef {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    Δh.IsSymm := neg_injective <| by
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg] using hΔ.isHermitian.eq

theorem posSemidef_neg_blockLaplacian [Finite J] {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    (-blockLaplacian Δh).PosSemidef := by
  cases nonempty_fintype J
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      (isSymm_blockLaplacian (isSymm_of_neg_posSemidef hΔ)).eq]
  · have hsum : x ⬝ᵥ ((-blockLaplacian Δh) *ᵥ x) =
        ∑ a : Fin 3, (fun j ↦ x (a, j)) ⬝ᵥ ((-Δh) *ᵥ fun j ↦ x (a, j)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.neg_apply,
        blockLaplacian_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [star_trivial, hsum]
    exact Finset.sum_nonneg fun _ _ ↦ by simpa [star_trivial] using hΔ.dotProduct_mulVec_nonneg _

theorem transpose_crossLaplacianMat_const (v : EuclideanSpace ℝ (Fin 3))
    {Δh : Matrix J J ℝ} (hΔ : Δh.IsSymm) :
    (crossLaplacianMat (fun _ : J ↦ v) Δh)ᵀ = -crossLaplacianMat (fun _ : J ↦ v) Δh := by
  ext p q; simp only [Matrix.transpose_apply, Matrix.neg_apply, crossLaplacianMat_apply]
  have hsk := congrFun (congrFun (TauCeti.transpose_crossProductMatrix v.ofLp) p.1) q.1
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk; rw [hsk, hΔ.apply p.2 q.2, neg_mul]

theorem isSymm_doubleCrossLaplacianMat_const (v : EuclideanSpace ℝ (Fin 3))
    {Δh : Matrix J J ℝ} (hΔ : Δh.IsSymm) :
    (doubleCrossLaplacianMat (fun _ : J ↦ v) Δh).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, doubleCrossLaplacianMat_apply,
    (isSymm_crossProductMatrix_sq v).apply p.1 q.1, hΔ.apply p.2 q.2]

/-- For spatially constant `mHat = const v` and `(-Δh).PosSemidef`,
`doubleCrossLaplacianMat (const v) Δh` is positive semidefinite. -/
theorem posSemidef_doubleCrossLaplacianMat_const [Finite J] (v : EuclideanSpace ℝ (Fin 3))
    {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    (doubleCrossLaplacianMat (fun _ : J ↦ v) Δh).PosSemidef := by
  classical
  have := Fintype.ofFinite J
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_doubleCrossLaplacianMat_const v (isSymm_of_neg_posSemidef hΔ)).eq
  · set hH := hΔ.isHermitian; let U : Matrix J J ℝ := hH.eigenvectorUnitary
    set d : J → ℝ := hH.eigenvalues
    set C : Matrix (Fin 3) (Fin 3) ℝ :=
      -(TauCeti.crossProductMatrix ℝ v.ofLp * TauCeti.crossProductMatrix ℝ v.ofLp)
    have hnegΔ : ∀ i j : J, (-Δh) i j = ∑ r : J, d r * (U i r * U j r) := fun i j ↦ by
      have hs := congrFun (congrFun hH.spectral_theorem i) j
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] at hs
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Function.comp,
        RCLike.ofReal_real_eq_id, id_eq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hs
      rw [hs]; exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [U, d]; ring
    let y : J → Fin 3 → ℝ := fun r a ↦ ∑ i : J, U i r * x (a, i)
    have hquad : x ⬝ᵥ (doubleCrossLaplacianMat (fun _ : J ↦ v) Δh *ᵥ x) =
        ∑ r : J, d r * (y r ⬝ᵥ (C *ᵥ y r)) := by
      have hL : x ⬝ᵥ (doubleCrossLaplacianMat (fun _ : J ↦ v) Δh *ᵥ x) =
          ∑ r : J, ∑ p : Fin 3 × J, ∑ q : Fin 3 × J,
            x p * (d r * (C p.1 q.1 * (U p.2 r * U q.2 r)) * x q) := by
        rw [dotProduct, show ∑ p, x p * (doubleCrossLaplacianMat (fun _ : J ↦ v) Δh *ᵥ x) p =
            ∑ p, ∑ q, ∑ r, x p * (d r * (C p.1 q.1 * (U p.2 r * U q.2 r)) * x q) from
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [doubleCrossLaplacianMat_apply, show (TauCeti.crossProductMatrix ℝ v.ofLp *
                TauCeti.crossProductMatrix ℝ v.ofLp) p.1 q.1 * Δh p.2 q.2 =
              C p.1 q.1 * (-Δh) p.2 q.2 by simp [C], hnegΔ, Finset.mul_sum, Finset.sum_mul,
              Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring]
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      refine hL.trans (Finset.sum_congr rfl fun r _ ↦ ?_).symm
      rw [Fintype.sum_prod_type, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mulVec, dotProduct]; dsimp only [y]; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [star_trivial, hquad]
    refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (hΔ.eigenvalues_nonneg r) ?_
    simpa [star_trivial, C] using
      (posSemidef_neg_crossProductMatrix_sq v).dotProduct_mulVec_nonneg (y r)
end BlockOperators

/-! ### Scheme A and Scheme B Linear Systems and Comparison -/

section SchemesAB
variable {J : Type*}

/-- Scheme A coefficient matrix `A = (11 / 6) I + k ε (mHat × Δ_h) - k α ε Δ_h`. -/
noncomputable def schemeAMat [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
  (11 / 6 : ℝ) • 1 + (k * ε) • crossLaplacianMat mHat Δh - (k * α * ε) • blockLaplacian Δh
theorem schemeAMat_def [DecidableEq J] (k α ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) : schemeAMat k α ε mHat Δh = (11 / 6 : ℝ) • 1 +
      (k * ε) • crossLaplacianMat mHat Δh - (k * α * ε) • blockLaplacian Δh := by rfl
@[grind =] theorem schemeAMat_apply [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (p q : Fin 3 × J) :
    schemeAMat k α ε mHat Δh p q = (11 / 6 : ℝ) * (1 : Matrix (Fin 3 × J) (Fin 3 × J) ℝ) p q +
      (k * ε) * crossLaplacianMat mHat Δh p q - (k * α * ε) * blockLaplacian Δh p q := by
  simp [schemeAMat_def]

/-- Explicit `3 × 3` block-entry formula for `schemeAMat`. -/
theorem schemeAMat_block_apply [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (a b : Fin 3) (i j : J) :
    schemeAMat k α ε mHat Δh (a, i) (b, j) =
      ![![(if i = j then (11 / 6 : ℝ) else 0) - k * α * ε * Δh i j,
          -k * ε * mHat i 2 * Δh i j, k * ε * mHat i 1 * Δh i j],
        ![k * ε * mHat i 2 * Δh i j,
          (if i = j then (11 / 6 : ℝ) else 0) - k * α * ε * Δh i j,
          -k * ε * mHat i 0 * Δh i j],
        ![-k * ε * mHat i 1 * Δh i j, k * ε * mHat i 0 * Δh i j,
          (if i = j then (11 / 6 : ℝ) else 0) - k * α * ε * Δh i j]] a b := by
  simp only [schemeAMat_apply, crossLaplacianMat_apply, blockLaplacian_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  fin_cases a <;> fin_cases b <;> simp [TauCeti.crossProductMatrix_apply] <;> ring

/-- Block-diagonal part `H₁ = (11 / 6) I - k α ε Δ_h` of Scheme A. -/
noncomputable def schemeAPrintedH [DecidableEq J] (k α ε : ℝ) (Δh : Matrix J J ℝ) :
    Matrix (Fin 3 × J) (Fin 3 × J) ℝ := (11 / 6 : ℝ) • 1 - (k * α * ε) • blockLaplacian Δh
theorem schemeAPrintedH_def [DecidableEq J] (k α ε : ℝ) (Δh : Matrix J J ℝ) :
    schemeAPrintedH k α ε Δh = (11 / 6 : ℝ) • 1 - (k * α * ε) • blockLaplacian Δh := by rfl
@[grind =] theorem schemeAPrintedH_apply [DecidableEq J] (k α ε : ℝ)
    (Δh : Matrix J J ℝ) (p q : Fin 3 × J) : schemeAPrintedH k α ε Δh p q =
      (11 / 6 : ℝ) * (1 : Matrix (Fin 3 × J) (Fin 3 × J) ℝ) p q -
        (k * α * ε) * blockLaplacian Δh p q := by simp [schemeAPrintedH_def]

/-- Off-diagonal cross-product part `S₁ = k ε (mHat × Δ_h)` of Scheme A. -/
noncomputable def schemeAPrintedS (k ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) : Matrix (Fin 3 × J) (Fin 3 × J) ℝ := (k * ε) • crossLaplacianMat mHat Δh
theorem schemeAPrintedS_def (k ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    schemeAPrintedS k ε mHat Δh = (k * ε) • crossLaplacianMat mHat Δh := by rfl
@[grind =] theorem schemeAPrintedS_apply (k ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) (p q : Fin 3 × J) :
    schemeAPrintedS k ε mHat Δh p q = (k * ε) * crossLaplacianMat mHat Δh p q := by
  simp [schemeAPrintedS_def]

theorem schemeAMat_eq_printedH_add_printedS [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    schemeAMat k α ε mHat Δh = schemeAPrintedH k α ε Δh + schemeAPrintedS k ε mHat Δh := by
  rw [schemeAMat_def, schemeAPrintedH_def, schemeAPrintedS_def]; abel

/-- Scheme A right-hand side obtained by scaling the BDF3 step equation by `k`. -/
noncomputable def schemeARHS (k α ε : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3))
    (gradSqHat : J → ℝ) : Fin 3 × J → ℝ := gridToBlock fun j ↦
  let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
  (3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) +
    (k * α) • fHat j + (k * α * (ε * gradSqHat j + inner ℝ mHat (fHat j))) • mHat
theorem schemeARHS_def (k α ε : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3))
    (gradSqHat : J → ℝ) : schemeARHS k α ε m₀ m₁ m₂ fHat gradSqHat = gridToBlock fun j ↦
      let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      (3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) +
        (k * α) • fHat j + (k * α * (ε * gradSqHat j + inner ℝ mHat (fHat j))) • mHat := by rfl
@[grind =] theorem schemeARHS_apply (k α ε : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3))
    (gradSqHat : J → ℝ) (a : Fin 3) (j : J) :
    schemeARHS k α ε m₀ m₁ m₂ fHat gradSqHat (a, j) =
      let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      ((3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) +
        (k * α) • fHat j + (k * α * (ε * gradSqHat j + inner ℝ mHat (fHat j))) • mHat) a := by rfl

/-- Repaired Scheme A right-hand side with `-⟪mHat, fHat j⟫` matching `\label{eq-model}`. -/
noncomputable def schemeARHSRepaired (k α ε : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3))
    (gradSqHat : J → ℝ) : Fin 3 × J → ℝ := gridToBlock fun j ↦
  let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
  (3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) +
    (k * α) • fHat j + (k * α * (ε * gradSqHat j - inner ℝ mHat (fHat j))) • mHat
theorem schemeARHSRepaired_def (k α ε : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3))
    (gradSqHat : J → ℝ) : schemeARHSRepaired k α ε m₀ m₁ m₂ fHat gradSqHat = gridToBlock fun j ↦
      let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      (3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) +
        (k * α) • fHat j + (k * α * (ε * gradSqHat j - inner ℝ mHat (fHat j))) • mHat := by rfl
@[grind =] theorem schemeARHSRepaired_apply (k α ε : ℝ)
    (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3)) (gradSqHat : J → ℝ) (a : Fin 3) (j : J) :
    schemeARHSRepaired k α ε m₀ m₁ m₂ fHat gradSqHat (a, j) =
      let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      ((3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) +
        (k * α) • fHat j + (k * α * (ε * gradSqHat j - inner ℝ mHat (fHat j))) • mHat) a := by rfl

private lemma inv_mul_eq_iff_of_ne_zero {k a b : ℝ} (hk : k ≠ 0) : k⁻¹ * a = b ↔ a = k * b :=
  ⟨fun h ↦ by have h' := congrArg (k * ·) h; rwa [← mul_assoc, mul_inv_cancel₀ hk, one_mul] at h',
   fun h ↦ mul_left_cancel₀ hk (by rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul, h])⟩

/-- Equivalence between the BDF3 Scheme A discrete step and `schemeAMat *ᵥ gridToBlock mTilde =
schemeARHS` for `k ≠ 0`. -/
theorem schemeA_step_iff_mulVec_eq [Fintype J] [DecidableEq J] {k : ℝ} (hk : k ≠ 0) (α ε : ℝ)
    (Δh : Matrix J J ℝ) (m₀ m₁ m₂ mTilde fHat : J → EuclideanSpace ℝ (Fin 3))
    (gradSqHat : J → ℝ) :
    (∀ j : J, let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      let lapM : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j
      k⁻¹ • bdf3Combo (m₀ j) (m₁ j) (m₂ j) (mTilde j) =
        -vec3Cross mHat (ε • lapM + fHat j) + α • (ε • lapM + fHat j) +
          (α * (ε * gradSqHat j + inner ℝ mHat (fHat j))) • mHat) ↔
      schemeAMat k α ε (fun j ↦ extrapolate3 (m₀ j) (m₁ j) (m₂ j)) Δh *ᵥ gridToBlock mTilde =
        schemeARHS k α ε m₀ m₁ m₂ fHat gradSqHat := by
  have hrow (a : Fin 3) (j : J) :
      (schemeAMat k α ε (fun j ↦ extrapolate3 (m₀ j) (m₁ j) (m₂ j)) Δh *ᵥ
        gridToBlock mTilde) (a, j) = schemeARHS k α ε m₀ m₁ m₂ fHat gradSqHat (a, j) ↔
      (k⁻¹ • bdf3Combo (m₀ j) (m₁ j) (m₂ j) (mTilde j)) a =
        (-vec3Cross (extrapolate3 (m₀ j) (m₁ j) (m₂ j))
            (ε • (WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j) + fHat j) +
          α • (ε • (WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j) + fHat j) +
          (α * (ε * gradSqHat j + inner ℝ (extrapolate3 (m₀ j) (m₁ j) (m₂ j)) (fHat j))) •
            extrapolate3 (m₀ j) (m₁ j) (m₂ j)) a := by
    rw [schemeAMat_def, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, gridToBlock_apply, crossLaplacianMat_mulVec, blockLaplacian_mulVec,
      schemeARHS_apply, vec3Cross_add_right, vec3Cross_smul_right]
    simp only [bdf3Combo_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      smul_eq_mul]
    rw [inv_mul_eq_iff_of_ne_zero hk]; constructor <;> intro h <;> linarith
  exact ⟨fun hs ↦ funext fun ⟨a, j⟩ ↦ (hrow a j).mpr (congrFun (congrArg WithLp.ofLp (hs j)) a),
    fun hs j ↦ WithLp.ofLp_injective 2 (funext fun a ↦ (hrow a j).mp (congrFun hs (a, j)))⟩

/-- Equivalence between `schemeAMat *ᵥ gridToBlock mTilde = schemeARHSRepaired` and the discrete
BDF3 step for `llgExpandedVec` when `k ≠ 0`. -/
theorem schemeARHS_repaired_eq_bdf3_llgExpanded [Fintype J] [DecidableEq J] {k : ℝ} (hk : k ≠ 0)
    (α ε : ℝ) (Δh : Matrix J J ℝ) (m₀ m₁ m₂ mTilde fHat : J → EuclideanSpace ℝ (Fin 3))
    (gradSqHat : J → ℝ) :
    schemeAMat k α ε (fun j ↦ extrapolate3 (m₀ j) (m₁ j) (m₂ j)) Δh *ᵥ gridToBlock mTilde =
        schemeARHSRepaired k α ε m₀ m₁ m₂ fHat gradSqHat ↔
      ∀ j : J,
        let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
        let lapM : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j
        k⁻¹ • bdf3Combo (m₀ j) (m₁ j) (m₂ j) (mTilde j) =
          llgExpandedVec α ε (gradSqHat j) mHat lapM (fHat j) := by
  have hrow (a : Fin 3) (j : J) :
      (schemeAMat k α ε (fun j ↦ extrapolate3 (m₀ j) (m₁ j) (m₂ j)) Δh *ᵥ
        gridToBlock mTilde) (a, j) = schemeARHSRepaired k α ε m₀ m₁ m₂ fHat gradSqHat (a, j) ↔
      (k⁻¹ • bdf3Combo (m₀ j) (m₁ j) (m₂ j) (mTilde j)) a =
        (llgExpandedVec α ε (gradSqHat j) (extrapolate3 (m₀ j) (m₁ j) (m₂ j))
          (WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j) (fHat j)) a := by
    rw [schemeAMat_def, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, gridToBlock_apply, crossLaplacianMat_mulVec, blockLaplacian_mulVec,
      schemeARHSRepaired_apply, llgExpandedVec_apply, vec3Cross_add_right, vec3Cross_smul_right]
    simp only [bdf3Combo_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    rw [inv_mul_eq_iff_of_ne_zero hk]; constructor <;> intro h <;> linarith
  exact ⟨fun hs j ↦ WithLp.ofLp_injective 2 (funext fun a ↦ (hrow a j).mp (congrFun hs (a, j))),
    fun hs ↦ funext fun ⟨a, j⟩ ↦ (hrow a j).mpr (congrFun (congrArg WithLp.ofLp (hs j)) a)⟩

/-- Scheme B coefficient matrix
`B = (11 / 6) I + k ε (mHat × Δ_h) + k α ε (mHat × (mHat × Δ_h))`. -/
noncomputable def schemeBMat [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
  (11 / 6 : ℝ) • 1 + (k * ε) • crossLaplacianMat mHat Δh +
    (k * α * ε) • doubleCrossLaplacianMat mHat Δh
theorem schemeBMat_def [DecidableEq J] (k α ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) : schemeBMat k α ε mHat Δh = (11 / 6 : ℝ) • 1 +
      (k * ε) • crossLaplacianMat mHat Δh + (k * α * ε) • doubleCrossLaplacianMat mHat Δh := by rfl
@[grind =] theorem schemeBMat_apply [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (p q : Fin 3 × J) :
    schemeBMat k α ε mHat Δh p q = (11 / 6 : ℝ) * (1 : Matrix (Fin 3 × J) (Fin 3 × J) ℝ) p q +
      (k * ε) * crossLaplacianMat mHat Δh p q +
      (k * α * ε) * doubleCrossLaplacianMat mHat Δh p q := by simp [schemeBMat_def]

/-- Exact double-cross part `H₂ = (11 / 6) I + k α ε (mHat × (mHat × Δ_h))` of Scheme B. -/
noncomputable def schemeBPrintedH [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
  (11 / 6 : ℝ) • 1 + (k * α * ε) • doubleCrossLaplacianMat mHat Δh
theorem schemeBPrintedH_def [DecidableEq J] (k α ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) : schemeBPrintedH k α ε mHat Δh =
      (11 / 6 : ℝ) • 1 + (k * α * ε) • doubleCrossLaplacianMat mHat Δh := by rfl
@[grind =] theorem schemeBPrintedH_apply [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (p q : Fin 3 × J) :
    schemeBPrintedH k α ε mHat Δh p q = (11 / 6 : ℝ) * (1 : Matrix (Fin 3 × J) (Fin 3 × J) ℝ) p q +
      (k * α * ε) * doubleCrossLaplacianMat mHat Δh p q := by simp [schemeBPrintedH_def]

/-- Explicit `3 × 3` block-entry formula for `schemeBPrintedH`, showing the `(1, 2)` block has
`mHat i 1 * mHat i 2` (rather than `mHat i 0 * mHat i 1`). -/
theorem schemeBPrintedH_block_apply [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (a b : Fin 3) (i j : J) :
    schemeBPrintedH k α ε mHat Δh (a, i) (b, j) =
      ![![(if i = j then (11 / 6 : ℝ) else 0) - k * α * ε * (mHat i 1 ^ 2 + mHat i 2 ^ 2) * Δh i j,
          k * α * ε * (mHat i 0 * mHat i 1) * Δh i j,
          k * α * ε * (mHat i 0 * mHat i 2) * Δh i j],
        ![k * α * ε * (mHat i 0 * mHat i 1) * Δh i j,
          (if i = j then (11 / 6 : ℝ) else 0) - k * α * ε * (mHat i 0 ^ 2 + mHat i 2 ^ 2) * Δh i j,
          k * α * ε * (mHat i 1 * mHat i 2) * Δh i j],
        ![k * α * ε * (mHat i 0 * mHat i 2) * Δh i j,
          k * α * ε * (mHat i 1 * mHat i 2) * Δh i j,
          (if i = j then (11 / 6 : ℝ) else 0) -
            k * α * ε * (mHat i 0 ^ 2 + mHat i 1 ^ 2) * Δh i j]] a b := by
  simp only [schemeBPrintedH_apply, doubleCrossLaplacianMat_apply, crossProductMatrix_sq_eq,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Off-diagonal cross-product part `S₂ = k ε (mHat × Δ_h)` of Scheme B. -/
noncomputable def schemeBPrintedS (k ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) : Matrix (Fin 3 × J) (Fin 3 × J) ℝ := (k * ε) • crossLaplacianMat mHat Δh
theorem schemeBPrintedS_def (k ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    schemeBPrintedS k ε mHat Δh = (k * ε) • crossLaplacianMat mHat Δh := by rfl
@[grind =] theorem schemeBPrintedS_apply (k ε : ℝ) (mHat : J → EuclideanSpace ℝ (Fin 3))
    (Δh : Matrix J J ℝ) (p q : Fin 3 × J) :
    schemeBPrintedS k ε mHat Δh p q = (k * ε) * crossLaplacianMat mHat Δh p q := by
  simp [schemeBPrintedS_def]

theorem schemeBMat_eq_printedH_add_printedS [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) :
    schemeBMat k α ε mHat Δh = schemeBPrintedH k α ε mHat Δh + schemeBPrintedS k ε mHat Δh := by
  rw [schemeBMat_def, schemeBPrintedH_def, schemeBPrintedS_def]; abel

/-- Explicit `3 × 3` block-entry formula for `schemeBMat`, showing the `(1, 2)` block has
`mHat i 1 * mHat i 2` (rather than `mHat i 0 * mHat i 1`). -/
theorem schemeBMat_block_apply [DecidableEq J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (a b : Fin 3) (i j : J) :
    schemeBMat k α ε mHat Δh (a, i) (b, j) =
      ![![(if i = j then (11 / 6 : ℝ) else 0) - k * α * ε * (mHat i 1 ^ 2 + mHat i 2 ^ 2) * Δh i j,
          -k * ε * mHat i 2 * Δh i j + k * α * ε * (mHat i 0 * mHat i 1) * Δh i j,
          k * ε * mHat i 1 * Δh i j + k * α * ε * (mHat i 0 * mHat i 2) * Δh i j],
        ![k * ε * mHat i 2 * Δh i j + k * α * ε * (mHat i 0 * mHat i 1) * Δh i j,
          (if i = j then (11 / 6 : ℝ) else 0) - k * α * ε * (mHat i 0 ^ 2 + mHat i 2 ^ 2) * Δh i j,
          -k * ε * mHat i 0 * Δh i j + k * α * ε * (mHat i 1 * mHat i 2) * Δh i j],
        ![-k * ε * mHat i 1 * Δh i j + k * α * ε * (mHat i 0 * mHat i 2) * Δh i j,
          k * ε * mHat i 0 * Δh i j + k * α * ε * (mHat i 1 * mHat i 2) * Δh i j,
          (if i = j then (11 / 6 : ℝ) else 0) -
            k * α * ε * (mHat i 0 ^ 2 + mHat i 1 ^ 2) * Δh i j]] a b := by
  rw [schemeBMat_eq_printedH_add_printedS, Matrix.add_apply, schemeBPrintedH_block_apply,
    schemeBPrintedS_apply, crossLaplacianMat_apply]
  fin_cases a <;> fin_cases b <;> simp [TauCeti.crossProductMatrix_apply] <;> ring

/-- Scheme B right-hand side obtained by scaling the BDF3 step equation by `k`. -/
noncomputable def schemeBRHS (k α : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3)) :
    Fin 3 × J → ℝ := gridToBlock fun j ↦
  let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
  (3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) -
    (k * α) • vec3Cross mHat (vec3Cross mHat (fHat j))
theorem schemeBRHS_def (k α : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3)) :
    schemeBRHS k α m₀ m₁ m₂ fHat = gridToBlock fun j ↦
      let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      (3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) -
        (k * α) • vec3Cross mHat (vec3Cross mHat (fHat j)) := by rfl
@[grind =] theorem schemeBRHS_apply (k α : ℝ) (m₀ m₁ m₂ fHat : J → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) (j : J) : schemeBRHS k α m₀ m₁ m₂ fHat (a, j) =
      let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      ((3 : ℝ) • m₂ j - (3 / 2 : ℝ) • m₁ j + (1 / 3 : ℝ) • m₀ j - k • vec3Cross mHat (fHat j) -
        (k * α) • vec3Cross mHat (vec3Cross mHat (fHat j))) a := by rfl

/-- Equivalence between the BDF3 Scheme B discrete step and `schemeBMat *ᵥ gridToBlock mTilde =
schemeBRHS` for `k ≠ 0`. -/
theorem schemeB_step_iff_mulVec_eq [Fintype J] [DecidableEq J] {k : ℝ} (hk : k ≠ 0) (α ε : ℝ)
    (Δh : Matrix J J ℝ) (m₀ m₁ m₂ mTilde fHat : J → EuclideanSpace ℝ (Fin 3)) :
    (∀ j : J, let mHat := extrapolate3 (m₀ j) (m₁ j) (m₂ j)
      let lapM : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j
      k⁻¹ • bdf3Combo (m₀ j) (m₁ j) (m₂ j) (mTilde j) =
        -vec3Cross mHat (ε • lapM + fHat j) -
          α • vec3Cross mHat (vec3Cross mHat (ε • lapM + fHat j))) ↔
      schemeBMat k α ε (fun j ↦ extrapolate3 (m₀ j) (m₁ j) (m₂ j)) Δh *ᵥ gridToBlock mTilde =
        schemeBRHS k α m₀ m₁ m₂ fHat := by
  have hrow (a : Fin 3) (j : J) :
      (schemeBMat k α ε (fun j ↦ extrapolate3 (m₀ j) (m₁ j) (m₂ j)) Δh *ᵥ
        gridToBlock mTilde) (a, j) = schemeBRHS k α m₀ m₁ m₂ fHat (a, j) ↔
      (k⁻¹ • bdf3Combo (m₀ j) (m₁ j) (m₂ j) (mTilde j)) a =
        (-vec3Cross (extrapolate3 (m₀ j) (m₁ j) (m₂ j))
            (ε • (WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j) + fHat j) -
          α • vec3Cross (extrapolate3 (m₀ j) (m₁ j) (m₂ j))
            (vec3Cross (extrapolate3 (m₀ j) (m₁ j) (m₂ j))
              (ε • (WithLp.toLp 2 fun b ↦ (Δh *ᵥ fun i ↦ mTilde i b) j) + fHat j))) a := by
    rw [schemeBMat_def, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, gridToBlock_apply, crossLaplacianMat_mulVec,
      doubleCrossLaplacianMat_mulVec, schemeBRHS_apply, vec3Cross_add_right, vec3Cross_smul_right,
      vec3Cross_add_right, vec3Cross_smul_right]
    simp only [bdf3Combo_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      smul_eq_mul]
    rw [inv_mul_eq_iff_of_ne_zero hk]; constructor <;> intro h <;> linarith
  exact ⟨fun hs ↦ funext fun ⟨a, j⟩ ↦ (hrow a j).mpr (congrFun (congrArg WithLp.ofLp (hs j)) a),
    fun hs j ↦ WithLp.ofLp_injective 2 (funext fun a ↦ (hrow a j).mp (congrFun hs (a, j)))⟩

/-- Scheme A and Scheme B coefficient matrices differ by
`-(k α ε) (blockLaplacian Δ_h + doubleCrossLaplacianMat mHat Δ_h)`, which is nonzero for every
vector field `mHat` whenever `k α ε ≠ 0` and `Δ_h ≠ 0`. -/
theorem remark_schemeA_ne_schemeB [DecidableEq J] {k α ε : ℝ} (hkae : k * α * ε ≠ 0)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) {Δh : Matrix J J ℝ} (hΔ : Δh ≠ 0) :
    schemeAMat k α ε mHat Δh - schemeBMat k α ε mHat Δh =
      -(k * α * ε) • (blockLaplacian Δh + doubleCrossLaplacianMat mHat Δh) ∧
      schemeAMat k α ε mHat Δh ≠ schemeBMat k α ε mHat Δh := by
  have hdiff : schemeAMat k α ε mHat Δh - schemeBMat k α ε mHat Δh =
      -(k * α * ε) • (blockLaplacian Δh + doubleCrossLaplacianMat mHat Δh) := by
    rw [schemeAMat_def, schemeBMat_def]; module
  refine ⟨hdiff, fun heq ↦ hΔ (Matrix.ext fun i j ↦ ?_)⟩
  have h0 := (smul_eq_zero.mp (by rw [← hdiff, heq, sub_self])).resolve_left (neg_ne_zero.mpr hkae)
  by_contra hij
  set C := TauCeti.crossProductMatrix ℝ (mHat i).ofLp
  have hM : (1 : Matrix (Fin 3) (Fin 3) ℝ) + C * C = 0 := by
    ext a b
    have hab := congrFun (congrFun h0 (a, i)) (b, j)
    simp only [Matrix.add_apply, blockLaplacian_apply, doubleCrossLaplacianMat_apply,
      Matrix.zero_apply] at hab
    have hmul : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + C * C) a b * Δh i j = 0 := by
      by_cases h : a = b
      · simp only [Matrix.add_apply, Matrix.one_apply, h, ite_true, add_mul, one_mul]
        simpa [C, h] using hab
      · simp only [Matrix.add_apply, Matrix.one_apply, h, ite_false, zero_add]
        simpa [C, h] using hab
    exact (mul_eq_zero.mp hmul).resolve_right hij
  by_cases hv : (mHat i).ofLp = 0
  · have h00 := congrFun (congrFun hM 0) 0
    simp [C, hv, Matrix.zero_apply] at h00
  · have hmulv : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + C * C) *ᵥ (mHat i).ofLp = 0 := by
      rw [hM, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec, cross_self,
      LinearMap.map_zero, add_zero] at hmulv
    exact hv hmulv

/-- Remark 2.1 (bullet 1, second clause): on the 2-node 1D fourth-order Neumann grid with
unit-sphere levels `m₀, m₁, m₂`, `⟪mHat j, Δ_h mHat j⟫ ≠ -|∇_h mHat j|²` can occur. -/
theorem remark_damping_inner_laplacian_ne_neg_gradSq :
    ∃ (m₀ m₁ m₂ : Fin 2 → EuclideanSpace ℝ (Fin 3)) (j : Fin 2),
      (∀ r : Fin 2, ‖m₀ r‖ = 1 ∧ ‖m₁ r‖ = 1 ∧ ‖m₂ r‖ = 1) ∧
      let mHat : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun r ↦ extrapolate3 (m₀ r) (m₁ r) (m₂ r)
      let lapM : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 fun b ↦ (fourthOrderNeumannLaplacian1D 2 1 *ᵥ fun i ↦ mHat i b) j
      inner ℝ (mHat j) lapM ≠ -fourthOrderNeumannGradNormSq1D 2 1 mHat j := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
  refine ⟨f, f, f, 0, fun r ↦ ?_, ?_⟩
  · fin_cases r <;> [exact ⟨norm_toLp_e0, norm_toLp_e0, norm_toLp_e0⟩;
      exact ⟨norm_toLp_e1, norm_toLp_e1, norm_toLp_e1⟩]
  · dsimp only
    simp_rw [extrapolate3_const]
    have hL : ∀ i j : Fin 2, Matrix.neumannLaplacian1D 2 i j = if i = j then 1 else -1 :=
      fun i j ↦ by
        rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, Matrix.mul_apply,
          Fin.sum_univ_one]
        fin_cases i <;> fin_cases j <;> simp [Matrix.neumannDiffMatrix_apply]
    have hL2 : ∀ i j : Fin 2, ((Matrix.neumannLaplacian1D 2) ^ 2) i j = if i = j then 2 else -2 :=
      fun i j ↦ by
        rw [sq, Matrix.mul_apply, Fin.sum_univ_two, hL, hL, hL, hL]
        fin_cases i <;> fin_cases j <;> norm_num
    have hΔ : ∀ i j : Fin 2, fourthOrderNeumannLaplacian1D 2 1 i j =
        if i = j then -(7 / 6 : ℝ) else (7 / 6 : ℝ) := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [fourthOrderNeumannLaplacian1D_apply, hL2] <;> norm_num
    have hlap : inner ℝ (f 0)
        (WithLp.toLp 2 fun b ↦ (fourthOrderNeumannLaplacian1D 2 1 *ᵥ fun i ↦ f i b) 0) =
        -(7 / 6 : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [Pi.star_apply, star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.toLp_apply]
      rw [hΔ 0 0, hΔ 0 1]; norm_num
    have hgrad_term : ∀ a : Fin 3,
        fourthOrderDiff1Seq 1 (neumannGhostExtend 2 fun r ↦ f r a) ((0 : Fin 2) : ℤ) =
          (2 / 3 : ℝ) * (f 1 a - f 0 a) := fun a ↦ by
      rw [fourthOrderDiff1Seq_eq_stencil (by norm_num : (1 : ℝ) ≠ 0)]
      have hm2 : neumannGhostExtend 2 (fun r ↦ f r a) (((0 : Fin 2) : ℤ) - 2) = f 1 a :=
        neumannGhostExtend_neg_two (by decide) _
      have hm1 : neumannGhostExtend 2 (fun r ↦ f r a) (((0 : Fin 2) : ℤ) - 1) = f 0 a :=
        neumannGhostExtend_neg_one (by decide) _
      have hp1 : neumannGhostExtend 2 (fun r ↦ f r a) (((0 : Fin 2) : ℤ) + 1) = f 1 a :=
        neumannGhostExtend_coe 2 _ 1
      have hp2 : neumannGhostExtend 2 (fun r ↦ f r a) (((0 : Fin 2) : ℤ) + 2) = f 1 a :=
        neumannGhostExtend_natCast (by decide) _
      rw [hm2, hm1, hp1, hp2]; ring
    have hgrad : fourthOrderNeumannGradNormSq1D 2 1 f 0 = 8 / 9 := by
      rw [fourthOrderNeumannGradNormSq1D_apply, Fin.sum_univ_three]
      simp_rw [hgrad_term]
      have hf0 : f 0 = WithLp.toLp 2 ![1, 0, 0] := rfl
      have hf1 : f 1 = WithLp.toLp 2 ![0, 1, 0] := rfl
      rw [hf0, hf1]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [hlap, hgrad]; norm_num

/-- Remark 2.1 (bullet 2, RHS claim): whenever `k * α ≠ 0`, there exist unit-sphere time levels on
`Fin 1` for which both `schemeARHS` and `schemeARHSRepaired` differ from `schemeBRHS`. -/
theorem remark_schemeA_rhs_ne_schemeB_rhs {k α : ℝ} (hka : k * α ≠ 0) (ε : ℝ) :
    ∃ (m₀ m₁ m₂ fHat : Fin 1 → EuclideanSpace ℝ (Fin 3)) (gradSqHat : Fin 1 → ℝ),
      (∀ j : Fin 1, ‖m₀ j‖ = 1 ∧ ‖m₁ j‖ = 1 ∧ ‖m₂ j‖ = 1) ∧
      schemeARHS k α ε m₀ m₁ m₂ fHat gradSqHat ≠ schemeBRHS k α m₀ m₁ m₂ fHat ∧
      schemeARHSRepaired k α ε m₀ m₁ m₂ fHat gradSqHat ≠ schemeBRHS k α m₀ m₁ m₂ fHat := by
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let mHat : EuclideanSpace ℝ (Fin 3) := extrapolate3 e0 e0 e1
  have hmHat : mHat = WithLp.toLp 2 ![-2, 3, 0] := by
    ext a; fin_cases a <;> simp [mHat, e0, e1]; norm_num
  have hc1 : vec3Cross mHat e1 = WithLp.toLp 2 ![0, 0, -2] := by
    ext a; fin_cases a <;> simp [hmHat, e1, vec3Cross_eq_toLp]
  have hc2 : vec3Cross mHat (vec3Cross mHat e1) = WithLp.toLp 2 ![-6, -4, 0] := by
    rw [hc1]; ext a; fin_cases a <;> simp [hmHat, vec3Cross_eq_toLp] <;> norm_num
  have hin : inner ℝ mHat e1 = 3 := by
    rw [hmHat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [e1]
  refine ⟨fun _ ↦ e0, fun _ ↦ e0, fun _ ↦ e1, fun _ ↦ e1, fun _ ↦ 0,
    fun _ ↦ ⟨norm_toLp_e0, norm_toLp_e0, norm_toLp_e1⟩, ?_, ?_⟩
  · intro heq
    have h1 := congrFun heq (1, 0)
    rw [schemeARHS_apply, schemeBRHS_apply] at h1
    change (((3 : ℝ) • e1 - (3 / 2 : ℝ) • e0 + (1 / 3 : ℝ) • e0 - k • vec3Cross mHat e1 +
        (k * α) • e1 + (k * α * (ε * 0 + inner ℝ mHat e1)) • mHat) 1) =
      (((3 : ℝ) • e1 - (3 / 2 : ℝ) • e0 + (1 / 3 : ℝ) • e0 - k • vec3Cross mHat e1 -
        (k * α) • vec3Cross mHat (vec3Cross mHat e1)) 1) at h1
    rw [hc2, hc1, hin, hmHat] at h1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, e0, e1] at h1
    apply hka; linarith
  · intro heq
    have h1 := congrFun heq (1, 0)
    rw [schemeARHSRepaired_apply, schemeBRHS_apply] at h1
    change (((3 : ℝ) • e1 - (3 / 2 : ℝ) • e0 + (1 / 3 : ℝ) • e0 - k • vec3Cross mHat e1 +
        (k * α) • e1 + (k * α * (ε * 0 - inner ℝ mHat e1)) • mHat) 1) =
      (((3 : ℝ) • e1 - (3 / 2 : ℝ) • e0 + (1 / 3 : ℝ) • e0 - k • vec3Cross mHat e1 -
        (k * α) • vec3Cross mHat (vec3Cross mHat e1)) 1) at h1
    rw [hc2, hc1, hin, hmHat] at h1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, e0, e1] at h1
    apply hka; linarith
end SchemesAB

end Papers.arxiv_2608_24576
