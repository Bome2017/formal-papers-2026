module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien
   Nguyen, Bicheng Ying, Shiqian Ma, "Toward a Systematic Understanding and Interactive Search
   of Lyapunov-Style Proofs in Optimization", arXiv:2606.26077,
   https://arxiv.org/abs/2606.26077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Convex.Strong

/-!
# PEP-to-Lyapunov Theory and Problem Reformulations (`arXiv:2606.26077`)

Foundational theory for translating PEP proofs into concise Lyapunov-style proofs from
`arXiv:2606.26077`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- **Smooth convex minimization & Gram traces**: Nesterov cocoercivity equivalence, outer-product
  and symmetrized `Matrix.gram ℝ` trace formulas, fixed-step PEP (`sections/2_background.tex`).
- **Maximally $\mu$-strongly monotone inclusions**: Cayley operator $T_\mu$, inverse realization
  `cayleyInverseOp`, zero-set correspondence, $(1 + 2\mu)^{-1}$-contraction equivalence, and
  monotone PEP (`sections/2_background.tex`).
- **Partial-sum Lyapunov, Proposition 1, admissibility & Schur completion**: monotone partial-sum
  Lyapunov sequences, $V = B A B^\transpose$, admissibility criteria, Schur basis completion
  (`sections/3_theory.tex`, `sections/appendix_linear_algebra_prop.tex`).
- **Smooth convex-concave minimax saddle operator**: monotonicity, Lipschitz invariance, saddle
  point $0 = A x_\star$, minimax PEP trace (`sections/appendix_background.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_26077

/-! ### Section 1: Gram Matrices, Outer Products, and Symmetrization -/

section GramAndMatrixHelpers

/-- Linear combination `∑ i, v i • P i` of columns `P : Fin m → H`. -/
def evalCols {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) (v : Fin m → ℝ) : H := ∑ i, v i • P i
theorem evalCols_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) (v : Fin m → ℝ) : evalCols P v = ∑ i, v i • P i := rfl
@[simp, grind =] theorem evalCols_zero {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) : evalCols P 0 = 0 := by simp [evalCols_def]
theorem evalCols_add {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) (u v : Fin m → ℝ) : evalCols P (u + v) = evalCols P u + evalCols P v := by
  simp [evalCols_def, add_smul, Finset.sum_add_distrib]
theorem evalCols_smul {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) (c : ℝ) (u : Fin m → ℝ) : evalCols P (c • u) = c • evalCols P u := by
  simp [evalCols_def, Finset.smul_sum, smul_smul]
theorem evalCols_sub {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) (u v : Fin m → ℝ) : evalCols P (u - v) = evalCols P u - evalCols P v := by
  simp [evalCols_def, sub_smul, Finset.sum_sub_distrib]
theorem evalCols_neg {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) (u : Fin m → ℝ) : evalCols P (-u) = -evalCols P u := by
  simp [evalCols_def, Finset.sum_neg_distrib]
@[simp, grind =] theorem evalCols_single {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (P : Fin m → H) (i : Fin m) : evalCols P (Pi.single i (1 : ℝ)) = P i := by
  classical
  simp [evalCols_def, Pi.single_apply]
theorem evalCols_sum {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*} {m : ℕ}
    (P : Fin m → H) (s : Finset ι) (u : ι → Fin m → ℝ) :
    evalCols P (∑ j ∈ s, u j) = ∑ j ∈ s, evalCols P (u j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, evalCols_add, ih]

/-- Symmetrization `(1 / 2) • (M + Mᵀ)` of a square real matrix. -/
noncomputable def symMatrix {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
theorem symMatrix_def {n : Type*} (M : Matrix n n ℝ) :
    symMatrix M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl
@[simp, grind =] theorem symMatrix_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    symMatrix M i j = (1 / 2 : ℝ) * (M i j + M j i) := rfl
theorem isSymm_symMatrix {n : Type*} (M : Matrix n n ℝ) : (symMatrix M).IsSymm := by
  ext i j; simp [add_comm]

private lemma isSymm_vecMulVec_self {n : Type*} (s : n → ℝ) : (Matrix.vecMulVec s s).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
private lemma posSemidef_vecMulVec_self {n : Type*} (s : n → ℝ) :
    (Matrix.vecMulVec s s).PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecMulVec_self s), fun x ↦ ?_⟩
  have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec s s i j * xj) =
      (x.sum fun i xi ↦ xi * s i) ^ 2 := by
    rw [sq, Finsupp.sum_mul]; refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun j _ ↦ ?_; simp [Matrix.vecMulVec_apply]; ring
  rw [hsq]; exact sq_nonneg _

section GramInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isSymm_gram {m : ℕ} (P : Fin m → H) : (Matrix.gram ℝ P).IsSymm :=
  funext fun _ ↦ funext fun _ ↦ real_inner_comm ..
theorem dotProduct_mulVec_gram {m : ℕ} (P : Fin m → H) (u v : Fin m → ℝ) :
    u ⬝ᵥ (Matrix.gram ℝ P *ᵥ v) = ⟪evalCols P u, evalCols P v⟫_ℝ := by
  simpa [evalCols_def] using Matrix.star_dotProduct_gram_mulVec P u v
theorem trace_gram_mul_vecMulVec {m : ℕ} (P : Fin m → H) (u v : Fin m → ℝ) :
    (Matrix.gram ℝ P * Matrix.vecMulVec u v).trace = ⟪evalCols P u, evalCols P v⟫_ℝ := by
  rw [evalCols_def, evalCols_def, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.gram_apply,
    Matrix.vecMulVec_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (P i) (P j)]; ring
theorem trace_gram_mul_transpose {m : ℕ} (P : Fin m → H) (M : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.gram ℝ P * Mᵀ).trace = (Matrix.gram ℝ P * M).trace := by
  calc (Matrix.gram ℝ P * Mᵀ).trace = ((Matrix.gram ℝ P * Mᵀ)ᵀ).trace :=
        (Matrix.trace_transpose _).symm
    _ = (M * (Matrix.gram ℝ P)ᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (M * Matrix.gram ℝ P).trace := by rw [(isSymm_gram P).eq]
    _ = (Matrix.gram ℝ P * M).trace := Matrix.trace_mul_comm M (Matrix.gram ℝ P)
theorem trace_gram_mul_symMatrix {m : ℕ} (P : Fin m → H) (M : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.gram ℝ P * symMatrix M).trace = (Matrix.gram ℝ P * M).trace := by
  rw [symMatrix_def, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    trace_gram_mul_transpose, smul_eq_mul]; ring
theorem trace_gram_mul_symMatrix_vecMulVec {m : ℕ} (P : Fin m → H) (u v : Fin m → ℝ) :
    (Matrix.gram ℝ P * symMatrix (Matrix.vecMulVec u v)).trace =
      ⟪evalCols P u, evalCols P v⟫_ℝ := by
  rw [trace_gram_mul_symMatrix, trace_gram_mul_vecMulVec]
theorem trace_gram_mul_vecMulVec_self {m : ℕ} (P : Fin m → H) (s : Fin m → ℝ) :
    (Matrix.gram ℝ P * Matrix.vecMulVec s s).trace = ‖evalCols P s‖ ^ 2 := by
  rw [trace_gram_mul_vecMulVec, real_inner_self_eq_norm_sq]

end GramInnerProduct

end GramAndMatrixHelpers

/-! ### Section 2: Smooth Convex Minimization and Nesterov Cocoercivity -/

section SmoothConvexMinimization

/-- Symmetrizing Nesterov's cocoercivity inequality yields `(1 / L)`-cocoercivity of `g`. -/
theorem isCocoercive_of_nesterov_cocoercivity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (h : ∀ x y : H, f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ 0) :
    IsCocoercive (1 / L) g := by
  intro x y; have h1 := h x y; have h2 := h y x
  have hyx : ⟪g x, y - x⟫_ℝ = -⟪g x, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right]
  rw [hyx, norm_sub_rev (g y) (g x)] at h2
  have hinner : ⟪g y, x - y⟫_ℝ - ⟪g x, x - y⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ := by
    rw [inner_sub_left]; ring
  have htwo : (1 / (2 * L)) * ‖g x - g y‖ ^ 2 + (1 / (2 * L)) * ‖g x - g y‖ ^ 2 =
      (1 / L) * ‖g x - g y‖ ^ 2 := by have hL0 := hL.ne'; field_simp; ring
  linarith

section CocoercivityEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Forward Nesterov cocoercivity inequality for convex functions with $L$-Lipschitz gradient. -/
theorem nesterov_cocoercivity_of_convexOn_of_lipschitz {L : ℝ} (hL : 0 < L)
    {f : H → ℝ} {g : H → H} (hg : ∀ x : H, HasGradientAt f (g x) x)
    (hf : ConvexOn ℝ univ f) (hLip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : H) :
    f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ 0 := by
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp hf
  have hfd_lip : ∀ u ∈ (univ : Set H), ∀ v ∈ (univ : Set H),
      ‖innerSL ℝ (g u) - innerSL ℝ (g v)‖ ≤ L * ‖u - v‖ := fun u _ v _ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL.le (norm_nonneg _)) fun w ↦ ?_
    have hsub : (innerSL ℝ (g u) - innerSL ℝ (g v)) w = ⟪g u - g v, w⟫_ℝ := by simp [inner_sub_left]
    rw [hsub, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ w).trans (mul_le_mul_of_nonneg_right (hLip u v) (norm_nonneg w))
  let z : H := x - (1 / L) • (g x - g y)
  have hconv := htan y (mem_univ y) z (mem_univ z)
  have hdesc := le_add_fderiv_add_div_two convex_univ
    (fun w _ ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg w)).hasFDerivWithinAt)
    hfd_lip (mem_univ z) (mem_univ x)
  have hzx : z - x = -((1 / L) • (g x - g y)) := by simp [z]
  have hzy : z - y = (x - y) - (1 / L) • (g x - g y) := by simp [z]; abel
  have hgx_in : (innerSL ℝ (g x)) (z - x) = -(1 / L) * ⟪g x, g x - g y⟫_ℝ := by
    rw [hzx, map_neg, map_smul, innerSL_apply_apply, smul_eq_mul]; ring
  have hgy_in : ⟪g y, z - y⟫_ℝ = ⟪g y, x - y⟫_ℝ - (1 / L) * ⟪g y, g x - g y⟫_ℝ := by
    rw [hzy, inner_sub_right, real_inner_smul_right]
  have hzn : ‖z - x‖ ^ 2 = (1 / L) ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [hzx, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hgx_in, hzn] at hdesc; rw [hgy_in] at hconv
  have hdiff : ⟪g x, g x - g y⟫_ℝ - ⟪g y, g x - g y⟫_ℝ = ‖g x - g y‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hcoef : -(1 / L) * ‖g x - g y‖ ^ 2 + L / 2 * ((1 / L) ^ 2 * ‖g x - g y‖ ^ 2) =
      -((1 / (2 * L)) * ‖g x - g y‖ ^ 2) := by have hL0 := hL.ne'; field_simp; ring
  have hsum : f y - f x + ⟪g y, x - y⟫_ℝ ≤ -(1 / L) * (⟪g x, g x - g y⟫_ℝ -
      ⟪g y, g x - g y⟫_ℝ) + L / 2 * ((1 / L) ^ 2 * ‖g x - g y‖ ^ 2) := by linarith
  rw [hdiff, hcoef] at hsum; linarith

/-- Equivalence between convexity with $L$-Lipschitz gradient ($L > 0$) and Nesterov's
pairwise cocoercivity inequality. -/
theorem convexOn_and_lipschitz_iff_nesterov_cocoercivity {L : ℝ} (hL : 0 < L)
    {f : H → ℝ} {g : H → H} (hg : ∀ x : H, HasGradientAt f (g x) x) :
    (ConvexOn ℝ univ f ∧ ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) ↔
      ∀ x y : H, f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ 0 :=
  ⟨fun ⟨hf, hLip⟩ ↦ nesterov_cocoercivity_of_convexOn_of_lipschitz hL hg hf hLip,
    fun h ↦ (baillon_haddad_isCocoercive_iff_of_hasGradientAt hL hg).mpr
      (isCocoercive_of_nesterov_cocoercivity hL h)⟩

end CocoercivityEquiv

section SmoothConvexPEP

/-- Symmetric PEP matrix `Sym(g_j (x_i - x_j)ᵀ) + (1 / (2L)) (g_i - g_j)(g_i - g_j)ᵀ`. -/
noncomputable def smoothConvexMat {m : ℕ} (L : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  symMatrix (Matrix.vecMulVec gVecⱼ (xVecᵢ - xVecⱼ)) +
    (1 / (2 * L)) • Matrix.vecMulVec (gVecᵢ - gVecⱼ) (gVecᵢ - gVecⱼ)
theorem smoothConvexMat_def {m : ℕ} (L : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    smoothConvexMat L xVecᵢ xVecⱼ gVecᵢ gVecⱼ =
      symMatrix (Matrix.vecMulVec gVecⱼ (xVecᵢ - xVecⱼ)) +
        (1 / (2 * L)) • Matrix.vecMulVec (gVecᵢ - gVecⱼ) (gVecᵢ - gVecⱼ) := rfl
theorem isSymm_smoothConvexMat {m : ℕ} (L : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    (smoothConvexMat L xVecᵢ xVecⱼ gVecᵢ gVecⱼ).IsSymm :=
  (isSymm_symMatrix _).add ((isSymm_vecMulVec_self _).smul _)
theorem trace_gram_mul_smoothConvexMat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (P : Fin m → H) (L : ℝ)
    (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    (Matrix.gram ℝ P * smoothConvexMat L xVecᵢ xVecⱼ gVecᵢ gVecⱼ).trace =
      ⟪evalCols P gVecⱼ, evalCols P xVecᵢ - evalCols P xVecⱼ⟫_ℝ +
        (1 / (2 * L)) * ‖evalCols P gVecᵢ - evalCols P gVecⱼ‖ ^ 2 := by
  rw [smoothConvexMat_def, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    trace_gram_mul_symMatrix_vecMulVec, trace_gram_mul_vecMulVec_self, evalCols_sub,
    evalCols_sub, smul_eq_mul]

/-- General PEP-to-trace identity for smooth convex minimization. -/
theorem pepSmoothConvex_eq_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι ιJ : Type*} {m : ℕ} (P : Fin m → H) (L ν : ℝ) (I_pairs : Finset (ι × ι)) (J_sos : Finset ιJ)
    (xVec gVec : ι → Fin m → ℝ) (x₀Vec xStarVec : Fin m → ℝ) (fVal : ι → ℝ) (fN fStar : ℝ)
    (lam : ι → ι → ℝ) (alpha : ιJ → ℝ) (sVec : ιJ → Fin m → ℝ) :
    (fN - fStar - ν * ‖evalCols P x₀Vec - evalCols P xStarVec‖ ^ 2 =
      ∑ p ∈ I_pairs, lam p.1 p.2 * (fVal p.2 - fVal p.1 + ⟪evalCols P (gVec p.2),
        evalCols P (xVec p.1) - evalCols P (xVec p.2)⟫_ℝ +
        (1 / (2 * L)) * ‖evalCols P (gVec p.1) - evalCols P (gVec p.2)‖ ^ 2) -
        ∑ ℓ ∈ J_sos, alpha ℓ * ‖evalCols P (sVec ℓ)‖ ^ 2) ↔
    (fN - fStar - ν *
        (Matrix.gram ℝ P * Matrix.vecMulVec (x₀Vec - xStarVec) (x₀Vec - xStarVec)).trace =
      ∑ p ∈ I_pairs, lam p.1 p.2 * (fVal p.2 - fVal p.1 +
        (Matrix.gram ℝ P * smoothConvexMat L (xVec p.1) (xVec p.2) (gVec p.1) (gVec p.2)).trace) -
        ∑ ℓ ∈ J_sos, alpha ℓ *
          (Matrix.gram ℝ P * Matrix.vecMulVec (sVec ℓ) (sVec ℓ)).trace) := by
  simp only [trace_gram_mul_vecMulVec_self, evalCols_sub, trace_gram_mul_smoothConvexMat, add_assoc]

/-- Column family `[x₀, x⋆, g₀, …, g_N]` for an `N`-step smooth convex first-order method. -/
def smoothConvexCols {H : Type*} (N : ℕ) (x₀ xStar : H) (gIter : Fin (N + 1) → H) :
    Fin (N + 3) → H :=
  fun i ↦ if h0 : i.1 = 0 then x₀ else if h1 : i.1 = 1 then xStar else gIter ⟨i.1 - 2, by omega⟩
/-- Gradient coordinate vector `e_{i+2}` in `Fin (N + 3) → ℝ`. -/
def smoothConvexGVec (N : ℕ) (i : Fin (N + 1)) : Fin (N + 3) → ℝ :=
  Pi.single ⟨i.1 + 2, by omega⟩ 1
/-- Recursive iterate coordinate vectors `x_0 = e_0` and `x_{k+1} = x_k - ∑ j ≤ k, h_{k+1,j} g_j`.
-/
def smoothConvexXVec (h : ℕ → ℕ → ℝ) (N : ℕ) : ℕ → (Fin (N + 3) → ℝ)
  | 0 => Pi.single 0 1
  | k + 1 => smoothConvexXVec h N k -
      ∑ j : Fin (k + 1), if hj : j.1 < N + 1 then h (k + 1) j.1 • smoothConvexGVec N ⟨j.1, hj⟩
        else 0
theorem evalCols_smoothConvexGVec {H : Type*} [AddCommGroup H] [Module ℝ H] {N : ℕ}
    (x₀ xStar : H) (gIter : Fin (N + 1) → H) (i : Fin (N + 1)) :
    evalCols (smoothConvexCols N x₀ xStar gIter) (smoothConvexGVec N i) = gIter i := by
  rw [smoothConvexGVec, evalCols_single]; simp [smoothConvexCols]
theorem evalCols_smoothConvexXVec {H : Type*} [AddCommGroup H] [Module ℝ H]
    {N : ℕ} {h : ℕ → ℕ → ℝ} {x : ℕ → H} {xStar : H} {gIter : Fin (N + 1) → H}
    (hx : ∀ (k : ℕ) (hk : k < N),
      x (k + 1) = x k - ∑ j : Fin (k + 1), h (k + 1) j.1 • gIter ⟨j.1, by omega⟩)
    (k : ℕ) (hk : k ≤ N) :
    evalCols (smoothConvexCols N (x 0) xStar gIter) (smoothConvexXVec h N k) = x k := by
  induction k with
  | zero => rw [smoothConvexXVec, evalCols_single]; simp [smoothConvexCols]
  | succ k ih =>
    have hk' : k < N := by omega
    rw [smoothConvexXVec, evalCols_sub, ih hk'.le, evalCols_sum, hx k hk']
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : j.1 < N + 1 := by omega
    simp [hjN, evalCols_smul, evalCols_smoothConvexGVec]

/-- Fixed-step PEP-to-trace identity for smooth convex minimization with step coefficients `h`. -/
theorem pepSmoothConvex_fixedStep_eq_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {ιJ : Type*} (L ν : ℝ) (h : ℕ → ℕ → ℝ) (x : ℕ → H)
    (xStar : H) (fVal : Option (Fin (N + 1)) → ℝ) (gIter : Fin (N + 1) → H)
    (hx : ∀ (k : ℕ) (hk : k < N),
      x (k + 1) = x k - ∑ j : Fin (k + 1), h (k + 1) j.1 • gIter ⟨j.1, by omega⟩)
    (I_pairs : Finset (Option (Fin (N + 1)) × Option (Fin (N + 1)))) (J_sos : Finset ιJ)
    (lam : Option (Fin (N + 1)) → Option (Fin (N + 1)) → ℝ) (alpha : ιJ → ℝ)
    (sVec : ιJ → Fin (N + 3) → ℝ) :
    let P := smoothConvexCols N (x 0) xStar gIter
    let xVec : Option (Fin (N + 1)) → Fin (N + 3) → ℝ :=
      fun o ↦ Option.elim o (Pi.single 1 1) (fun i ↦ smoothConvexXVec h N i.1)
    let gVec : Option (Fin (N + 1)) → Fin (N + 3) → ℝ :=
      fun o ↦ Option.elim o 0 (smoothConvexGVec N)
    let xEval : Option (Fin (N + 1)) → H := fun o ↦ Option.elim o xStar (fun i ↦ x i.1)
    let gEval : Option (Fin (N + 1)) → H := fun o ↦ Option.elim o 0 gIter
    (fVal (some ⟨N, Nat.lt_succ_self N⟩) - fVal none - ν * ‖x 0 - xStar‖ ^ 2 =
      ∑ p ∈ I_pairs, lam p.1 p.2 * (fVal p.2 - fVal p.1 + ⟪gEval p.2, xEval p.1 - xEval p.2⟫_ℝ +
        (1 / (2 * L)) * ‖gEval p.1 - gEval p.2‖ ^ 2) -
        ∑ ℓ ∈ J_sos, alpha ℓ * ‖evalCols P (sVec ℓ)‖ ^ 2) ↔
    (fVal (some ⟨N, Nat.lt_succ_self N⟩) - fVal none - ν * (Matrix.gram ℝ P *
        Matrix.vecMulVec (Pi.single 0 1 - Pi.single 1 1) (Pi.single 0 1 - Pi.single 1 1)).trace =
      ∑ p ∈ I_pairs, lam p.1 p.2 * (fVal p.2 - fVal p.1 +
        (Matrix.gram ℝ P * smoothConvexMat L (xVec p.1) (xVec p.2) (gVec p.1) (gVec p.2)).trace) -
        ∑ ℓ ∈ J_sos, alpha ℓ *
          (Matrix.gram ℝ P * Matrix.vecMulVec (sVec ℓ) (sVec ℓ)).trace) := by
  intro P xVec gVec xEval gEval
  have hx0 : evalCols P (Pi.single 0 1) = x 0 := by rw [evalCols_single]; simp [P, smoothConvexCols]
  have hxS : evalCols P (Pi.single 1 1) = xStar := by
    rw [evalCols_single]; simp [P, smoothConvexCols]
  have hxE : ∀ o, evalCols P (xVec o) = xEval o :=
    Option.rec hxS fun i ↦ evalCols_smoothConvexXVec hx i.1 (Nat.lt_succ_iff.mp i.2)
  have hgE : ∀ o, evalCols P (gVec o) = gEval o :=
    Option.rec (by simp [gVec, gEval]) fun i ↦ evalCols_smoothConvexGVec (x 0) xStar gIter i
  simpa only [hx0, hxS, hxE, hgE] using pepSmoothConvex_eq_trace P L ν I_pairs J_sos xVec gVec
    (Pi.single 0 1) (Pi.single 1 1) fVal (fVal (some ⟨N, Nat.lt_succ_self N⟩)) (fVal none) lam
    alpha sVec
end SmoothConvexPEP
end SmoothConvexMinimization

/-! ### Section 3: Maximally Strongly Monotone Inclusion and Contractive Cayley Equivalence -/
section ProximalMonotoneInclusion
section CayleyAndContraction
section CayleyAlgebra
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- The $\mu$-parametrized Cayley operator `(1 + (1 + 2μ)⁻¹) J_A(y) - (1 + 2μ)⁻¹ y`. -/
noncomputable def cayleyOp (A : H → Set H) (μ : ℝ) (y : H) : H :=
  (1 + 1 / (1 + 2 * μ)) • MonotoneOperator.resolvent A 1 y - (1 / (1 + 2 * μ)) • y
theorem cayleyOp_def (A : H → Set H) (μ : ℝ) : cayleyOp A μ = fun y ↦
    (1 + 1 / (1 + 2 * μ)) • MonotoneOperator.resolvent A 1 y - (1 / (1 + 2 * μ)) • y := rfl
@[simp, grind =] theorem cayleyOp_apply (A : H → Set H) (μ : ℝ) (y : H) : cayleyOp A μ y =
    (1 + 1 / (1 + 2 * μ)) • MonotoneOperator.resolvent A 1 y - (1 / (1 + 2 * μ)) • y := rfl
theorem cayleyOp_zero_param (A : H → Set H) (y : H) :
    cayleyOp A 0 y = (2 : ℝ) • MonotoneOperator.resolvent A 1 y - y := by
  simp [cayleyOp_apply]; norm_num
/-- Unit-step resolvent residual `y - J_A(y)`. -/
noncomputable def proxResidual (A : H → Set H) (y : H) : H := y - MonotoneOperator.resolvent A 1 y
theorem proxResidual_def (A : H → Set H) :
    proxResidual A = fun y ↦ y - MonotoneOperator.resolvent A 1 y := rfl
@[simp, grind =] theorem proxResidual_apply (A : H → Set H) (y : H) :
    proxResidual A y = y - MonotoneOperator.resolvent A 1 y := rfl
theorem proxResidual_eq_yosidaApprox_one (A : H → Set H) (y : H) :
    proxResidual A y = MonotoneOperator.yosidaApprox A 1 y := by
  simp [proxResidual_apply, MonotoneOperator.yosidaApprox_apply]
theorem cayleyOp_eq_resolvent_sub (A : H → Set H) (μ : ℝ) (y : H) : cayleyOp A μ y =
    MonotoneOperator.resolvent A 1 y - (1 / (1 + 2 * μ)) • proxResidual A y := by
  rw [cayleyOp_apply, proxResidual_apply, add_smul, one_smul, smul_sub]; abel
theorem sub_cayleyOp_eq (A : H → Set H) (μ : ℝ) (y : H) :
    y - cayleyOp A μ y = (1 + 1 / (1 + 2 * μ)) • proxResidual A y := by
  rw [cayleyOp_eq_resolvent_sub, proxResidual_apply, add_smul, one_smul]; abel
theorem sub_cayleyOp_zero (A : H → Set H) (y : H) :
    y - cayleyOp A 0 y = (2 : ℝ) • proxResidual A y := by
  rw [sub_cayleyOp_eq, show (1 + 1 / (1 + 2 * (0 : ℝ))) = 2 by norm_num]
theorem proxResidual_eq_smul_sub_cayleyOp (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ) (y : H) :
    proxResidual A y = ((1 + 2 * μ) / (2 + 2 * μ)) • (y - cayleyOp A μ y) := by
  have hγ : 0 < 1 + 2 * μ := by linarith
  have hγ1 : 0 < 2 + 2 * μ := by linarith
  rw [sub_cayleyOp_eq, smul_smul]
  have hc : (1 + 2 * μ) / (2 + 2 * μ) * (1 + 1 / (1 + 2 * μ)) = 1 := by
    have h1 := hγ.ne'; have h2 := hγ1.ne'; field_simp; ring
  rw [hc, one_smul]
theorem cayleyOp_eq_self_iff_resolvent_eq_self {A : H → Set H} {μ : ℝ} (hμ : 0 ≤ μ) {y : H} :
    cayleyOp A μ y = y ↔ MonotoneOperator.resolvent A 1 y = y := by
  have hγ : 0 < 1 + 2 * μ := by linarith
  have hc : 1 + 1 / (1 + 2 * μ) ≠ 0 := by positivity
  rw [← sub_eq_zero, show cayleyOp A μ y - y = -(y - cayleyOp A μ y) by abel, neg_eq_zero,
    sub_cayleyOp_eq, proxResidual_apply, smul_eq_zero, or_iff_right hc, sub_eq_zero, eq_comm]
end CayleyAlgebra

section CayleyNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_sq_sub_cayleyOp_zero (A : H → Set H) (y : H) :
    ‖y - cayleyOp A 0 y‖ ^ 2 = 4 * ‖proxResidual A y‖ ^ 2 := by
  rw [sub_cayleyOp_zero, norm_smul, Real.norm_ofNat, mul_pow]; norm_num

/-- Exact pairwise algebraic identity linking $\mu$-strong monotonicity with the
`(1 + 2μ)⁻¹`-contraction difference for `cayleyOp A μ`. -/
theorem cayleyOp_contraction_identity (A : H → Set H) {μ : ℝ} (hγ : 1 + 2 * μ ≠ 0) (y₁ y₂ : H) :
    (4 * (1 + μ) / (1 + 2 * μ) ^ 2) * (⟪proxResidual A y₁ - proxResidual A y₂,
      MonotoneOperator.resolvent A 1 y₁ - MonotoneOperator.resolvent A 1 y₂⟫_ℝ -
        μ * ‖MonotoneOperator.resolvent A 1 y₁ - MonotoneOperator.resolvent A 1 y₂‖ ^ 2) =
      (1 / (1 + 2 * μ) ^ 2) * ‖y₁ - y₂‖ ^ 2 - ‖cayleyOp A μ y₁ - cayleyOp A μ y₂‖ ^ 2 := by
  set x₁ := MonotoneOperator.resolvent A 1 y₁; set x₂ := MonotoneOperator.resolvent A 1 y₂
  set g₁ := proxResidual A y₁; set g₂ := proxResidual A y₂; set γ := 1 + 2 * μ
  have hy_eq : y₁ - y₂ = (x₁ - x₂) + (g₁ - g₂) := by
    simp only [x₁, x₂, g₁, g₂, proxResidual_apply]; abel
  have hT_eq : cayleyOp A μ y₁ - cayleyOp A μ y₂ = (x₁ - x₂) - (1 / γ) • (g₁ - g₂) := by
    rw [cayleyOp_eq_resolvent_sub, cayleyOp_eq_resolvent_sub, smul_sub]
    simp only [x₁, x₂, g₁, g₂, γ]; abel
  have hny : ‖y₁ - y₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + 2 * ⟪g₁ - g₂, x₁ - x₂⟫_ℝ + ‖g₁ - g₂‖ ^ 2 := by
    rw [hy_eq, norm_add_sq_real, real_inner_comm (x₁ - x₂) (g₁ - g₂)]
  have hnT : ‖cayleyOp A μ y₁ - cayleyOp A μ y₂‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 - (2 / γ) * ⟪g₁ - g₂, x₁ - x₂⟫_ℝ + (1 / γ) ^ 2 * ‖g₁ - g₂‖ ^ 2 := by
    rw [hT_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_comm (x₁ - x₂) (g₁ - g₂)]; ring
  rw [hny, hnT]
  change (4 * (1 + μ) / γ ^ 2) * (⟪g₁ - g₂, x₁ - x₂⟫_ℝ - μ * ‖x₁ - x₂‖ ^ 2) = _
  field_simp [hγ]; ring

theorem stronglyMonotone_ineq_iff_cayleyOp_contraction_ineq (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ)
    (y₁ y₂ : H) :
    0 ≤ ⟪proxResidual A y₁ - proxResidual A y₂,
        MonotoneOperator.resolvent A 1 y₁ - MonotoneOperator.resolvent A 1 y₂⟫_ℝ -
      μ * ‖MonotoneOperator.resolvent A 1 y₁ - MonotoneOperator.resolvent A 1 y₂‖ ^ 2 ↔
    0 ≤ (1 / (1 + 2 * μ) ^ 2) * ‖y₁ - y₂‖ ^ 2 - ‖cayleyOp A μ y₁ - cayleyOp A μ y₂‖ ^ 2 := by
  have hγpos : 0 < 1 + 2 * μ := by linarith
  have hfac : 0 < 4 * (1 + μ) / (1 + 2 * μ) ^ 2 := by positivity
  rw [← cayleyOp_contraction_identity A hγpos.ne' y₁ y₂]
  exact ⟨fun h ↦ mul_nonneg hfac.le h, fun h ↦ nonneg_of_mul_nonneg_right h hfac⟩

section HilbertResolventProps

variable [CompleteSpace H]

theorem proxResidual_mem {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A) (y : H) :
    proxResidual A y ∈ A (MonotoneOperator.resolvent A 1 y) := by
  simpa [proxResidual_apply] using hA.sub_resolvent_mem zero_lt_one y
theorem cayleyOp_eq_self_iff_mem_zeroSet {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {μ : ℝ} (hμ : 0 ≤ μ) {y : H} :
    cayleyOp A μ y = y ↔ y ∈ MonotoneOperator.zeroSet A :=
  (cayleyOp_eq_self_iff_resolvent_eq_self hμ).trans (hA.isFixedPt_resolvent_iff zero_lt_one)
theorem proxResidual_eq_zero_of_mem_zeroSet {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xStar : H}
    (hxStar : xStar ∈ MonotoneOperator.zeroSet A) : proxResidual A xStar = 0 := by
  rw [proxResidual_apply, (hA.isFixedPt_resolvent_iff zero_lt_one).mpr hxStar, sub_self]
theorem stronglyMonotone_zero_ineq_iff_cayleyOp_contraction_ineq {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {μ : ℝ} (hμ : 0 ≤ μ)
    (y : H) {xStar : H} (hxStar : xStar ∈ MonotoneOperator.zeroSet A) :
    0 ≤ ⟪proxResidual A y, MonotoneOperator.resolvent A 1 y - xStar⟫_ℝ -
        μ * ‖MonotoneOperator.resolvent A 1 y - xStar‖ ^ 2 ↔
      0 ≤ (1 / (1 + 2 * μ) ^ 2) * ‖y - xStar‖ ^ 2 - ‖cayleyOp A μ y - xStar‖ ^ 2 := by
  have hx := (hA.isFixedPt_resolvent_iff zero_lt_one).mpr hxStar
  have hg := proxResidual_eq_zero_of_mem_zeroSet hA hxStar
  have hT := (cayleyOp_eq_self_iff_mem_zeroSet hA hμ).mpr hxStar
  have h := stronglyMonotone_ineq_iff_cayleyOp_contraction_ineq A hμ y xStar
  rwa [hx, hg, hT, sub_zero] at h

/-- If $A$ is maximally $\mu$-strongly monotone ($\mu \ge 0$), `cayleyOp A μ` is
`(1 + 2μ)⁻¹`-Lipschitz. -/
theorem norm_cayleyOp_sub_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : MonotoneOperator.IsSetStronglyMonotone μ A) (y₁ y₂ : H) :
    ‖cayleyOp A μ y₁ - cayleyOp A μ y₂‖ ≤ (1 / (1 + 2 * μ)) * ‖y₁ - y₂‖ := by
  have hineq := hstrong (proxResidual_mem hA y₁) (proxResidual_mem hA y₂)
  rw [real_inner_comm] at hineq
  have hcontr := (stronglyMonotone_ineq_iff_cayleyOp_contraction_ineq A hμ y₁ y₂).mp
    (sub_nonneg.mpr hineq)
  have hsq : ‖cayleyOp A μ y₁ - cayleyOp A μ y₂‖ ^ 2 ≤ ((1 / (1 + 2 * μ)) * ‖y₁ - y₂‖) ^ 2 := by
    rw [mul_pow, div_pow, one_pow]; linarith
  have hγpos : 0 < 1 + 2 * μ := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp hsq

theorem lipschitzWith_cayleyOp {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : MonotoneOperator.IsSetStronglyMonotone μ A) :
    LipschitzWith ⟨(1 + 2 * μ)⁻¹, inv_nonneg.mpr (by linarith)⟩ (cayleyOp A μ) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖cayleyOp A μ y₁ - cayleyOp A μ y₂‖ ≤ (1 + 2 * μ)⁻¹ * ‖y₁ - y₂‖
  simpa [one_div] using norm_cayleyOp_sub_le hA hμ hstrong y₁ y₂

theorem contractingWith_cayleyOp {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 < μ) (hstrong : MonotoneOperator.IsSetStronglyMonotone μ A) :
    ContractingWith ⟨(1 + 2 * μ)⁻¹, inv_nonneg.mpr (by linarith)⟩ (cayleyOp A μ) := by
  refine ⟨?_, lipschitzWith_cayleyOp hA hμ.le hstrong⟩
  exact_mod_cast inv_lt_one_of_one_lt₀ (by linarith)

/-- Set-valued operator `A(x) = {u | J(x + u) = x}` inverse to the $\mu$-Cayley transform of a
`(1 + 2μ)⁻¹`-contractive operator `T`, with candidate resolvent
`J(y) = ((1 + 2μ) / (2 + 2μ)) • T y + (1 / (2 + 2μ)) • y`. -/
noncomputable def cayleyInverseOp (T : H → H) (μ : ℝ) (x : H) : Set H :=
  {u | ((1 + 2 * μ) / (2 + 2 * μ)) • T (x + u) + (1 / (2 + 2 * μ)) • (x + u) = x}

/-- Converse equivalence (`sections/2_background.tex:86-99`): every `(1 + 2μ)⁻¹`-contractive
operator `T` on a real Hilbert space (`0 ≤ μ`) arises as `cayleyOp (cayleyInverseOp T μ) μ` for
the maximally $\mu$-strongly monotone operator `cayleyInverseOp T μ`, whose zero set coincides
with the fixed-point set of `T`. -/
theorem isMaximalMonotone_cayleyInverseOp {μ : ℝ} (hμ : 0 ≤ μ) {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ≤ (1 / (1 + 2 * μ)) * ‖x - y‖) :
    let A := cayleyInverseOp T μ
    MonotoneOperator.IsMaximalMonotone A ∧
      MonotoneOperator.IsSetStronglyMonotone μ A ∧
      (∀ y : H, MonotoneOperator.resolvent A 1 y =
        ((1 + 2 * μ) / (2 + 2 * μ)) • T y + (1 / (2 + 2 * μ)) • y) ∧
      cayleyOp A μ = T ∧
      (∀ x : H, Function.IsFixedPt T x ↔ x ∈ MonotoneOperator.zeroSet A) := by
  intro A
  set γ : ℝ := 1 + 2 * μ
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : 0 < 2 + 2 * μ := by linarith
  set J : H → H := fun y ↦ (γ / (2 + 2 * μ)) • T y + (1 / (2 + 2 * μ)) • y
  have hTJ : ∀ y : H, (1 + 1 / γ) • J y - (1 / γ) • y = T y := fun y ↦ by
    dsimp only [J]
    rw [smul_add, smul_smul, smul_smul]
    have hc1 : (1 + 1 / γ) * (γ / (2 + 2 * μ)) = 1 := by
      dsimp [γ]; have := hγ.ne'; have := hγ1.ne'; field_simp; ring
    have hc2 : (1 + 1 / γ) * (1 / (2 + 2 * μ)) = 1 / γ := by
      dsimp [γ]; have := hγ.ne'; have := hγ1.ne'; field_simp; ring
    rw [hc1, hc2, one_smul, add_sub_cancel_right]
  have hstrong : MonotoneOperator.IsSetStronglyMonotone μ A := fun {x₁ x₂ u₁ u₂} hu₁ hu₂ ↦ by
    set y₁ := x₁ + u₁; set y₂ := x₂ + u₂
    have hx₁ : J y₁ = x₁ := hu₁; have hx₂ : J y₂ = x₂ := hu₂
    have hy_eq : y₁ - y₂ = (x₁ - x₂) + (u₁ - u₂) := by dsimp [y₁, y₂]; abel
    have hT_eq : T y₁ - T y₂ = (x₁ - x₂) - (1 / γ) • (u₁ - u₂) := by
      rw [← hTJ y₁, ← hTJ y₂, hx₁, hx₂]
      calc (1 + 1 / γ) • x₁ - (1 / γ) • y₁ - ((1 + 1 / γ) • x₂ - (1 / γ) • y₂)
          = (x₁ - x₂) - (1 / γ) • ((y₁ - x₁) - (y₂ - x₂)) := by module
        _ = (x₁ - x₂) - (1 / γ) • (u₁ - u₂) := by dsimp [y₁, y₂]; simp
    have hny : ‖y₁ - y₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + 2 * ⟪u₁ - u₂, x₁ - x₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2 := by
      rw [hy_eq, norm_add_sq_real, real_inner_comm (x₁ - x₂) (u₁ - u₂)]
    have hnT : ‖T y₁ - T y₂‖ ^ 2 =
        ‖x₁ - x₂‖ ^ 2 - (2 / γ) * ⟪u₁ - u₂, x₁ - x₂⟫_ℝ + (1 / γ) ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
      rw [hT_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, real_inner_comm (x₁ - x₂) (u₁ - u₂)]; ring
    have hid : (4 * (1 + μ) / γ ^ 2) * (⟪u₁ - u₂, x₁ - x₂⟫_ℝ - μ * ‖x₁ - x₂‖ ^ 2) =
        (1 / γ ^ 2) * ‖y₁ - y₂‖ ^ 2 - ‖T y₁ - T y₂‖ ^ 2 := by
      rw [hny, hnT]; dsimp [γ]; have := hγ.ne'; field_simp; ring
    have hsq : ‖T y₁ - T y₂‖ ^ 2 ≤ (1 / γ ^ 2) * ‖y₁ - y₂‖ ^ 2 := by
      have hlip := hT y₁ y₂
      have hmul := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mpr hlip
      simpa only [γ, mul_pow, div_pow, one_pow] using hmul
    have hfac : 0 < 4 * (1 + μ) / γ ^ 2 := by positivity
    have hnonneg : 0 ≤ ⟪u₁ - u₂, x₁ - x₂⟫_ℝ - μ * ‖x₁ - x₂‖ ^ 2 :=
      nonneg_of_mul_nonneg_right (by linarith) hfac
    rw [real_inner_comm]; linarith
  have hmono : MonotoneOperator.IsSetMonotone A := fun x₁ x₂ u₁ u₂ hu₁ hu₂ ↦
    le_trans (mul_nonneg hμ (sq_nonneg _)) (hstrong hu₁ hu₂)
  have hmax : MonotoneOperator.IsMaximalMonotone A :=
    hmono.isMaximalMonotone_of_surjective_id_add fun y ↦
      ⟨J y, by change J (J y + (y - J y)) = J y; rw [add_sub_cancel]⟩
  have hres : ∀ y : H, MonotoneOperator.resolvent A 1 y = J y := fun y ↦ by
    symm; rw [hmax.eq_resolvent_iff_mem zero_lt_one, inv_one, one_smul]
    change J (J y + (y - J y)) = J y; rw [add_sub_cancel]
  have hcay : cayleyOp A μ = T := funext fun y ↦ by
    rw [cayleyOp_apply, hres y]; exact hTJ y
  have hfix : ∀ x : H, Function.IsFixedPt T x ↔ x ∈ MonotoneOperator.zeroSet A := fun x ↦ by
    rw [Function.IsFixedPt, ← hcay]; exact cayleyOp_eq_self_iff_mem_zeroSet hmax hμ
  exact ⟨hmax, hstrong, hres, hcay, hfix⟩

end HilbertResolventProps

end CayleyNorm

end CayleyAndContraction

section MonotonePEP

/-- Symmetric PEP matrix `Sym((g_i - g_j)(x_i - x_j)ᵀ) - μ (x_i - x_j)(x_i - x_j)ᵀ`. -/
noncomputable def monotoneMat {m : ℕ} (μ : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  symMatrix (Matrix.vecMulVec (gVecᵢ - gVecⱼ) (xVecᵢ - xVecⱼ)) -
    μ • Matrix.vecMulVec (xVecᵢ - xVecⱼ) (xVecᵢ - xVecⱼ)
theorem monotoneMat_def {m : ℕ} (μ : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    monotoneMat μ xVecᵢ xVecⱼ gVecᵢ gVecⱼ =
      symMatrix (Matrix.vecMulVec (gVecᵢ - gVecⱼ) (xVecᵢ - xVecⱼ)) -
        μ • Matrix.vecMulVec (xVecᵢ - xVecⱼ) (xVecᵢ - xVecⱼ) := rfl
theorem isSymm_monotoneMat {m : ℕ} (μ : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    (monotoneMat μ xVecᵢ xVecⱼ gVecᵢ gVecⱼ).IsSymm :=
  (isSymm_symMatrix _).sub ((isSymm_vecMulVec_self _).smul _)
@[simp, grind =] theorem monotoneMat_zero {m : ℕ} (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    monotoneMat 0 xVecᵢ xVecⱼ gVecᵢ gVecⱼ =
      symMatrix (Matrix.vecMulVec (gVecᵢ - gVecⱼ) (xVecᵢ - xVecⱼ)) := by simp [monotoneMat_def]

theorem trace_gram_mul_monotoneMat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (P : Fin m → H) (μ : ℝ)
    (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    (Matrix.gram ℝ P * monotoneMat μ xVecᵢ xVecⱼ gVecᵢ gVecⱼ).trace =
      ⟪evalCols P gVecᵢ - evalCols P gVecⱼ, evalCols P xVecᵢ - evalCols P xVecⱼ⟫_ℝ -
        μ * ‖evalCols P xVecᵢ - evalCols P xVecⱼ‖ ^ 2 := by
  rw [monotoneMat_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    trace_gram_mul_symMatrix_vecMulVec, trace_gram_mul_vecMulVec_self, evalCols_sub,
    evalCols_sub, smul_eq_mul]

theorem trace_gram_mul_monotoneMat_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (P : Fin m → H) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    (Matrix.gram ℝ P * monotoneMat 0 xVecᵢ xVecⱼ gVecᵢ gVecⱼ).trace =
      ⟪evalCols P gVecᵢ - evalCols P gVecⱼ, evalCols P xVecᵢ - evalCols P xVecⱼ⟫_ℝ := by
  rw [trace_gram_mul_monotoneMat]; simp

/-- PEP-to-trace identity for proximal $\mu$-strongly monotone inclusions. -/
theorem pepMonotoneProximal_eq_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι ιJ : Type*} {m : ℕ} (P : Fin m → H) (μ ν : ℝ) (I_pairs : Finset (ι × ι)) (J_sos : Finset ιJ)
    (xVec gVec : ι → Fin m → ℝ) (qNVec x₀Vec xStarVec : Fin m → ℝ)
    (lam : ι → ι → ℝ) (alpha : ιJ → ℝ) (sVec : ιJ → Fin m → ℝ) :
    (‖evalCols P qNVec‖ ^ 2 - ν * ‖evalCols P x₀Vec - evalCols P xStarVec‖ ^ 2 =
      -(∑ p ∈ I_pairs, lam p.1 p.2 * (⟪evalCols P (gVec p.1) - evalCols P (gVec p.2),
        evalCols P (xVec p.1) - evalCols P (xVec p.2)⟫_ℝ -
          μ * ‖evalCols P (xVec p.1) - evalCols P (xVec p.2)‖ ^ 2)) -
        ∑ ℓ ∈ J_sos, alpha ℓ * ‖evalCols P (sVec ℓ)‖ ^ 2) ↔
    ((Matrix.gram ℝ P * Matrix.vecMulVec qNVec qNVec).trace - ν *
        (Matrix.gram ℝ P * Matrix.vecMulVec (x₀Vec - xStarVec) (x₀Vec - xStarVec)).trace =
      -(∑ p ∈ I_pairs, lam p.1 p.2 *
          (Matrix.gram ℝ P * monotoneMat μ (xVec p.1) (xVec p.2) (gVec p.1) (gVec p.2)).trace) -
        ∑ ℓ ∈ J_sos, alpha ℓ *
          (Matrix.gram ℝ P * Matrix.vecMulVec (sVec ℓ) (sVec ℓ)).trace) := by
  simp only [trace_gram_mul_vecMulVec_self, evalCols_sub, trace_gram_mul_monotoneMat]

end MonotonePEP

end ProximalMonotoneInclusion

/-! ### Section 4: Partial-Sum Lyapunov Functions, Factorization, Admissibility & Completion -/

section LyapunovTheory

section PartialSumLyapunov

variable {ι₁ ι₂ : Type*}

/-- Partial-sum Lyapunov value `-(∑ a ∈ I, lam a * ineq a) - (∑ b ∈ J, alpha b * sos b)`. -/
def partialSumLyapunov (I : Finset ι₁) (J : Finset ι₂)
    (lam : ι₁ → ℝ) (ineq : ι₁ → ℝ) (alpha : ι₂ → ℝ) (sos : ι₂ → ℝ) : ℝ :=
  -(∑ a ∈ I, lam a * ineq a) - ∑ b ∈ J, alpha b * sos b
theorem partialSumLyapunov_def (I : Finset ι₁) (J : Finset ι₂)
    (lam : ι₁ → ℝ) (ineq : ι₁ → ℝ) (alpha : ι₂ → ℝ) (sos : ι₂ → ℝ) :
    partialSumLyapunov I J lam ineq alpha sos =
      -(∑ a ∈ I, lam a * ineq a) - ∑ b ∈ J, alpha b * sos b := rfl
@[simp, grind =] theorem partialSumLyapunov_empty (lam : ι₁ → ℝ) (ineq : ι₁ → ℝ)
    (alpha : ι₂ → ℝ) (sos : ι₂ → ℝ) :
    partialSumLyapunov (∅ : Finset ι₁) (∅ : Finset ι₂) lam ineq alpha sos = 0 := by
  simp [partialSumLyapunov_def]
theorem partialSumLyapunov_nonpos {I : Finset ι₁} {J : Finset ι₂}
    {lam : ι₁ → ℝ} {ineq : ι₁ → ℝ} {alpha : ι₂ → ℝ} {sos : ι₂ → ℝ}
    (hlam : ∀ a ∈ I, 0 ≤ lam a) (hineq : ∀ a ∈ I, 0 ≤ ineq a)
    (halpha : ∀ b ∈ J, 0 ≤ alpha b) (hsos : ∀ b ∈ J, 0 ≤ sos b) :
    partialSumLyapunov I J lam ineq alpha sos ≤ 0 := by
  rw [partialSumLyapunov_def]
  have h1 := Finset.sum_nonneg fun a ha ↦ mul_nonneg (hlam a ha) (hineq a ha)
  have h2 := Finset.sum_nonneg fun b hb ↦ mul_nonneg (halpha b hb) (hsos b hb); linarith
theorem partialSumLyapunov_sub_of_subset [DecidableEq ι₁] [DecidableEq ι₂]
    {I₁ I₂ : Finset ι₁} {J₁ J₂ : Finset ι₂} (hI : I₁ ⊆ I₂) (hJ : J₁ ⊆ J₂)
    (lam : ι₁ → ℝ) (ineq : ι₁ → ℝ) (alpha : ι₂ → ℝ) (sos : ι₂ → ℝ) :
    partialSumLyapunov I₁ J₁ lam ineq alpha sos - partialSumLyapunov I₂ J₂ lam ineq alpha sos =
      (∑ a ∈ I₂ \ I₁, lam a * ineq a) + ∑ b ∈ J₂ \ J₁, alpha b * sos b := by
  rw [partialSumLyapunov_def, partialSumLyapunov_def]
  have hs1 := Finset.sum_sdiff hI (f := fun a ↦ lam a * ineq a)
  have hs2 := Finset.sum_sdiff hJ (f := fun b ↦ alpha b * sos b); linarith
theorem partialSumLyapunov_antitone [DecidableEq ι₁] [DecidableEq ι₂]
    {I₁ I₂ : Finset ι₁} {J₁ J₂ : Finset ι₂} (hI : I₁ ⊆ I₂) (hJ : J₁ ⊆ J₂)
    {lam : ι₁ → ℝ} {ineq : ι₁ → ℝ} {alpha : ι₂ → ℝ} {sos : ι₂ → ℝ}
    (hlam : ∀ a ∈ I₂ \ I₁, 0 ≤ lam a) (hineq : ∀ a ∈ I₂ \ I₁, 0 ≤ ineq a)
    (halpha : ∀ b ∈ J₂ \ J₁, 0 ≤ alpha b) (hsos : ∀ b ∈ J₂ \ J₁, 0 ≤ sos b) :
    partialSumLyapunov I₂ J₂ lam ineq alpha sos ≤ partialSumLyapunov I₁ J₁ lam ineq alpha sos := by
  have hsub := partialSumLyapunov_sub_of_subset hI hJ lam ineq alpha sos
  have h1 := Finset.sum_nonneg fun a ha ↦ mul_nonneg (hlam a ha) (hineq a ha)
  have h2 := Finset.sum_nonneg fun b hb ↦ mul_nonneg (halpha b hb) (hsos b hb); linarith

/-- Terminal PEP-to-rate implication from `partialSumLyapunov` nesting. -/
theorem terminal_rate_of_partialSumLyapunov
    {I_last I_all : Finset ι₁} {J_last J_all : Finset ι₂}
    (hI : I_last ⊆ I_all) (hJ : J_last ⊆ J_all)
    {lam : ι₁ → ℝ} {ineq : ι₁ → ℝ} {alpha : ι₂ → ℝ} {sos : ι₂ → ℝ} {perf ν init : ℝ}
    (hpep : perf - ν * init = partialSumLyapunov I_all J_all lam ineq alpha sos)
    (hlam : ∀ a ∈ I_all, 0 ≤ lam a) (hineq : ∀ a ∈ I_all, 0 ≤ ineq a)
    (halpha : ∀ b ∈ J_all, 0 ≤ alpha b) (hsos : ∀ b ∈ J_all, 0 ≤ sos b) :
    perf - ν * init ≤ partialSumLyapunov I_last J_last lam ineq alpha sos ∧
      partialSumLyapunov I_last J_last lam ineq alpha sos ≤ 0 ∧ perf ≤ ν * init := by
  classical
  have hle : perf - ν * init ≤ partialSumLyapunov I_last J_last lam ineq alpha sos := by
    rw [hpep]; exact partialSumLyapunov_antitone hI hJ
      (fun a ha ↦ hlam a (Finset.sdiff_subset ha)) (fun a ha ↦ hineq a (Finset.sdiff_subset ha))
      (fun b hb ↦ halpha b (Finset.sdiff_subset hb)) (fun b hb ↦ hsos b (Finset.sdiff_subset hb))
  have hnonpos := partialSumLyapunov_nonpos (fun a ha ↦ hlam a (hI ha))
    (fun a ha ↦ hineq a (hI ha)) (fun b hb ↦ halpha b (hJ hb)) (fun b hb ↦ hsos b (hJ hb))
  exact ⟨hle, hnonpos, by linarith⟩

/-- Symmetric PEP matrix `-(∑ a ∈ I, lam a • M a) - (∑ b ∈ J, alpha b • S b)`. -/
def lyapunovMat {m : ℕ} (I : Finset ι₁) (J : Finset ι₂) (lam : ι₁ → ℝ)
    (M : ι₁ → Matrix (Fin m) (Fin m) ℝ) (alpha : ι₂ → ℝ) (S : ι₂ → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := -(∑ a ∈ I, lam a • M a) - ∑ b ∈ J, alpha b • S b
theorem lyapunovMat_def {m : ℕ} (I : Finset ι₁) (J : Finset ι₂) (lam : ι₁ → ℝ)
    (M : ι₁ → Matrix (Fin m) (Fin m) ℝ) (alpha : ι₂ → ℝ) (S : ι₂ → Matrix (Fin m) (Fin m) ℝ) :
    lyapunovMat I J lam M alpha S = -(∑ a ∈ I, lam a • M a) - ∑ b ∈ J, alpha b • S b := rfl
theorem isSymm_lyapunovMat {m : ℕ} (I : Finset ι₁) (J : Finset ι₂) (lam : ι₁ → ℝ)
    {M : ι₁ → Matrix (Fin m) (Fin m) ℝ} (alpha : ι₂ → ℝ) {S : ι₂ → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ a ∈ I, (M a).IsSymm) (hS : ∀ b ∈ J, (S b).IsSymm) :
    (lyapunovMat I J lam M alpha S).IsSymm := by
  rw [lyapunovMat_def]; refine Matrix.IsSymm.sub (Matrix.IsSymm.neg ?_) ?_
  · rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [Matrix.transpose_smul, (hM a ha).eq]
  · rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [Matrix.transpose_smul, (hS b hb).eq]
theorem trace_gram_mul_lyapunovMat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (P : Fin m → H) (I : Finset ι₁) (J : Finset ι₂)
    (lam : ι₁ → ℝ) (M : ι₁ → Matrix (Fin m) (Fin m) ℝ)
    (alpha : ι₂ → ℝ) (S : ι₂ → Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.gram ℝ P * lyapunovMat I J lam M alpha S).trace =
      partialSumLyapunov I J lam (fun a ↦ (Matrix.gram ℝ P * M a).trace)
        alpha (fun b ↦ (Matrix.gram ℝ P * S b).trace) := by
  rw [lyapunovMat_def, partialSumLyapunov_def, Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_sub,
    Matrix.trace_neg, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end PartialSumLyapunov

section LinearAlgebraProposition

/-- Matrix `B ∈ ℝ^{n × r}` whose `p`-th column is `v p`. -/
def colMatrix {n r : ℕ} (v : Fin r → (Fin n → ℝ)) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i p ↦ v p i
theorem colMatrix_def {n r : ℕ} (v : Fin r → (Fin n → ℝ)) :
    colMatrix v = Matrix.of fun i p ↦ v p i := rfl
@[simp, grind =] theorem colMatrix_apply {n r : ℕ} (v : Fin r → (Fin n → ℝ))
    (i : Fin n) (p : Fin r) : colMatrix v i p = v p i := rfl
@[simp, grind =] theorem colMatrix_col {n r : ℕ} (v : Fin r → (Fin n → ℝ)) (p : Fin r) :
    (colMatrix v).col p = v p := rfl
theorem colMatrix_mulVec {n r : ℕ} (v : Fin r → (Fin n → ℝ)) (c : Fin r → ℝ) :
    colMatrix v *ᵥ c = ∑ p, c p • v p := by ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
theorem range_mulVecLin_colMatrix {n r : ℕ} (v : Fin r → (Fin n → ℝ)) :
    LinearMap.range (colMatrix v).mulVecLin = Submodule.span ℝ (Set.range v) := by
  rw [Matrix.range_mulVecLin]; rfl
theorem mulVec_injective_colMatrix {n r : ℕ} {v : Fin r → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) : Function.Injective (colMatrix v).mulVec := by
  intro c₁ c₂ h; apply sub_eq_zero.mp
  have hsub : colMatrix v *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  rw [colMatrix_mulVec] at hsub
  exact funext ((Fintype.linearIndependent_iff.mp hv) (c₁ - c₂) hsub)
private lemma isSymm_transpose_mul_self_rect {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℝ) :
    (Bᵀ * B).IsSymm := by ext p q; simp [Matrix.mul_apply, mul_comm]
theorem posDef_transpose_colMatrix_mul_self {n r : ℕ} {v : Fin r → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) : ((colMatrix v)ᵀ * colMatrix v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_transpose_mul_self_rect (colMatrix v)))
    fun x hx ↦ ?_
  have hne : colMatrix v *ᵥ x ≠ 0 := fun h0 ↦
    hx (mulVec_injective_colMatrix hv (h0.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hdot : star x ⬝ᵥ (((colMatrix v)ᵀ * colMatrix v) *ᵥ x) =
      (colMatrix v *ᵥ x) ⬝ᵥ (colMatrix v *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hle : (colMatrix v *ᵥ x) i ^ 2 ≤
      ∑ j : Fin n, (colMatrix v *ᵥ x) j * (colMatrix v *ᵥ x) j := by
    simpa [sq] using Finset.single_le_sum (f := fun j ↦ (colMatrix v *ᵥ x) j * (colMatrix v *ᵥ x) j)
      (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  rw [hdot]; exact lt_of_lt_of_le (sq_pos_iff.mpr hi) hle
theorem isUnit_transpose_colMatrix_mul_self {n r : ℕ} {v : Fin r → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) : IsUnit ((colMatrix v)ᵀ * colMatrix v) :=
  (posDef_transpose_colMatrix_mul_self hv).isUnit

/-- Coefficient matrix `A = (Bᵀ B)⁻¹ Bᵀ V B (Bᵀ B)⁻¹` where `B = colMatrix v`. -/
noncomputable def lyapunovCoeffMatrix {n r : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin r → (Fin n → ℝ)) : Matrix (Fin r) (Fin r) ℝ :=
  let B := colMatrix v; (Bᵀ * B)⁻¹ * Bᵀ * V * B * (Bᵀ * B)⁻¹
theorem lyapunovCoeffMatrix_def {n r : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin r → (Fin n → ℝ)) : lyapunovCoeffMatrix V v =
      ((colMatrix v)ᵀ * colMatrix v)⁻¹ * (colMatrix v)ᵀ * V * colMatrix v *
        ((colMatrix v)ᵀ * colMatrix v)⁻¹ := rfl
theorem isSymm_lyapunovCoeffMatrix {n r : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsSymm)
    (v : Fin r → (Fin n → ℝ)) : (lyapunovCoeffMatrix V v).IsSymm := by
  have hGinv : ((colMatrix v)ᵀ * colMatrix v)⁻¹.IsSymm :=
    (isSymm_transpose_mul_self_rect (colMatrix v)).inv
  rw [lyapunovCoeffMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hV.eq, hGinv.eq,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Symmetric matrix decomposition `V = colMatrix v * lyapunovCoeffMatrix V v * (colMatrix v)ᵀ`. -/
theorem eq_colMatrix_mul_lyapunovCoeffMatrix_mul_transpose {n r : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsSymm) {v : Fin r → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v)
    (hsub : LinearMap.range V.mulVecLin ≤ Submodule.span ℝ (Set.range v)) :
    V = colMatrix v * lyapunovCoeffMatrix V v * (colMatrix v)ᵀ := by
  let B := colMatrix v; let G := Bᵀ * B
  have hG_det : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_transpose_colMatrix_mul_self hv)
  have hG_inv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_det
  let P_proj : Matrix (Fin n) (Fin n) ℝ := B * G⁻¹ * Bᵀ
  have hPB : P_proj * B = B := by
    calc P_proj * B = B * (G⁻¹ * (Bᵀ * B)) := by
          dsimp only [P_proj]; rw [Matrix.mul_assoc, Matrix.mul_assoc]
      _ = B * (1 : Matrix (Fin r) (Fin r) ℝ) := by rw [show Bᵀ * B = G from rfl, hG_inv_mul]
      _ = B := Matrix.mul_one B
  have hPV : P_proj * V = V := by
    ext i j
    have hj_mem : V.col j ∈ LinearMap.range B.mulVecLin := by
      rw [range_mulVecLin_colMatrix]
      exact hsub ⟨Pi.single j 1, by ext k; simp [Matrix.mulVec_single]⟩
    obtain ⟨c, hc⟩ := hj_mem; change B *ᵥ c = V.col j at hc
    have hmul : P_proj *ᵥ V.col j = V.col j := by rw [← hc, Matrix.mulVec_mulVec, hPB]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using congr_fun hmul i
  have hP_symm : P_proj.IsSymm := by
    have hGinv : G⁻¹.IsSymm := (isSymm_transpose_mul_self_rect B).inv
    rw [Matrix.IsSymm]; dsimp only [P_proj]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGinv.eq,
      Matrix.mul_assoc]
  have hVP : V * P_proj = V := by
    calc V * P_proj = Vᵀ * P_projᵀ := by rw [hV.eq, hP_symm.eq]
      _ = (P_proj * V)ᵀ := (Matrix.transpose_mul P_proj V).symm
      _ = V := by rw [hPV, hV.eq]
  calc V = P_proj * V * P_proj := by rw [hPV, hVP]
    _ = B * lyapunovCoeffMatrix V v * Bᵀ := by
      dsimp only [P_proj, lyapunovCoeffMatrix, B, G]; simp only [Matrix.mul_assoc]
theorem lyapunovCoeffMatrix_unique {n r : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin r → (Fin n → ℝ)} (hv : LinearIndependent ℝ v) {A : Matrix (Fin r) (Fin r) ℝ}
    (hVA : V = colMatrix v * A * (colMatrix v)ᵀ) : A = lyapunovCoeffMatrix V v := by
  let B := colMatrix v; let G := Bᵀ * B
  have hG_det : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_transpose_colMatrix_mul_self hv)
  calc A = (G⁻¹ * G) * A * (G * G⁻¹) := by
        rw [Matrix.nonsing_inv_mul G hG_det, Matrix.mul_nonsing_inv G hG_det, Matrix.one_mul,
          Matrix.mul_one]
    _ = G⁻¹ * Bᵀ * (B * A * Bᵀ) * B * G⁻¹ := by dsimp only [G]; simp only [Matrix.mul_assoc]
    _ = lyapunovCoeffMatrix V v := by rw [← hVA]; rfl
theorem trace_gram_mul_colMatrix_mul_transpose {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n r : ℕ} (P : Fin n → H) (v : Fin r → (Fin n → ℝ))
    (A : Matrix (Fin r) (Fin r) ℝ) :
    (Matrix.gram ℝ P * (colMatrix v * A * (colMatrix v)ᵀ)).trace =
      ∑ p : Fin r, ∑ q : Fin r, A p q * ⟪evalCols P (v p), evalCols P (v q)⟫_ℝ := by
  let B := colMatrix v
  have hcyc : (Matrix.gram ℝ P * (B * A * Bᵀ)).trace = ((Bᵀ * Matrix.gram ℝ P * B) * A).trace := by
    calc (Matrix.gram ℝ P * (B * A * Bᵀ)).trace = (Matrix.gram ℝ P * (B * A) * Bᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Bᵀ * (Matrix.gram ℝ P * (B * A))).trace := Matrix.trace_mul_comm _ _
      _ = ((Bᵀ * Matrix.gram ℝ P * B) * A).trace := by simp only [Matrix.mul_assoc]
  have hentry : ∀ p q : Fin r,
      (Bᵀ * Matrix.gram ℝ P * B) p q = ⟪evalCols P (v p), evalCols P (v q)⟫_ℝ := fun p q ↦ by
    have hdot : (Bᵀ * Matrix.gram ℝ P * B) p q = v p ⬝ᵥ (Matrix.gram ℝ P *ᵥ v q) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, colMatrix_apply, dotProduct,
        Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, dotProduct_mulVec_gram]
  rw [hcyc, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, hentry]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [real_inner_comm (evalCols P (v q)) (evalCols P (v p)), mul_comm]

/-- Linear-algebraic representation of symmetric Lyapunov matrices via bases of `range V`. -/
theorem proposition_linearAlgebraOfLyapunov {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n r : ℕ} (P : Fin n → H) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.IsSymm) {v : Fin r → (Fin n → ℝ)} (hv_ind : LinearIndependent ℝ v)
    (hv_span : Submodule.span ℝ (Set.range v) = LinearMap.range V.mulVecLin) :
    r = V.rank ∧ (lyapunovCoeffMatrix V v).IsSymm ∧
      V = colMatrix v * lyapunovCoeffMatrix V v * (colMatrix v)ᵀ ∧
      (Matrix.gram ℝ P * V).trace = ∑ p : Fin r, ∑ q : Fin r,
        lyapunovCoeffMatrix V v p q * ⟪evalCols P (v p), evalCols P (v q)⟫_ℝ := by
  have hrank : r = V.rank := by
    rw [Matrix.rank, ← hv_span, finrank_span_eq_card hv_ind, Fintype.card_fin]
  have hdecomp := eq_colMatrix_mul_lyapunovCoeffMatrix_mul_transpose hV hv_ind hv_span.ge
  refine ⟨hrank, isSymm_lyapunovCoeffMatrix hV v, hdecomp, ?_⟩
  conv_lhs => rw [hdecomp]
  exact trace_gram_mul_colMatrix_mul_transpose P v (lyapunovCoeffMatrix V v)

private lemma basis_subtype_indep_and_span {n r : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (b : Module.Basis (Fin r) ℝ (LinearMap.range V.mulVecLin)) :
    LinearIndependent ℝ (fun p ↦ (b p : Fin n → ℝ)) ∧
      Submodule.span ℝ (Set.range fun p ↦ (b p : Fin n → ℝ)) = LinearMap.range V.mulVecLin := by
  refine ⟨b.linearIndependent.map' (LinearMap.range V.mulVecLin).subtype (Submodule.ker_subtype _),
    ?_⟩
  have hmap : Submodule.map (LinearMap.range V.mulVecLin).subtype (Submodule.span ℝ (Set.range b)) =
      Submodule.span ℝ (Set.range fun p ↦ (b p : Fin n → ℝ)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← hmap, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem proposition_linearAlgebraOfLyapunov_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n r : ℕ} (P : Fin n → H) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.IsSymm) (b : Module.Basis (Fin r) ℝ (LinearMap.range V.mulVecLin)) :
    let v : Fin r → (Fin n → ℝ) := fun p ↦ (b p : Fin n → ℝ)
    r = V.rank ∧ (lyapunovCoeffMatrix V v).IsSymm ∧
      V = colMatrix v * lyapunovCoeffMatrix V v * (colMatrix v)ᵀ ∧
      (Matrix.gram ℝ P * V).trace = ∑ p : Fin r, ∑ q : Fin r,
        lyapunovCoeffMatrix V v p q * ⟪evalCols P (v p), evalCols P (v q)⟫_ℝ := by
  obtain ⟨hi, hs⟩ := basis_subtype_indep_and_span b
  exact proposition_linearAlgebraOfLyapunov P hV hi hs
theorem exists_lyapunovDecomposition_rank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (P : Fin n → H) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.IsSymm) :
    ∃ (v : Fin V.rank → (Fin n → ℝ)) (A : Matrix (Fin V.rank) (Fin V.rank) ℝ),
      LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = LinearMap.range V.mulVecLin ∧
      A.IsSymm ∧ V = colMatrix v * A * (colMatrix v)ᵀ ∧ (Matrix.gram ℝ P * V).trace =
        ∑ p : Fin V.rank, ∑ q : Fin V.rank, A p q * ⟪evalCols P (v p), evalCols P (v q)⟫_ℝ := by
  let b := (Module.finBasis ℝ (LinearMap.range V.mulVecLin)).reindex (finCongr rfl)
  obtain ⟨hi, hs⟩ := basis_subtype_indep_and_span b
  obtain ⟨_, hsymm, hdecomp, hquad⟩ := proposition_linearAlgebraOfLyapunov P hV hi hs
  exact ⟨_, _, hi, hs, hsymm, hdecomp, hquad⟩
theorem lyapunov_partialSum_representation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι₁ ι₂ : Type*} {n r : ℕ} (P : Fin n → H)
    (I : Finset ι₁) (J : Finset ι₂) (lam : ι₁ → ℝ) (M : ι₁ → Matrix (Fin n) (Fin n) ℝ)
    (alpha : ι₂ → ℝ) (S : ι₂ → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ a ∈ I, (M a).IsSymm) (hS : ∀ b ∈ J, (S b).IsSymm)
    {v : Fin r → (Fin n → ℝ)} (hv_ind : LinearIndependent ℝ v)
    (hv_span : Submodule.span ℝ (Set.range v) =
      LinearMap.range (lyapunovMat I J lam M alpha S).mulVecLin) :
    let Vk_mat := lyapunovMat I J lam M alpha S
    let Vk_val := partialSumLyapunov I J lam (fun a ↦ (Matrix.gram ℝ P * M a).trace)
      alpha (fun b ↦ (Matrix.gram ℝ P * S b).trace)
    Vk_val = (Matrix.gram ℝ P * Vk_mat).trace ∧ r = Vk_mat.rank ∧
      (lyapunovCoeffMatrix Vk_mat v).IsSymm ∧
      Vk_mat = colMatrix v * lyapunovCoeffMatrix Vk_mat v * (colMatrix v)ᵀ ∧
      Vk_val = ∑ p : Fin r, ∑ q : Fin r,
        lyapunovCoeffMatrix Vk_mat v p q * ⟪evalCols P (v p), evalCols P (v q)⟫_ℝ := by
  intro Vk_mat Vk_val
  have htrace := (trace_gram_mul_lyapunovMat P I J lam M alpha S).symm
  obtain ⟨hrank, hsymm, hdecomp, hquad⟩ :=
    proposition_linearAlgebraOfLyapunov P (isSymm_lyapunovMat I J lam alpha hM hS) hv_ind hv_span
  exact ⟨htrace, hrank, hsymm, hdecomp, htrace.trans hquad⟩

end LinearAlgebraProposition

section AdmissibilityCriteria

/-- Candidate vector set `T ∪ {u - v | u, v ∈ T}`. -/
def candidateDiffSet {n : ℕ} (T : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  T ∪ {w | ∃ u ∈ T, ∃ v ∈ T, w = u - v}
theorem candidateDiffSet_def {n : ℕ} (T : Set (Fin n → ℝ)) :
    candidateDiffSet T = T ∪ {w | ∃ u ∈ T, ∃ v ∈ T, w = u - v} := rfl
@[simp, grind =] theorem mem_candidateDiffSet_iff {n : ℕ} {T : Set (Fin n → ℝ)} {w : Fin n → ℝ} :
    w ∈ candidateDiffSet T ↔ w ∈ T ∨ ∃ u ∈ T, ∃ v ∈ T, w = u - v := Iff.rfl

/-- Rank consistency and conciseness: constant rank `r ≤ 4` for `1 ≤ k` with `k + 2 ≤ N`. -/
def IsRankConsistentConcise {n : ℕ} (N r : ℕ) (V_mat : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  r ≤ 4 ∧ ∀ k : ℕ, 1 ≤ k → k + 2 ≤ N → (V_mat k).rank = r
theorem isRankConsistentConcise_def {n : ℕ} (N r : ℕ) (V_mat : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsRankConsistentConcise N r V_mat ↔
      r ≤ 4 ∧ ∀ k : ℕ, 1 ≤ k → k + 2 ≤ N → (V_mat k).rank = r := Iff.rfl

/-- Sufficiency of a nested index-set tower `I`, `J` over `0 ≤ k ≤ N - 1`. -/
def IsSufficientTower {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (N : ℕ) (I_all : Finset ι₁) (J_all : Finset ι₂) (I : ℕ → Finset ι₁) (J : ℕ → Finset ι₂) :
    Prop := 1 ≤ N ∧ (∀ k : ℕ, k + 1 ≤ N - 1 → I k ⊆ I (k + 1) ∧ J k ⊆ J (k + 1)) ∧
  I (N - 1) ⊆ I_all ∧ J (N - 1) ⊆ J_all ∧
  (I_all \ I (N - 1)).card ≤ 1 ∧ (J_all \ J (N - 1)).card ≤ 1
theorem isSufficientTower_def {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (N : ℕ) (I_all : Finset ι₁) (J_all : Finset ι₂) (I : ℕ → Finset ι₁) (J : ℕ → Finset ι₂) :
    IsSufficientTower N I_all J_all I J ↔
      1 ≤ N ∧ (∀ k : ℕ, k + 1 ≤ N - 1 → I k ⊆ I (k + 1) ∧ J k ⊆ J (k + 1)) ∧
        I (N - 1) ⊆ I_all ∧ J (N - 1) ⊆ J_all ∧
        (I_all \ I (N - 1)).card ≤ 1 ∧ (J_all \ J (N - 1)).card ≤ 1 := Iff.rfl

/-- Locality: for every `0 ≤ k ≤ N - 1`, `range (V_mat k)` has a basis inside `S_cand k`. -/
def IsLocallyBasisRepresentable {n : ℕ} (N : ℕ) (V_mat : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (S_cand : ℕ → Set (Fin n → ℝ)) : Prop :=
  ∀ k : ℕ, k ≤ N - 1 → ∃ v : Fin (V_mat k).rank → (Fin n → ℝ),
    (∀ p : Fin (V_mat k).rank, v p ∈ S_cand k) ∧ LinearIndependent ℝ v ∧
    Submodule.span ℝ (Set.range v) = LinearMap.range (V_mat k).mulVecLin
theorem isLocallyBasisRepresentable_def {n : ℕ} (N : ℕ) (V_mat : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (S_cand : ℕ → Set (Fin n → ℝ)) :
    IsLocallyBasisRepresentable N V_mat S_cand ↔
      ∀ k : ℕ, k ≤ N - 1 → ∃ v : Fin (V_mat k).rank → (Fin n → ℝ),
        (∀ p : Fin (V_mat k).rank, v p ∈ S_cand k) ∧ LinearIndependent ℝ v ∧
        Submodule.span ℝ (Set.range v) = LinearMap.range (V_mat k).mulVecLin := Iff.rfl

/-- Combined admissibility predicate for partial-sum Lyapunov matrices. -/
def IsAdmissibleLyapunov {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] {n : ℕ} (N r : ℕ)
    (I_all : Finset ι₁) (J_all : Finset ι₂) (I : ℕ → Finset ι₁) (J : ℕ → Finset ι₂)
    (V_mat : ℕ → Matrix (Fin n) (Fin n) ℝ) (T_local : ℕ → Set (Fin n → ℝ)) : Prop :=
  IsRankConsistentConcise N r V_mat ∧ IsSufficientTower N I_all J_all I J ∧
    IsLocallyBasisRepresentable N V_mat (fun k ↦ candidateDiffSet (T_local k))
theorem isAdmissibleLyapunov_iff {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] {n : ℕ}
    (N r : ℕ) (I_all : Finset ι₁) (J_all : Finset ι₂) (I : ℕ → Finset ι₁) (J : ℕ → Finset ι₂)
    (V_mat : ℕ → Matrix (Fin n) (Fin n) ℝ) (T_local : ℕ → Set (Fin n → ℝ)) :
    IsAdmissibleLyapunov N r I_all J_all I J V_mat T_local ↔
      IsRankConsistentConcise N r V_mat ∧ IsSufficientTower N I_all J_all I J ∧
        IsLocallyBasisRepresentable N V_mat (fun k ↦ candidateDiffSet (T_local k)) := Iff.rfl

theorem IsSufficientTower.subset_of_le {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {N : ℕ} {I_all : Finset ι₁} {J_all : Finset ι₂} {I : ℕ → Finset ι₁} {J : ℕ → Finset ι₂}
    (h : IsSufficientTower N I_all J_all I J) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ N - 1) :
    I k ⊆ I m ∧ J k ⊆ J m := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨Subset.rfl, Subset.rfl⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact ⟨Subset.rfl, Subset.rfl⟩
    · have ih' := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hm)
      have hstep := h.2.1 m hm; exact ⟨ih'.1.trans hstep.1, ih'.2.trans hstep.2⟩

end AdmissibilityCriteria

section SchurBasisCompletion

private lemma sign_sq_eq_one_of_ne_zero {c : ℝ} (hc : c ≠ 0) : (Real.sign c) ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero c hc with h | h <;> simp [h]
private lemma sign_mul_abs_eq {c : ℝ} : Real.sign c * |c| = c := by
  rcases lt_trichotomy c 0 with hn | rfl | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring

/-- Augmented block symmetric matrix `[B, u; uᵀ, c]` on `Fin m ⊕ Unit`. -/
def augmentedSymMat {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (c : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks B (Matrix.replicateCol Unit u) (Matrix.replicateRow Unit u)
    (Matrix.of fun _ _ ↦ c)
/-- Upper-triangular congruence factor `L` for Schur-complement basis completion. -/
noncomputable def schurFactMat {m : ℕ} (u : Fin m → ℝ) (c : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ)
    (Matrix.replicateCol Unit ((Real.sign c / Real.sqrt |c|) • u)) 0
    (Matrix.of fun _ _ ↦ Real.sqrt |c|)
/-- Diagonalized block matrix `diag(B - c⁻¹ u uᵀ, sign(c))` on `Fin m ⊕ Unit`. -/
noncomputable def schurDiagMat {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (c : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks (B - (1 / c) • Matrix.vecMulVec u u) 0 0 (Matrix.of fun _ _ ↦ Real.sign c)
/-- Completed basis vector `(sign(c) / √|c|) • (∑ i, u i • v i) + √|c| • w`. -/
noncomputable def completedBasisVec {m n : ℕ} (v : Fin m → (Fin n → ℝ)) (w : Fin n → ℝ)
    (u : Fin m → ℝ) (c : ℝ) : Fin n → ℝ :=
  (Real.sign c / Real.sqrt |c|) • (∑ i : Fin m, u i • v i) + Real.sqrt |c| • w
theorem completedBasisVec_def {m n : ℕ} (v : Fin m → (Fin n → ℝ)) (w : Fin n → ℝ)
    (u : Fin m → ℝ) (c : ℝ) : completedBasisVec v w u c =
      (Real.sign c / Real.sqrt |c|) • (∑ i : Fin m, u i • v i) + Real.sqrt |c| • w := rfl
/-- Column matrix indexed by `Fin m ⊕ Unit`. -/
def colMatrixSum {m n : ℕ} (v : Fin m ⊕ Unit → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin m ⊕ Unit) ℝ := Matrix.of fun i q ↦ v q i

theorem isSymm_augmentedSymMat {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (u : Fin m → ℝ) (c : ℝ) : (augmentedSymMat B u c).IsSymm :=
  Matrix.IsSymm.fromBlocks hB (by ext _ _; rfl) (by ext _ _; rfl)
theorem isSymm_schurDiagMat {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (u : Fin m → ℝ) (c : ℝ) : (schurDiagMat B u c).IsSymm :=
  Matrix.IsSymm.fromBlocks (hB.sub ((isSymm_vecMulVec_self u).smul _))
    (by ext _ _; rfl) (by ext _ _; rfl)
theorem isUnit_schurFactMat {m : ℕ} (u : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (schurFactMat u c) := by
  rw [schurFactMat, Matrix.isUnit_fromBlocks_zero₂₁]; refine ⟨isUnit_one, ?_⟩
  have hsqrt : Real.sqrt |c| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hc)).ne'
  exact Units.isUnit ⟨Matrix.of fun _ _ ↦ Real.sqrt |c|, Matrix.of fun _ _ ↦ (Real.sqrt |c|)⁻¹,
    by ext _ _; simp [Matrix.mul_apply, mul_inv_cancel₀ hsqrt],
    by ext _ _; simp [Matrix.mul_apply, inv_mul_cancel₀ hsqrt]⟩

/-- Exact block congruence factorization `augmentedSymMat B u c = L * D * Lᵀ` for `c ≠ 0`. -/
theorem augmentedSymMat_eq_schur_factorization {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    augmentedSymMat B u c = schurFactMat u c * schurDiagMat B u c * (schurFactMat u c)ᵀ := by
  have hs_pos : 0 < Real.sqrt |c| := Real.sqrt_pos.mpr (abs_pos.mpr hc)
  have hs_sq : (Real.sqrt |c|) ^ 2 = |c| := Real.sq_sqrt (abs_nonneg c)
  have hsign_sq : (Real.sign c) ^ 2 = 1 := sign_sq_eq_one_of_ne_zero hc
  have hsign_ne : Real.sign c ≠ 0 := fun h0 ↦ by simp [h0] at hsign_sq
  have hcoef₁ : (Real.sign c / Real.sqrt |c|) * Real.sign c * (Real.sign c / Real.sqrt |c|) =
      1 / c := by
    calc (Real.sign c / Real.sqrt |c|) * Real.sign c * (Real.sign c / Real.sqrt |c|)
        = ((Real.sign c) ^ 2 * Real.sign c) / (Real.sqrt |c|) ^ 2 := by ring
      _ = (Real.sign c * Real.sign c) / (Real.sign c * |c|) := by
          rw [hsign_sq, one_mul, hs_sq]; field_simp [hsign_ne]
      _ = 1 / c := by rw [← sq, hsign_sq, sign_mul_abs_eq]
  have hcoef₂ : (Real.sign c / Real.sqrt |c|) * Real.sign c * Real.sqrt |c| = 1 := by
    calc (Real.sign c / Real.sqrt |c|) * Real.sign c * Real.sqrt |c|
        = (Real.sign c) ^ 2 * (Real.sqrt |c| / Real.sqrt |c|) := by ring
      _ = 1 := by rw [hsign_sq, div_self hs_pos.ne', mul_one]
  have hcoef₃ : Real.sqrt |c| * Real.sign c * Real.sqrt |c| = c := by
    calc Real.sqrt |c| * Real.sign c * Real.sqrt |c| = Real.sign c * (Real.sqrt |c|) ^ 2 := by ring
      _ = c := by rw [hs_sq, sign_mul_abs_eq]
  rw [schurFactMat, schurDiagMat, augmentedSymMat, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  have htr12 : (Matrix.replicateCol Unit ((Real.sign c / Real.sqrt |c|) • u))ᵀ =
      Matrix.replicateRow Unit ((Real.sign c / Real.sqrt |c|) • u) := by ext _ _; rfl
  have htr22 : (Matrix.of fun (_ _ : Unit) ↦ Real.sqrt |c|)ᵀ =
      Matrix.of fun (_ _ : Unit) ↦ Real.sqrt |c| := by ext _ _; rfl
  rw [htr12, htr22]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Fintype.sum_unique, Pi.smul_apply, Matrix.of_apply]
    have ht : Real.sign c / Real.sqrt |c| * u i * Real.sign c *
        (Real.sign c / Real.sqrt |c| * u j) = 1 / c * (u i * u j) := by rw [← hcoef₁]; ring
    linarith
  · ext i _; simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Fintype.sum_unique]
    conv_lhs => rw [← one_mul (u i), ← hcoef₂]
    ring
  · ext _ j; simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Fintype.sum_unique]
    conv_lhs => rw [← one_mul (u j), ← hcoef₂]
    ring
  · ext _ _; simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique]; exact hcoef₃.symm
theorem colMatrixSum_mul_schurFactMat {m n : ℕ} (v : Fin m → (Fin n → ℝ)) (w : Fin n → ℝ)
    (u : Fin m → ℝ) (c : ℝ) :
    colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w)) * schurFactMat u c =
      colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ completedBasisVec v w u c)) := by
  ext i (j | ⟨⟩)
  · simp [colMatrixSum, schurFactMat, Matrix.mul_apply, Matrix.one_apply]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [colMatrixSum, schurFactMat, completedBasisVec, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
    rw [Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun x _ ↦ by ring
    · ring
/-- Basis completion congruence identity: `V₁ A_tilde V₁ᵀ = V₂ D V₂ᵀ`. -/
theorem schur_basis_completion_matrix_eq {m n : ℕ} (v : Fin m → (Fin n → ℝ)) (w : Fin n → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    let V₁ := colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w))
    let V₂ := colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ completedBasisVec v w u c))
    V₁ * augmentedSymMat B u c * V₁ᵀ = V₂ * schurDiagMat B u c * V₂ᵀ := by
  intro V₁ V₂; rw [augmentedSymMat_eq_schur_factorization B u hc]
  have hmul : V₁ * schurFactMat u c = V₂ := colMatrixSum_mul_schurFactMat v w u c
  have hmulT : (schurFactMat u c)ᵀ * V₁ᵀ = V₂ᵀ := by rw [← Matrix.transpose_mul, hmul]
  calc V₁ * (schurFactMat u c * schurDiagMat B u c * (schurFactMat u c)ᵀ) * V₁ᵀ
      = (V₁ * schurFactMat u c) * schurDiagMat B u c * ((schurFactMat u c)ᵀ * V₁ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = V₂ * schurDiagMat B u c * V₂ᵀ := by rw [hmul, hmulT]
/-- Sparse quadratic form identity for Schur-complement basis completion. -/
theorem schur_basis_completion_quad_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m n : ℕ} (P : Fin n → H) (v : Fin m → (Fin n → ℝ)) (w : Fin n → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    let w' := completedBasisVec v w u c
    let V₁ := colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w))
    let V₂ := colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w'))
    (Matrix.gram ℝ P * (V₁ * augmentedSymMat B u c * V₁ᵀ)).trace =
      (Matrix.gram ℝ P * (V₂ * schurDiagMat B u c * V₂ᵀ)).trace ∧
    (Matrix.gram ℝ P * (V₂ * schurDiagMat B u c * V₂ᵀ)).trace =
      (∑ i : Fin m, ∑ j : Fin m,
        (B i j - (1 / c) * (u i * u j)) * ⟪evalCols P (v i), evalCols P (v j)⟫_ℝ) +
      Real.sign c * ‖evalCols P w'‖ ^ 2 := by
  intro w' V₁ V₂; refine ⟨by rw [schur_basis_completion_matrix_eq v w B u hc], ?_⟩
  have hcyc : (Matrix.gram ℝ P * (V₂ * schurDiagMat B u c * V₂ᵀ)).trace =
      ((V₂ᵀ * Matrix.gram ℝ P * V₂) * schurDiagMat B u c).trace := by
    calc (Matrix.gram ℝ P * (V₂ * schurDiagMat B u c * V₂ᵀ)).trace
        = (Matrix.gram ℝ P * (V₂ * schurDiagMat B u c) * V₂ᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (V₂ᵀ * (Matrix.gram ℝ P * (V₂ * schurDiagMat B u c))).trace := Matrix.trace_mul_comm _ _
      _ = ((V₂ᵀ * Matrix.gram ℝ P * V₂) * schurDiagMat B u c).trace := by
          simp only [Matrix.mul_assoc]
  have hentry : ∀ p q : Fin m ⊕ Unit, (V₂ᵀ * Matrix.gram ℝ P * V₂) p q =
      ⟪evalCols P (Sum.elim v (fun (_ : Unit) ↦ w') p),
        evalCols P (Sum.elim v (fun (_ : Unit) ↦ w') q)⟫_ℝ := fun p q ↦ by
    have hdot : (V₂ᵀ * Matrix.gram ℝ P * V₂) p q = (Sum.elim v (fun (_ : Unit) ↦ w') p) ⬝ᵥ
        (Matrix.gram ℝ P *ᵥ Sum.elim v (fun (_ : Unit) ↦ w') q) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, V₂, colMatrixSum, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, dotProduct_mulVec_gram]
  rw [hcyc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hentry, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, schurDiagMat, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_add, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.of_apply,
    real_inner_self_eq_norm_sq]
  congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (evalCols P (v j)) (evalCols P (v i)), mul_comm]
  · ring
/-- Basis completion preserves `Submodule.span ℝ` whenever `c ≠ 0`. -/
theorem span_completedBasisVec_eq {m n : ℕ} (v : Fin m → (Fin n → ℝ)) (w : Fin n → ℝ)
    (u : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    Submodule.span ℝ (Set.range (Sum.elim v (fun (_ : Unit) ↦ completedBasisVec v w u c))) =
      Submodule.span ℝ (Set.range (Sum.elim v (fun (_ : Unit) ↦ w))) := by
  have hsqrt : Real.sqrt |c| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hc)).ne'
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨i | ⟨⟩, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · simp only [Sum.elim_inr, completedBasisVec_def]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩))
  · rintro _ ⟨i | ⟨⟩, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · have hw_eq : w = (Real.sqrt |c|)⁻¹ • (completedBasisVec v w u c -
          (Real.sign c / Real.sqrt |c|) • (∑ i : Fin m, u i • v i)) := by
        rw [completedBasisVec_def, add_sub_cancel_left, inv_smul_smul₀ hsqrt]
      have hw_mem : (Real.sqrt |c|)⁻¹ • (completedBasisVec v w u c -
          (Real.sign c / Real.sqrt |c|) • (∑ i : Fin m, u i • v i)) ∈ Submodule.span ℝ
          (Set.range (Sum.elim v (fun (_ : Unit) ↦ completedBasisVec v w u c))) :=
        Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))))
      rwa [← hw_eq] at hw_mem
/-- Basis completion preserves `LinearIndependent ℝ` whenever `c ≠ 0`. -/
theorem linearIndependent_completedBasisVec {m n : ℕ} {v : Fin m → (Fin n → ℝ)} {w : Fin n → ℝ}
    (h_ind : LinearIndependent ℝ (Sum.elim v (fun (_ : Unit) ↦ w))) (u : Fin m → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ (Sum.elim v (fun (_ : Unit) ↦ completedBasisVec v w u c)) := by
  have hsqrt : Real.sqrt |c| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hc)).ne'
  rw [Fintype.linearIndependent_iff] at h_ind ⊢; intro a ha
  have hsum_eq : ∑ q : Fin m ⊕ Unit,
      a q • Sum.elim v (fun (_ : Unit) ↦ completedBasisVec v w u c) q =
      ∑ q : Fin m ⊕ Unit,
        (Sum.elim (fun i ↦ a (Sum.inl i) + a (Sum.inr ()) * (Real.sign c / Real.sqrt |c|) * u i)
          (fun (_ : Unit) ↦ a (Sum.inr ()) * Real.sqrt |c|) q) •
          Sum.elim v (fun (_ : Unit) ↦ w) q := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      completedBasisVec_def, smul_add, smul_smul, Finset.smul_sum, add_smul, Finset.sum_add_distrib]
    rw [← add_assoc]; congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
  rw [hsum_eq] at ha; have hcoef := h_ind _ ha
  have ha_r : a (Sum.inr ()) = 0 := by
    have h0 := hcoef (Sum.inr ()); simp only [Sum.elim_inr, mul_eq_zero, hsqrt, or_false] at h0
    exact h0
  rintro (i | ⟨⟩)
  · have h0 := hcoef (Sum.inl i); simp only [Sum.elim_inl, ha_r, zero_mul, add_zero] at h0; exact h0
  · exact ha_r

end SchurBasisCompletion

end LyapunovTheory

/-! ### Section 5: Smooth Convex-Concave Minimax Saddle Operator -/

section MinimaxSaddleOperator

section SaddleDefs

variable {H₁ H₂ : Type*}

/-- Saddle-gradient operator `(gu x, -gv x)` on `WithLp 2 (H₁ × H₂)`. -/
def saddleGradOp (gu : WithLp 2 (H₁ × H₂) → H₁) (gv : WithLp 2 (H₁ × H₂) → H₂)
    [Neg H₂] (x : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (gu x, -gv x)
theorem saddleGradOp_def (gu : WithLp 2 (H₁ × H₂) → H₁) (gv : WithLp 2 (H₁ × H₂) → H₂)
    [Neg H₂] : saddleGradOp gu gv = fun x ↦ WithLp.toLp 2 (gu x, -gv x) := rfl
@[simp, grind =] theorem saddleGradOp_apply (gu : WithLp 2 (H₁ × H₂) → H₁)
    (gv : WithLp 2 (H₁ × H₂) → H₂) [Neg H₂] (x : WithLp 2 (H₁ × H₂)) :
    saddleGradOp gu gv x = WithLp.toLp 2 (gu x, -gv x) := rfl
@[simp] theorem saddleGradOp_fst (gu : WithLp 2 (H₁ × H₂) → H₁)
    (gv : WithLp 2 (H₁ × H₂) → H₂) [Neg H₂] (x : WithLp 2 (H₁ × H₂)) :
    (saddleGradOp gu gv x).fst = gu x := rfl
@[simp] theorem saddleGradOp_snd (gu : WithLp 2 (H₁ × H₂) → H₁)
    (gv : WithLp 2 (H₁ × H₂) → H₂) [Neg H₂] (x : WithLp 2 (H₁ × H₂)) :
    (saddleGradOp gu gv x).snd = -gv x := rfl

/-- Saddle-point predicate on `WithLp 2 (H₁ × H₂)` via `IsSaddlePointOn`:
`ϕ(x⋆.1, v) ≤ ϕ(x⋆) ≤ ϕ(u, x⋆.2)` for all `(u, v)`. -/
def IsSaddlePoint (ϕ : WithLp 2 (H₁ × H₂) → ℝ) (x_star : WithLp 2 (H₁ × H₂)) : Prop :=
  IsSaddlePointOn univ univ (fun u v ↦ ϕ (WithLp.toLp 2 (u, v))) x_star.ofLp.1 x_star.ofLp.2
theorem isSaddlePoint_def (ϕ : WithLp 2 (H₁ × H₂) → ℝ) (x_star : WithLp 2 (H₁ × H₂)) :
    IsSaddlePoint ϕ x_star ↔
      IsSaddlePointOn univ univ (fun u v ↦ ϕ (WithLp.toLp 2 (u, v)))
        x_star.ofLp.1 x_star.ofLp.2 := Iff.rfl
@[simp, grind =] theorem isSaddlePoint_iff {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {x_star : WithLp 2 (H₁ × H₂)} : IsSaddlePoint ϕ x_star ↔ ∀ u : H₁, ∀ v : H₂,
      ϕ (WithLp.toLp 2 (x_star.ofLp.1, v)) ≤ ϕ x_star ∧
        ϕ x_star ≤ ϕ (WithLp.toLp 2 (u, x_star.ofLp.2)) :=
  ⟨fun h u v ↦ ⟨h x_star.ofLp.1 (mem_univ _) v (mem_univ _),
      h u (mem_univ _) x_star.ofLp.2 (mem_univ _)⟩,
   fun h u _ v _ ↦ (h u v).1.trans (h u v).2⟩

section SaddleNorm

variable [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]

theorem norm_saddleGradOp_sub_eq (gu : WithLp 2 (H₁ × H₂) → H₁) (gv : WithLp 2 (H₁ × H₂) → H₂)
    (x y : WithLp 2 (H₁ × H₂)) : ‖saddleGradOp gu gv x - saddleGradOp gu gv y‖ =
      ‖WithLp.toLp 2 (gu x, gv x) - WithLp.toLp 2 (gu y, gv y)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, saddleGradOp_fst, saddleGradOp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd]
  have hneg : -gv x - -gv y = -(gv x - gv y) := by abel
  rw [hneg, norm_neg]
theorem saddleGradOp_lipschitz_of_grad_lipschitz {L : ℝ} (gu : WithLp 2 (H₁ × H₂) → H₁)
    (gv : WithLp 2 (H₁ × H₂) → H₂) (hL : ∀ x y : WithLp 2 (H₁ × H₂),
      ‖WithLp.toLp 2 (gu x, gv x) - WithLp.toLp 2 (gu y, gv y)‖ ≤ L * ‖x - y‖)
    (x y : WithLp 2 (H₁ × H₂)) : ‖saddleGradOp gu gv x - saddleGradOp gu gv y‖ ≤ L * ‖x - y‖ := by
  rw [norm_saddleGradOp_sub_eq]; exact hL x y
theorem lipschitzWith_saddleGradOp_iff {L : ℝ≥0} (gu : WithLp 2 (H₁ × H₂) → H₁)
    (gv : WithLp 2 (H₁ × H₂) → H₂) : LipschitzWith L (saddleGradOp gu gv) ↔
      LipschitzWith L (fun x ↦ WithLp.toLp 2 (gu x, gv x)) := by
  simp only [lipschitzWith_iff_dist_le_mul, dist_eq_norm, norm_saddleGradOp_sub_eq]

end SaddleNorm

end SaddleDefs

section SaddleProperties

private def lpInlL (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ H₁ H₂
private def lpInrL (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ H₁ H₂
private lemma hasFDerivAt_toLp_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (u₀ : H₁) (v₀ : H₂) : HasFDerivAt (fun u : H₁ ↦ WithLp.toLp 2 (u, v₀)) (lpInlL H₁ H₂) u₀ := by
  have hfun : (fun u : H₁ ↦ WithLp.toLp 2 (u, v₀)) =
      fun u ↦ lpInlL H₁ H₂ u + WithLp.toLp 2 ((0 : H₁), v₀) :=
    funext fun u ↦ (WithLp.equiv 2 (H₁ × H₂)).injective (by ext <;> simp [lpInlL])
  rw [hfun]; exact (lpInlL H₁ H₂).hasFDerivAt.add_const _
private lemma hasFDerivAt_toLp_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (u₀ : H₁) (v₀ : H₂) : HasFDerivAt (fun v : H₂ ↦ WithLp.toLp 2 (u₀, v)) (lpInrL H₁ H₂) v₀ := by
  have hfun : (fun v : H₂ ↦ WithLp.toLp 2 (u₀, v)) =
      fun v ↦ lpInrL H₁ H₂ v + WithLp.toLp 2 (u₀, (0 : H₂)) :=
    funext fun v ↦ (WithLp.equiv 2 (H₁ × H₂)).injective (by ext <;> simp [lpInrL])
  rw [hfun]; exact (lpInrL H₁ H₂).hasFDerivAt.add_const _

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

theorem hasGradientAt_fst_of_hasGradientAt_prod {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂} {u₀ : H₁} {v₀ : H₂}
    (hϕ : HasGradientAt ϕ (WithLp.toLp 2 (gu (WithLp.toLp 2 (u₀, v₀)),
      gv (WithLp.toLp 2 (u₀, v₀)))) (WithLp.toLp 2 (u₀, v₀))) :
    HasGradientAt (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, v₀))) (gu (WithLp.toLp 2 (u₀, v₀))) u₀ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hϕ ⊢
  have heq : (InnerProductSpace.toDual ℝ H₁) (gu (WithLp.toLp 2 (u₀, v₀))) =
      ((InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))) (WithLp.toLp 2
        (gu (WithLp.toLp 2 (u₀, v₀)), gv (WithLp.toLp 2 (u₀, v₀))))).comp (lpInlL H₁ H₂) := by
    ext w; simp [lpInlL, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  rw [heq]; exact hϕ.comp u₀ (hasFDerivAt_toLp_fst u₀ v₀)
theorem hasGradientAt_snd_of_hasGradientAt_prod {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂} {u₀ : H₁} {v₀ : H₂}
    (hϕ : HasGradientAt ϕ (WithLp.toLp 2 (gu (WithLp.toLp 2 (u₀, v₀)),
      gv (WithLp.toLp 2 (u₀, v₀)))) (WithLp.toLp 2 (u₀, v₀))) :
    HasGradientAt (fun v : H₂ ↦ ϕ (WithLp.toLp 2 (u₀, v))) (gv (WithLp.toLp 2 (u₀, v₀))) v₀ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hϕ ⊢
  have heq : (InnerProductSpace.toDual ℝ H₂) (gv (WithLp.toLp 2 (u₀, v₀))) =
      ((InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))) (WithLp.toLp 2
        (gu (WithLp.toLp 2 (u₀, v₀)), gv (WithLp.toLp 2 (u₀, v₀))))).comp (lpInrL H₁ H₂) := by
    ext w; simp [lpInrL, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  rw [heq]; exact hϕ.comp v₀ (hasFDerivAt_toLp_snd u₀ v₀)
private lemma slice_neg_snd_hasGradientAt {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂} (x : WithLp 2 (H₁ × H₂))
    (hϕ : HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x) :
    HasGradientAt (fun v : H₂ ↦ -ϕ (WithLp.toLp 2 (x.fst, v))) (-gv x) x.snd := by
  have hx_eq : WithLp.toLp 2 (x.fst, x.snd) = x := rfl
  have hs := hasGradientAt_snd_of_hasGradientAt_prod (u₀ := x.fst) (v₀ := x.snd) (hx_eq ▸ hϕ)
  rw [hasGradientAt_iff_hasFDerivAt] at hs ⊢; convert hs.neg using 1; rw [hx_eq, map_neg]
private lemma slice_fst_tangent_le {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂} (x : WithLp 2 (H₁ × H₂))
    (hϕ : HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x)
    (hconv : ConvexOn ℝ univ (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, x.snd)))) (u : H₁) :
    ϕ x + ⟪gu x, u - x.fst⟫_ℝ ≤ ϕ (WithLp.toLp 2 (u, x.snd)) := by
  have hx_eq : WithLp.toLp 2 (x.fst, x.snd) = x := rfl
  have hgu := hasGradientAt_fst_of_hasGradientAt_prod (u₀ := x.fst) (v₀ := x.snd) (hx_eq ▸ hϕ)
  have htan := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
    (mem_univ x.fst) (mem_univ u) (hasGradientAt_iff_hasFDerivAt.mp hgu).hasFDerivWithinAt
  simpa [InnerProductSpace.toDual_apply_apply, hx_eq] using htan
private lemma slice_neg_snd_tangent_le {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂} (x : WithLp 2 (H₁ × H₂))
    (hϕ : HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x)
    (hconc : ConcaveOn ℝ univ (fun v : H₂ ↦ ϕ (WithLp.toLp 2 (x.fst, v)))) (v : H₂) :
    -ϕ x + ⟪-gv x, v - x.snd⟫_ℝ ≤ -ϕ (WithLp.toLp 2 (x.fst, v)) := by
  have hx_eq : WithLp.toLp 2 (x.fst, x.snd) = x := rfl
  have hcv : ConvexOn ℝ univ (fun w : H₂ ↦ -ϕ (WithLp.toLp 2 (x.fst, w))) :=
    neg_concaveOn_iff.mp (by simpa [Pi.neg_def] using hconc)
  have htan := (strongConvexOn_zero.mpr hcv).add_add_le_of_hasFDerivWithinAt
    (mem_univ x.snd) (mem_univ v)
    (hasGradientAt_iff_hasFDerivAt.mp (slice_neg_snd_hasGradientAt x hϕ)).hasFDerivWithinAt
  simpa [InnerProductSpace.toDual_apply_apply, hx_eq] using htan

/-- Monotonicity of `saddleGradOp gu gv` when `ϕ` is convex in `u` and concave in `v`. -/
theorem saddleGradOp_isMonotoneOperator {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂}
    (hϕ : ∀ x : WithLp 2 (H₁ × H₂), HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x)
    (hconv : ∀ v : H₂, ConvexOn ℝ univ (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, v))))
    (hconc : ∀ u : H₁, ConcaveOn ℝ univ (fun v : H₂ ↦ ϕ (WithLp.toLp 2 (u, v)))) :
    IsMonotoneOperator (saddleGradOp gu gv) := by
  intro x y
  have h1 := slice_fst_tangent_le x (hϕ x) (hconv x.snd) y.fst
  have h2 := slice_fst_tangent_le y (hϕ y) (hconv y.snd) x.fst
  have h3 := slice_neg_snd_tangent_le x (hϕ x) (hconc x.fst) y.snd
  have h4 := slice_neg_snd_tangent_le y (hϕ y) (hconc y.fst) x.snd
  have hsum : ⟪gu x, y.fst - x.fst⟫_ℝ + ⟪gu y, x.fst - y.fst⟫_ℝ +
      ⟪-gv x, y.snd - x.snd⟫_ℝ + ⟪-gv y, x.snd - y.snd⟫_ℝ ≤ 0 := by linarith
  have hre : ⟪saddleGradOp gu gv x - saddleGradOp gu gv y, x - y⟫_ℝ =
      -(⟪gu x, y.fst - x.fst⟫_ℝ + ⟪gu y, x.fst - y.fst⟫_ℝ +
        ⟪-gv x, y.snd - x.snd⟫_ℝ + ⟪-gv y, x.snd - y.snd⟫_ℝ) := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
      saddleGradOp_fst, saddleGradOp_snd]
    rw [show y.fst - x.fst = -(x.fst - y.fst) by abel,
      show y.snd - x.snd = -(x.snd - y.snd) by abel,
      inner_neg_right, inner_neg_right, inner_sub_left, inner_sub_left]; ring
  rw [hre]; linarith

/-- Under convexity-concavity and differentiability, `x_star` is a saddle point iff
`saddleGradOp gu gv x_star = 0`. -/
theorem isSaddlePoint_iff_saddleGradOp_eq_zero {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂} {x_star : WithLp 2 (H₁ × H₂)}
    (hx_grad : HasGradientAt ϕ (WithLp.toLp 2 (gu x_star, gv x_star)) x_star)
    (hconv : ConvexOn ℝ univ (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, x_star.ofLp.2))))
    (hconc : ConcaveOn ℝ univ (fun v : H₂ ↦ ϕ (WithLp.toLp 2 (x_star.ofLp.1, v)))) :
    IsSaddlePoint ϕ x_star ↔ saddleGradOp gu gv x_star = 0 := by
  have hx_eq : WithLp.toLp 2 (x_star.fst, x_star.snd) = x_star := rfl
  have hzero_iff : saddleGradOp gu gv x_star = 0 ↔ gu x_star = 0 ∧ -gv x_star = 0 :=
    ⟨fun h0 ↦ ⟨by simpa using congr_arg WithLp.fst h0, by simpa using congr_arg WithLp.snd h0⟩,
     fun ⟨h1, h2⟩ ↦ (WithLp.equiv 2 (H₁ × H₂)).injective (Prod.ext h1 h2)⟩
  rw [hzero_iff, isSaddlePoint_iff]
  constructor
  · intro hsad
    have hgu := hasGradientAt_fst_of_hasGradientAt_prod (u₀ := x_star.fst) (v₀ := x_star.snd)
      (hx_eq ▸ hx_grad)
    have hmin_u : IsLocalMin (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, x_star.snd))) x_star.fst :=
      Filter.Eventually.of_forall fun u ↦ (hsad u x_star.snd).2
    have hmin_v : IsLocalMin (fun v : H₂ ↦ -ϕ (WithLp.toLp 2 (x_star.fst, v))) x_star.snd :=
      Filter.Eventually.of_forall fun v ↦ neg_le_neg (hsad x_star.fst v).1
    have hdu := hmin_u.hasFDerivAt_eq_zero
      (hasGradientAt_iff_hasFDerivAt.mp (by simpa [hx_eq] using hgu))
    have hdv := hmin_v.hasFDerivAt_eq_zero
      (hasGradientAt_iff_hasFDerivAt.mp (slice_neg_snd_hasGradientAt x_star hx_grad))
    exact ⟨(InnerProductSpace.toDual ℝ H₁).injective (hdu.trans (map_zero _).symm),
      (InnerProductSpace.toDual ℝ H₂).injective (hdv.trans (map_zero _).symm)⟩
  · rintro ⟨h1, h2⟩ u v
    have hu := slice_fst_tangent_le x_star hx_grad hconv u
    have hv := slice_neg_snd_tangent_le x_star hx_grad hconc v
    rw [h1, inner_zero_left, add_zero] at hu; rw [h2, inner_zero_left, add_zero] at hv
    change ϕ x_star ≤ ϕ (WithLp.toLp 2 (u, x_star.ofLp.2)) at hu
    change -ϕ x_star ≤ -ϕ (WithLp.toLp 2 (x_star.ofLp.1, v)) at hv
    exact ⟨by linarith, hu⟩

theorem isMaximalMonotone_saddleGradOp {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂}
    (hϕ : ∀ x : WithLp 2 (H₁ × H₂), HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x)
    (hconv : ∀ v : H₂, ConvexOn ℝ univ (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, v))))
    (hconc : ∀ u : H₁, ConcaveOn ℝ univ (fun v : H₂ ↦ ϕ (WithLp.toLp 2 (u, v))))
    (hcont : Continuous (saddleGradOp gu gv)) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (saddleGradOp gu gv)) :=
  MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    (saddleGradOp_isMonotoneOperator hϕ hconv hconc) hcont

end SaddleProperties

section MinimaxPEP

/-- Symmetric PEP matrix `L^2 (x_i - x_j)(x_i - x_j)ᵀ - (g_i - g_j)(g_i - g_j)ᵀ`. -/
def minimaxLipschitzMat {m : ℕ} (L : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  L ^ 2 • Matrix.vecMulVec (xVecᵢ - xVecⱼ) (xVecᵢ - xVecⱼ) -
    Matrix.vecMulVec (gVecᵢ - gVecⱼ) (gVecᵢ - gVecⱼ)
theorem minimaxLipschitzMat_def {m : ℕ} (L : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    minimaxLipschitzMat L xVecᵢ xVecⱼ gVecᵢ gVecⱼ =
      L ^ 2 • Matrix.vecMulVec (xVecᵢ - xVecⱼ) (xVecᵢ - xVecⱼ) -
        Matrix.vecMulVec (gVecᵢ - gVecⱼ) (gVecᵢ - gVecⱼ) := rfl
theorem isSymm_minimaxLipschitzMat {m : ℕ} (L : ℝ) (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    (minimaxLipschitzMat L xVecᵢ xVecⱼ gVecᵢ gVecⱼ).IsSymm :=
  ((isSymm_vecMulVec_self _).smul _).sub (isSymm_vecMulVec_self _)
theorem trace_gram_mul_minimaxLipschitzMat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (P : Fin m → H) (L : ℝ)
    (xVecᵢ xVecⱼ gVecᵢ gVecⱼ : Fin m → ℝ) :
    (Matrix.gram ℝ P * minimaxLipschitzMat L xVecᵢ xVecⱼ gVecᵢ gVecⱼ).trace =
      L ^ 2 * ‖evalCols P xVecᵢ - evalCols P xVecⱼ‖ ^ 2 -
        ‖evalCols P gVecᵢ - evalCols P gVecⱼ‖ ^ 2 := by
  rw [minimaxLipschitzMat_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    trace_gram_mul_vecMulVec_self, trace_gram_mul_vecMulVec_self, evalCols_sub, evalCols_sub,
    smul_eq_mul]

/-- PEP-to-trace identity for smooth monotone Lipschitz minimax problems. -/
theorem pepMinimax_eq_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι ιJ : Type*} {m : ℕ} (P : Fin m → H) (L ν : ℝ) (I_pairs : Finset (ι × ι)) (J_sos : Finset ιJ)
    (xVec gVec : ι → Fin m → ℝ) (gNVec x₀Vec xStarVec : Fin m → ℝ)
    (lamM lamL : ι → ι → ℝ) (alpha : ιJ → ℝ) (sVec : ιJ → Fin m → ℝ) :
    (‖evalCols P gNVec‖ ^ 2 - ν * ‖evalCols P x₀Vec - evalCols P xStarVec‖ ^ 2 =
      -(∑ p ∈ I_pairs, lamM p.1 p.2 * ⟪evalCols P (gVec p.1) - evalCols P (gVec p.2),
        evalCols P (xVec p.1) - evalCols P (xVec p.2)⟫_ℝ) -
        (∑ p ∈ I_pairs, lamL p.1 p.2 *
          (L ^ 2 * ‖evalCols P (xVec p.1) - evalCols P (xVec p.2)‖ ^ 2 -
            ‖evalCols P (gVec p.1) - evalCols P (gVec p.2)‖ ^ 2)) -
        ∑ ℓ ∈ J_sos, alpha ℓ * ‖evalCols P (sVec ℓ)‖ ^ 2) ↔
    ((Matrix.gram ℝ P * Matrix.vecMulVec gNVec gNVec).trace - ν *
        (Matrix.gram ℝ P * Matrix.vecMulVec (x₀Vec - xStarVec) (x₀Vec - xStarVec)).trace =
      -(∑ p ∈ I_pairs, lamM p.1 p.2 *
          (Matrix.gram ℝ P * monotoneMat 0 (xVec p.1) (xVec p.2) (gVec p.1) (gVec p.2)).trace) -
        (∑ p ∈ I_pairs, lamL p.1 p.2 * (Matrix.gram ℝ P *
          minimaxLipschitzMat L (xVec p.1) (xVec p.2) (gVec p.1) (gVec p.2)).trace) -
        ∑ ℓ ∈ J_sos, alpha ℓ *
          (Matrix.gram ℝ P * Matrix.vecMulVec (sVec ℓ) (sVec ℓ)).trace) := by
  simp only [trace_gram_mul_vecMulVec_self, evalCols_sub, trace_gram_mul_monotoneMat_zero,
    trace_gram_mul_minimaxLipschitzMat]

end MinimaxPEP

end MinimaxSaddleOperator

end Papers.arxiv_2606_26077
