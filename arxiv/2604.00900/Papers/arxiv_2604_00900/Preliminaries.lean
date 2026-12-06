module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Jaap Eising, Florian Dörfler,
   "Soft projections for robust data-driven control", arXiv:2604.00900 (v1),
   https://arxiv.org/abs/2604.00900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Preliminaries: Behavioral Systems Theory, Orthogonal Projections, and Regularized DeePC

This module formalizes Section II of András Sasfi, Jaap Eising, and Florian Dörfler,
*Soft projections for robust data-driven control* (`arXiv:2604.00900v1`):

1. **Section II.A — Behavioral systems theory**:
   restricted LTI behavior $\mathcal{B}_L = \mathrm{col}(B) \subseteq \mathbb{R}^{qL}$ spanned by
   a full-column-rank basis matrix $B \in \mathbb{R}^{qL \times d}$ of dimension
   $d = m L + n_{\mathrm{sys}}$.
2. **Section II.B — Orthogonal projections and the gap metric**:
   the orthogonal projector $P_U = U (U^\top U)^{-1} U^\top$ onto $\mathrm{col}(U)$, the orthogonal
   complement projector $I - P_U$, symmetry $P_U^\top = P_U$, idempotence $P_U^2 = P_U$, equivalence
   with the Moore–Penrose projector $U U^\dagger$, basis-change invariance $P_{U R} = P_U$, the
   subspace gap metric $d_\infty(\mathrm{col}(U_1), \mathrm{col}(U_2)) = \|P_{U_1} - P_{U_2}\|_2$,
   its unit-bound $d_\infty \le 1$, and the exact dimension-mismatch theorem proving
   $\|P_{U_1} - P_{U_2}\|_2 = 1$ whenever $\dim \mathrm{col}(U_1) \neq \dim \mathrm{col}(U_2)$.
3. **Section II.C — Behavioral predictive control as weighted projection**:
   stage tracking cost $J(w_{\mathrm{f}})$, slack-penalized behavioral predictive control cost
   (Problem (1)), equivalence with the block-diagonal $W$-weighted projection problem (Problem (2)),
   the weighted behavioral projector $P_B^W = B (B^\top W B)^{-1} B^\top$, and unique global
   optimality of $w^\star_{\mathcal{B}} = P_B^W W w_0$ in the unconstrained setting
   $\mathcal{C} = \mathbb{R}^{qL}$.
4. **Section II.D — Data-driven predictive control (DeePC) and Lemma 1**:
   regularized data-enabled predictive control (Problem (4)) and **Lemma 1** (`lemma:DeePC`),
   establishing that for $\mathcal{C} = \mathbb{R}^{qL}$, $W \succ 0$, and $\lambda_g > 0$, the
   unique global minimizer of Problem (4) is given in closed form by
   $g^\star = (H^\top W H + \lambda_g I)^{-1} H^\top W w_0$ and
   $w^\star_{\mathrm{DeePC}} = H (H^\top W H + \lambda_g I)^{-1} H^\top W w_0$.

## Main declarations

- `Papers.«arxiv-2604.00900».restrictedBehaviorDim`,
  `Papers.«arxiv-2604.00900».behaviorSubspace`: dimension $d = m L + n$ and column-space behavior
  subspace $\mathcal{B}_L = \mathrm{col}(B)$.
- `Papers.«arxiv-2604.00900».orthProj`, `Papers.«arxiv-2604.00900».orthComplProj`,
  `Papers.«arxiv-2604.00900».gapMetric`: orthogonal projector $P_U$, complement $I - P_U$, and gap
  metric $\|P_{U_1} - P_{U_2}\|_2$.
- `Papers.«arxiv-2604.00900».gapMetric_le_one`,
  `Papers.«arxiv-2604.00900».gapMetric_eq_one_of_card_ne`: universal gap bound $\le 1$ and exact
  value $1$ under dimension mismatch.
- `Papers.«arxiv-2604.00900».weightedNormSq`,
  `Papers.«arxiv-2604.00900».behavioralControlCost`,
  `Papers.«arxiv-2604.00900».behavioralWeightMatrix`,
  `Papers.«arxiv-2604.00900».behavioralControlCost_eq_weightedNormSq`: behavioral predictive
  control objective (1) and its equivalence with the weighted projection norm (2).
- `Papers.«arxiv-2604.00900».weightedProj`,
  `Papers.«arxiv-2604.00900».behavioralOptCoeff`,
  `Papers.«arxiv-2604.00900».behavioralOptTraj`,
  `Papers.«arxiv-2604.00900».weightedNormSq_mulVec_sub_eq_add`,
  `Papers.«arxiv-2604.00900».isMinOn_behavioralProj_iff`: weighted behavioral projector $P_B^W$
  and unique unconstrained optimality of $w^\star_{\mathcal{B}} = P_B^W W w_0$.
- `Papers.«arxiv-2604.00900».deePCObjective`,
  `Papers.«arxiv-2604.00900».deePCOptG`,
  `Papers.«arxiv-2604.00900».deePCOptTraj`,
  `Papers.«arxiv-2604.00900».lemma_deePC`: **Lemma 1** (`lemma:DeePC`), closed-form unique solution
  of unconstrained regularized DeePC.
-/

public section

namespace Papers.arxiv_2604_00900

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### Section II.A: Behavioral Systems Theory -/

section BehavioralSystems

/-- Dimension $d = m L + n$ of the restricted length-$L$ behavior $\mathcal{B}_L \subseteq
\mathbb{R}^{qL}$ of a controllable LTI system with $m$ inputs and minimal state dimension $n$
(Section II.A, line 116). -/
@[expose, nolint defsWithUnderscore]
def restrictedBehaviorDim (m L n : ℕ) : ℕ :=
  m * L + n

/-- Definitional formula for `restrictedBehaviorDim`. -/
@[simp, grind =]
theorem restrictedBehaviorDim_def (m L n : ℕ) :
    restrictedBehaviorDim m L n = m * L + n := rfl

/-- The restricted behavior $\mathcal{B}_L = \mathrm{col}(B) \subseteq \mathbb{R}^{qL}$ generated
by a basis or data matrix `B : Matrix n d ℝ`, represented as the range submodule of
`B.mulVecLin : (d → ℝ) →ₗ[ℝ] (n → ℝ)` (Section II.A, lines 110–119). -/
@[expose, nolint defsWithUnderscore]
def behaviorSubspace {n d : Type*} [Fintype d] (B : Matrix n d ℝ) :
    Submodule ℝ (n → ℝ) :=
  LinearMap.range B.mulVecLin

/-- Membership in `behaviorSubspace B` holds if and only if the trajectory `w` lies in the column
space of `B`. -/
@[simp, grind =]
theorem mem_behaviorSubspace_iff {n d : Type*} [Fintype d] {B : Matrix n d ℝ} {w : n → ℝ} :
    w ∈ behaviorSubspace B ↔ ∃ z : d → ℝ, B *ᵥ z = w := Iff.rfl

/-- If `B : Matrix n d ℝ` has full column rank (`Function.Injective B.mulVec`), the dimension of
`behaviorSubspace B` equals `Fintype.card d`. -/
theorem finrank_behaviorSubspace_of_injective {n d : Type*} [Fintype d]
    {B : Matrix n d ℝ} (hB : Function.Injective B.mulVec) :
    Module.finrank ℝ (behaviorSubspace B) = Fintype.card d := by
  unfold behaviorSubspace
  rw [LinearMap.finrank_range_of_inj hB, Module.finrank_pi]

end BehavioralSystems

section EuclideanNormSq

/-- Squared Euclidean ($\ell_2$) norm $\|v\|_2^2 = \sum_i v_i^2$ for `v : n → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def vecL2NormSq {n : Type*} [Fintype n] (v : n → ℝ) : ℝ :=
  ∑ i : n, v i ^ 2

/-- Definitional formula for `vecL2NormSq`. -/
theorem vecL2NormSq_def {n : Type*} [Fintype n] (v : n → ℝ) :
    vecL2NormSq v = ∑ i : n, v i ^ 2 := rfl

/-- `vecL2NormSq v` equals the self dot product `v ⬝ᵥ v`. -/
theorem vecL2NormSq_eq_dotProduct {n : Type*} [Fintype n] (v : n → ℝ) :
    vecL2NormSq v = dotProduct v v := by
  simp only [vecL2NormSq, dotProduct, sq]

/-- Nonnegativity of `vecL2NormSq`. -/
theorem vecL2NormSq_nonneg {n : Type*} [Fintype n] (v : n → ℝ) :
    0 ≤ vecL2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `vecL2NormSq v = 0 ↔ v = 0`. -/
theorem vecL2NormSq_eq_zero_iff {n : Type*} [Fintype n] {v : n → ℝ} :
    vecL2NormSq v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [vecL2NormSq, h]⟩
  have h0 : v i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp h0

/-- Quadratic expansion `vecL2NormSq (u + v) = vecL2NormSq u + 2 * (u ⬝ᵥ v) + vecL2NormSq v`. -/
theorem vecL2NormSq_add {n : Type*} [Fintype n] (u v : n → ℝ) :
    vecL2NormSq (u + v) = vecL2NormSq u + 2 * dotProduct u v + vecL2NormSq v := by
  simp only [vecL2NormSq, dotProduct, Pi.add_apply]
  calc ∑ i : n, (u i + v i) ^ 2
      = ∑ i : n, (u i ^ 2 + 2 * (u i * v i) + v i ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : n, u i ^ 2 + 2 * ∑ i : n, u i * v i + ∑ i : n, v i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- `x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = vecL2NormSq (A *ᵥ x)`. -/
theorem dotProduct_transpose_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    dotProduct x ((Aᵀ * A) *ᵥ x) = vecL2NormSq (A *ᵥ x) := by
  rw [vecL2NormSq_eq_dotProduct, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose]

end EuclideanNormSq

/-! ### Section II.B: Orthogonal Projections and the Subspace Gap Metric -/

section OrthogonalProjections

variable {n d d₁ d₂ : Type*} [Fintype n]
  [Fintype d] [DecidableEq d] [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- The orthogonal projector $P_U = U (U^\top U)^{-1} U^\top$ onto the column space
$\mathrm{col}(U)$ of `U : Matrix n d ℝ` (Section II.B, line 125). -/
@[expose, nolint defsWithUnderscore]
noncomputable def orthProj (U : Matrix n d ℝ) : Matrix n n ℝ :=
  U * (Uᵀ * U)⁻¹ * Uᵀ

/-- Definitional expansion of `orthProj`. -/
theorem orthProj_def (U : Matrix n d ℝ) :
    orthProj U = U * (Uᵀ * U)⁻¹ * Uᵀ := rfl

/-- The orthogonal projector $I - P_U$ onto the orthogonal complement $\mathrm{col}(U)^\perp$
(Section II.B, line 126). -/
@[expose, nolint defsWithUnderscore]
noncomputable def orthComplProj [DecidableEq n] (U : Matrix n d ℝ) : Matrix n n ℝ :=
  1 - orthProj U

/-- Definitional expansion of `orthComplProj`. -/
theorem orthComplProj_def [DecidableEq n] (U : Matrix n d ℝ) :
    orthComplProj U = 1 - orthProj U := rfl

/-- `orthProj 0` vanishes. -/
@[simp, grind =]
theorem orthProj_zero : orthProj (0 : Matrix n d ℝ) = 0 := by
  simp [orthProj]

/-- `orthComplProj 0` is the identity matrix. -/
@[simp, grind =]
theorem orthComplProj_zero [DecidableEq n] : orthComplProj (0 : Matrix n d ℝ) = 1 := by
  simp [orthComplProj]

/-- For an orthonormal basis matrix `B` satisfying `Bᵀ * B = 1`, the orthogonal projector
simplifies to `P_B = B * Bᵀ`. -/
theorem orthProj_of_transpose_mul_self_eq_one {B : Matrix n d ℝ} (hB : Bᵀ * B = 1) :
    orthProj B = B * Bᵀ := by
  rw [orthProj_def, hB, inv_one, Matrix.mul_one]

/-- Symmetry of the orthogonal projector: $P_U^\top = P_U$ (Section II.B, line 127). -/
theorem transpose_orthProj (U : Matrix n d ℝ) : (orthProj U)ᵀ = orthProj U := by
  have hsymm : (Uᵀ * U).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  rw [orthProj_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hsymm.eq, Matrix.mul_assoc]

/-- `orthProj U` is a symmetric matrix (`Matrix.IsSymm`). -/
theorem isSymm_orthProj (U : Matrix n d ℝ) : (orthProj U).IsSymm :=
  transpose_orthProj U

/-- Symmetry of the complementary orthogonal projector: $(I - P_U)^\top = I - P_U$. -/
theorem transpose_orthComplProj [DecidableEq n] (U : Matrix n d ℝ) :
    (orthComplProj U)ᵀ = orthComplProj U := by
  rw [orthComplProj_def, transpose_sub, transpose_one, transpose_orthProj]

/-- `orthComplProj U` is a symmetric matrix (`Matrix.IsSymm`). -/
theorem isSymm_orthComplProj [DecidableEq n] (U : Matrix n d ℝ) : (orthComplProj U).IsSymm :=
  transpose_orthComplProj U

/-- When `U` has full column rank (`Function.Injective U.mulVec`), $P_U$ fixes the basis matrix:
$P_U U = U$. -/
theorem orthProj_mul_self {U : Matrix n d ℝ} (hU : Function.Injective U.mulVec) :
    orthProj U * U = U := by
  have hunit : IsUnit (Uᵀ * U) :=
    (U.isUnit_conjTranspose_mul_self_iff_mulVec_injective).mpr hU
  have hdet : IsUnit (Uᵀ * U).det := (isUnit_iff_isUnit_det _).mp hunit
  calc orthProj U * U
      = U * ((Uᵀ * U)⁻¹ * (Uᵀ * U)) := by simp only [orthProj_def, Matrix.mul_assoc]
    _ = U := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- When `U` has full column rank, $U^\top P_U = U^\top$. -/
theorem transpose_mul_orthProj {U : Matrix n d ℝ} (hU : Function.Injective U.mulVec) :
    Uᵀ * orthProj U = Uᵀ := by
  calc Uᵀ * orthProj U
      = (orthProj U * U)ᵀ := by rw [transpose_mul, transpose_orthProj]
    _ = Uᵀ := by rw [orthProj_mul_self hU]

/-- Idempotence of the orthogonal projector: $P_U^2 = P_U$ whenever `U` has full column rank
(Section II.B, line 127). -/
theorem orthProj_mul_orthProj {U : Matrix n d ℝ} (hU : Function.Injective U.mulVec) :
    orthProj U * orthProj U = orthProj U := by
  calc orthProj U * orthProj U
      = (orthProj U * U) * (Uᵀ * U)⁻¹ * Uᵀ := by simp only [orthProj_def, Matrix.mul_assoc]
    _ = orthProj U := by rw [orthProj_mul_self hU, orthProj_def]

/-- Idempotence of the complementary orthogonal projector: $(I - P_U)^2 = I - P_U$ whenever `U`
has full column rank. -/
theorem orthComplProj_mul_orthComplProj [DecidableEq n] {U : Matrix n d ℝ}
    (hU : Function.Injective U.mulVec) :
    orthComplProj U * orthComplProj U = orthComplProj U := by
  calc orthComplProj U * orthComplProj U
      = 1 - orthProj U - orthProj U + orthProj U * orthProj U := by
        simp only [orthComplProj_def, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
    _ = orthComplProj U := by rw [orthProj_mul_orthProj hU, sub_add_cancel, orthComplProj_def]

/-- Orthogonality of $P_U$ and $I - P_U$: $P_U (I - P_U) = 0$ for full-column-rank `U`. -/
theorem orthProj_mul_orthComplProj [DecidableEq n] {U : Matrix n d ℝ}
    (hU : Function.Injective U.mulVec) :
    orthProj U * orthComplProj U = 0 := by
  rw [orthComplProj_def, Matrix.mul_sub, Matrix.mul_one, orthProj_mul_orthProj hU, sub_self]

/-- When `U` has full column rank, $P_U = U U^\dagger$ coincides with the Moore–Penrose
orthogonal projector `U * U.pinv`. -/
theorem orthProj_eq_mul_pinv {U : Matrix n d ℝ}
    (hU : Function.Injective U.mulVec) :
    orthProj U = U * U.pinv := by
  classical
  rw [U.pinv_eq_of_mulVec_injective hU, conjTranspose_eq_transpose_of_trivial,
    orthProj_def, Matrix.mul_assoc]

/-- Representation invariance of $P_U$: post-multiplying `U` by an invertible change-of-basis
matrix `R : Matrix d d ℝ` (`IsUnit R`) leaves the orthogonal projector unchanged:
`orthProj (U * R) = orthProj U` (Section II.B, line 135). -/
theorem orthProj_mul_of_isUnit (U : Matrix n d ℝ) {R : Matrix d d ℝ} (hR : IsUnit R) :
    orthProj (U * R) = orthProj U := by
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR
  have hdetRt : IsUnit Rᵀ.det := by rwa [det_transpose]
  have hinv_gram : (Rᵀ * (Uᵀ * U) * R)⁻¹ = R⁻¹ * (Uᵀ * U)⁻¹ * (Rᵀ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  calc orthProj (U * R)
      = U * R * (Rᵀ * (Uᵀ * U) * R)⁻¹ * (Rᵀ * Uᵀ) := by
        simp only [orthProj_def, transpose_mul, Matrix.mul_assoc]
    _ = U * (R * R⁻¹) * (Uᵀ * U)⁻¹ * ((Rᵀ)⁻¹ * Rᵀ) * Uᵀ := by
        rw [hinv_gram]; simp only [Matrix.mul_assoc]
    _ = orthProj U := by
        rw [mul_nonsing_inv R hdetR, nonsing_inv_mul Rᵀ hdetRt,
          Matrix.mul_one, Matrix.mul_one, orthProj_def]

private lemma orthProj_mul_orthProj_of_range_le {A : Matrix n d₁ ℝ} {B : Matrix n d₂ ℝ}
    (hB : Function.Injective B.mulVec)
    (hle : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    orthProj B * orthProj A = orthProj A := by
  classical
  ext i j
  have hj : (orthProj A *ᵥ Pi.single j (1 : ℝ)) ∈ LinearMap.range A.mulVecLin := by
    refine ⟨((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ Pi.single j (1 : ℝ), ?_⟩
    change A *ᵥ (((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ Pi.single j (1 : ℝ)) = orthProj A *ᵥ Pi.single j (1 : ℝ)
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← orthProj_def]
  obtain ⟨z, hz⟩ := hle hj
  have hfix : (orthProj B * orthProj A) *ᵥ Pi.single j (1 : ℝ) =
      orthProj A *ᵥ Pi.single j (1 : ℝ) := by
    rw [← mulVec_mulVec, ← hz]
    change orthProj B *ᵥ (B *ᵥ z) = B *ᵥ z
    rw [mulVec_mulVec, orthProj_mul_self hB]
  have hij := congrFun hfix i
  simpa [mulVec_single_one] using hij

/-- **Subspace-representation invariance of $P_U$** (Section II.B, line 135): if `U₁` and `U₂`
have full column rank and the same column space $\mathrm{col}(U_1) = \mathrm{col}(U_2)$, then
$P_{U_1} = P_{U_2}$. -/
theorem orthProj_eq_of_range_eq {U₁ : Matrix n d₁ ℝ} {U₂ : Matrix n d₂ ℝ}
    (hU₁ : Function.Injective U₁.mulVec) (hU₂ : Function.Injective U₂.mulVec)
    (hcol : LinearMap.range U₁.mulVecLin = LinearMap.range U₂.mulVecLin) :
    orthProj U₁ = orthProj U₂ := by
  have h21 : orthProj U₂ * orthProj U₁ = orthProj U₁ :=
    orthProj_mul_orthProj_of_range_le hU₂ hcol.le
  have h12 : orthProj U₁ * orthProj U₂ = orthProj U₂ :=
    orthProj_mul_orthProj_of_range_le hU₁ hcol.symm.le
  calc orthProj U₁ = (orthProj U₁)ᵀ := (transpose_orthProj U₁).symm
    _ = (orthProj U₂ * orthProj U₁)ᵀ := by rw [h21]
    _ = orthProj U₁ * orthProj U₂ := by
        rw [transpose_mul, transpose_orthProj, transpose_orthProj]
    _ = orthProj U₂ := h12

/-- **Null-space characterization of the behavior** (Section IV, line 341): for a full-column-rank
basis matrix `B`, a trajectory `w` belongs to $\mathcal{B}_L = \mathrm{col}(B)$ if and only if
$(I - P_B) w = 0$. -/
theorem mem_behaviorSubspace_iff_orthComplProj_mulVec_eq_zero [DecidableEq n]
    {B : Matrix n d ℝ} (hB : Function.Injective B.mulVec) (w : n → ℝ) :
    w ∈ behaviorSubspace B ↔ orthComplProj B *ᵥ w = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    change orthComplProj B *ᵥ (B *ᵥ z) = 0
    rw [orthComplProj_def, sub_mulVec, one_mulVec, mulVec_mulVec, orthProj_mul_self hB, sub_self]
  · intro h0
    rw [orthComplProj_def, sub_mulVec, one_mulVec, sub_eq_zero] at h0
    refine ⟨((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ w, ?_⟩
    change B *ᵥ (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ w) = w
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← orthProj_def]
    exact h0.symm

/-- For full-column-rank `B`, $\|(I - P_B) w\|_2^2 = w^\top (I - P_B) w$
(Section IV, line 354). -/
theorem vecL2NormSq_orthComplProj_mulVec [DecidableEq n] {B : Matrix n d ℝ}
    (hB : Function.Injective B.mulVec) (w : n → ℝ) :
    vecL2NormSq (orthComplProj B *ᵥ w) = w ⬝ᵥ (orthComplProj B *ᵥ w) := by
  rw [← dotProduct_transpose_mul_self_mulVec, transpose_orthComplProj,
    orthComplProj_mul_orthComplProj hB]

/-- Connection between the Moore–Penrose row-space projector
$\Pi = (Z^\top)^\dagger Z^\top$ (Section II.D, line 201) and the orthogonal projector
$P_Z = Z (Z^\top Z)^{-1} Z^\top$ (Remark 1, line 281) for full-column-rank `Z`. -/
theorem pinv_mul_self_transpose_eq_orthProj {Z : Matrix n d ℝ}
    (hZ : Function.Injective Z.mulVec) :
    (Zᵀ).pinv * Zᵀ = orthProj Z := by
  classical
  have hpinv : (Zᵀ).pinv = Z.pinvᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Z.pinv_conjTranspose
  rw [hpinv, ← transpose_mul, ← orthProj_eq_mul_pinv hZ, transpose_orthProj]

/-- The gap metric $d_\infty(\mathrm{col}(U_1), \mathrm{col}(U_2)) := \|P_{U_1} - P_{U_2}\|_2$
between the column spaces of `U₁ : Matrix n d₁ ℝ` and `U₂ : Matrix n d₂ ℝ` in the Euclidean
operator norm (Section II.B, line 130). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gapMetric [DecidableEq n]
    (U₁ : Matrix n d₁ ℝ) (U₂ : Matrix n d₂ ℝ) : ℝ :=
  ‖orthProj U₁ - orthProj U₂‖

/-- Definitional expansion of `gapMetric`. -/
theorem gapMetric_def [DecidableEq n] (U₁ : Matrix n d₁ ℝ) (U₂ : Matrix n d₂ ℝ) :
    gapMetric U₁ U₂ = ‖orthProj U₁ - orthProj U₂‖ := rfl

/-- The gap metric from a matrix to itself is zero. -/
@[simp, grind =]
theorem gapMetric_self [DecidableEq n] (U : Matrix n d ℝ) : gapMetric U U = 0 := by
  simp [gapMetric]

/-- Symmetry of the gap metric. -/
theorem gapMetric_comm [DecidableEq n] (U₁ : Matrix n d₁ ℝ) (U₂ : Matrix n d₂ ℝ) :
    gapMetric U₁ U₂ = gapMetric U₂ U₁ := by
  rw [gapMetric_def, gapMetric_def, norm_sub_rev]

/-- Nonnegativity of the gap metric. -/
theorem gapMetric_nonneg [DecidableEq n] (U₁ : Matrix n d₁ ℝ) (U₂ : Matrix n d₂ ℝ) :
    0 ≤ gapMetric U₁ U₂ :=
  norm_nonneg _

/-- Triangle inequality for the gap metric. -/
theorem gapMetric_triangle [DecidableEq n] {d₃ : Type*} [Fintype d₃] [DecidableEq d₃]
    (U₁ : Matrix n d₁ ℝ) (U₂ : Matrix n d₂ ℝ) (U₃ : Matrix n d₃ ℝ) :
    gapMetric U₁ U₃ ≤ gapMetric U₁ U₂ + gapMetric U₂ U₃ :=
  norm_sub_le_norm_sub_add_norm_sub (orthProj U₁) (orthProj U₂) (orthProj U₃)

/-- Worst-case projection error bound (Section II.B, line 133): for every vector
`x : EuclideanSpace ℝ n`, the Euclidean distance between its orthogonal projections onto
$\mathrm{col}(U_1)$ and $\mathrm{col}(U_2)$ is at most `gapMetric U₁ U₂ * ‖x‖`. -/
theorem norm_orthProj_sub_orthProj_toEuclideanLin_le [DecidableEq n]
    (U₁ : Matrix n d₁ ℝ) (U₂ : Matrix n d₂ ℝ) (x : EuclideanSpace ℝ n) :
    ‖(orthProj U₁).toEuclideanLin x - (orthProj U₂).toEuclideanLin x‖ ≤
      gapMetric U₁ U₂ * ‖x‖ := by
  have h := (orthProj U₁ - orthProj U₂).l2_opNorm_mulVec x
  have heq : (EuclideanSpace.equiv n ℝ).symm ((orthProj U₁ - orthProj U₂) *ᵥ x.ofLp) =
      (orthProj U₁).toEuclideanLin x - (orthProj U₂).toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    change (orthProj U₁ - orthProj U₂) *ᵥ x.ofLp =
      orthProj U₁ *ᵥ x.ofLp - orthProj U₂ *ᵥ x.ofLp
    exact sub_mulVec (orthProj U₁) (orthProj U₂) x.ofLp
  rwa [heq, ← gapMetric_def] at h

/-- Universal upper bound on the gap metric: for any two full-column-rank matrices `U₁` and `U₂`,
$d_\infty(\mathrm{col}(U_1), \mathrm{col}(U_2)) = \|P_{U_1} - P_{U_2}\|_2 \le 1$. -/
theorem gapMetric_le_one [DecidableEq n] {U₁ : Matrix n d₁ ℝ} {U₂ : Matrix n d₂ ℝ}
    (hU₁ : Function.Injective U₁.mulVec) (hU₂ : Function.Injective U₂.mulVec) :
    gapMetric U₁ U₂ ≤ 1 := by
  set P₁ := orthProj U₁
  set P₂ := orthProj U₂
  have hP₁_sq : P₁ * P₁ = P₁ := orthProj_mul_orthProj hU₁
  have hP₂_sq : P₂ * P₂ = P₂ := orthProj_mul_orthProj hU₂
  have hP₁_tr : P₁ᵀ = P₁ := transpose_orthProj U₁
  have hP₂_tr : P₂ᵀ = P₂ := transpose_orthProj U₂
  have hid : (P₁ - P₂)ᵀ * (P₁ - P₂) + (1 - P₁ - P₂)ᵀ * (1 - P₁ - P₂) = 1 := by
    rw [transpose_sub, transpose_sub, transpose_sub, transpose_one, hP₁_tr, hP₂_tr]
    calc (P₁ - P₂) * (P₁ - P₂) + (1 - P₁ - P₂) * (1 - P₁ - P₂)
        = (P₁ * P₁ - P₁ * P₂ - P₂ * P₁ + P₂ * P₂) +
            (1 - P₁ - P₂ - P₁ + P₁ * P₁ + P₁ * P₂ - P₂ + P₂ * P₁ + P₂ * P₂) := by
          simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = 1 := by
          rw [hP₁_sq, hP₂_sq]
          abel
  rw [gapMetric_def, ← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hnorm_vec (y : EuclideanSpace ℝ n) : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hnorm_mat (M : Matrix n n ℝ) :
      ‖toEuclideanCLM (n := n) (𝕜 := ℝ) M x‖ ^ 2 = x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp) := by
    rw [hnorm_vec, ofLp_toEuclideanCLM, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      dotProduct_comm]
  have hsum : ‖toEuclideanCLM (n := n) (𝕜 := ℝ) (P₁ - P₂) x‖ ^ 2 +
      ‖toEuclideanCLM (n := n) (𝕜 := ℝ) (1 - P₁ - P₂) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hnorm_mat (P₁ - P₂), hnorm_mat (1 - P₁ - P₂), ← dotProduct_add, ← add_mulVec,
      hid, one_mulVec, ← hnorm_vec]
  linarith [sq_nonneg ‖toEuclideanCLM (n := n) (𝕜 := ℝ) (1 - P₁ - P₂) x‖]

private lemma one_le_gapMetric_of_card_lt [DecidableEq n] {U₁ : Matrix n d₁ ℝ}
    {U₂ : Matrix n d₂ ℝ} (hU₁ : Function.Injective U₁.mulVec)
    (hcard : Fintype.card d₂ < Fintype.card d₁) :
    1 ≤ gapMetric U₁ U₂ := by
  have hnot_inj : ¬ Function.Injective (U₂ᵀ * U₁).mulVecLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨z, hz_ker, hz_ne⟩ := hnot_inj
  rw [LinearMap.mem_ker, mulVecLin_apply] at hz_ker
  let v : n → ℝ := U₁ *ᵥ z
  have hv_ne : v ≠ 0 := fun hv0 ↦ hz_ne (hU₁ (by simpa [v] using hv0))
  have hP₁v : orthProj U₁ *ᵥ v = v := by
    change orthProj U₁ *ᵥ (U₁ *ᵥ z) = U₁ *ᵥ z
    rw [mulVec_mulVec, orthProj_mul_self hU₁]
  have hP₂v : orthProj U₂ *ᵥ v = 0 := by
    change (U₂ * (U₂ᵀ * U₂)⁻¹ * U₂ᵀ) *ᵥ (U₁ *ᵥ z) = 0
    have h1 : (U₂ * (U₂ᵀ * U₂)⁻¹ * U₂ᵀ) * U₁ = (U₂ * (U₂ᵀ * U₂)⁻¹) * (U₂ᵀ * U₁) := by
      simp only [Matrix.mul_assoc]
    rw [mulVec_mulVec, h1, ← mulVec_mulVec, hz_ker, mulVec_zero]
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) hx0)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hdiff : (orthProj U₁).toEuclideanLin x - (orthProj U₂).toEuclideanLin x = x := by
    apply WithLp.ofLp_injective 2
    change orthProj U₁ *ᵥ v - orthProj U₂ *ᵥ v = v
    rw [hP₁v, hP₂v, sub_zero]
  have hle := norm_orthProj_sub_orthProj_toEuclideanLin_le U₁ U₂ x
  rw [hdiff] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) hx_pos

/-- **Dimension-mismatch theorem for the gap metric** (Section II.B, line 134, and Remark 2,
line 333): if `U₁ : Matrix n d₁ ℝ` and `U₂ : Matrix n d₂ ℝ` have full column rank and different
column dimensions `Fintype.card d₁ ≠ Fintype.card d₂`, then
$d_\infty(\mathrm{col}(U_1), \mathrm{col}(U_2)) = \|P_{U_1} - P_{U_2}\|_2 = 1$. -/
theorem gapMetric_eq_one_of_card_ne [DecidableEq n] {U₁ : Matrix n d₁ ℝ} {U₂ : Matrix n d₂ ℝ}
    (hU₁ : Function.Injective U₁.mulVec) (hU₂ : Function.Injective U₂.mulVec)
    (hne : Fintype.card d₁ ≠ Fintype.card d₂) :
    gapMetric U₁ U₂ = 1 := by
  refine le_antisymm (gapMetric_le_one hU₁ hU₂) ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [gapMetric_comm]
    exact one_le_gapMetric_of_card_lt hU₂ hlt
  · exact one_le_gapMetric_of_card_lt hU₁ hgt

end OrthogonalProjections

/-! ### Section II.C: Behavioral Predictive Control as Weighted Projection -/

section BehavioralPredictiveControl

variable {n n_ini n_f d : Type*} [Fintype n] [Fintype n_ini] [Fintype n_f]
  [Fintype d] [DecidableEq d]

/-- The $W$-weighted squared Euclidean norm $\|v\|_W^2 = v^\top W v$ for `W : Matrix n n ℝ` and
`v : n → ℝ` (Section II.C, line 145). -/
@[expose, nolint defsWithUnderscore]
def weightedNormSq (W : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  dotProduct v (W *ᵥ v)

/-- Definitional formula for `weightedNormSq`. -/
theorem weightedNormSq_def (W : Matrix n n ℝ) (v : n → ℝ) :
    weightedNormSq W v = dotProduct v (W *ᵥ v) := rfl

/-- At `v = 0`, `weightedNormSq W 0 = 0`. -/
@[simp, grind =]
theorem weightedNormSq_zero (W : Matrix n n ℝ) :
    weightedNormSq W 0 = 0 := by
  simp [weightedNormSq]

/-- For the identity matrix `W = 1`, `weightedNormSq 1 v = vecL2NormSq v`. -/
@[simp, grind =]
theorem weightedNormSq_one [DecidableEq n] (v : n → ℝ) :
    weightedNormSq (1 : Matrix n n ℝ) v = vecL2NormSq v := by
  rw [weightedNormSq_def, one_mulVec, vecL2NormSq_eq_dotProduct]

/-- For a scalar multiple of the identity `c • 1`,
`weightedNormSq (c • 1) v = c * vecL2NormSq v`. -/
theorem weightedNormSq_smul_one [DecidableEq n] (c : ℝ) (v : n → ℝ) :
    weightedNormSq (c • (1 : Matrix n n ℝ)) v = c * vecL2NormSq v := by
  rw [weightedNormSq_def, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    vecL2NormSq_eq_dotProduct]

/-- For positive semidefinite `W`, `0 ≤ weightedNormSq W v`. -/
theorem weightedNormSq_nonneg_of_posSemidef {W : Matrix n n ℝ} (hW : W.PosSemidef) (v : n → ℝ) :
    0 ≤ weightedNormSq W v := by
  simpa [weightedNormSq_def] using hW.dotProduct_mulVec_nonneg v

/-- For positive definite `W`, `0 < weightedNormSq W v` for every nonzero `v ≠ 0`. -/
theorem weightedNormSq_pos_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef) {v : n → ℝ}
    (hv : v ≠ 0) : 0 < weightedNormSq W v := by
  simpa [weightedNormSq_def] using hW.dotProduct_mulVec_pos hv

/-- For positive definite `W`, `weightedNormSq W v = 0 ↔ v = 0`. -/
theorem weightedNormSq_eq_zero_iff_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef) {v : n → ℝ} :
    weightedNormSq W v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact (weightedNormSq_pos_of_posDef hW hv).ne' h

/-- Quadratic expansion $\|u + v\|_W^2 = \|u\|_W^2 + 2 u^\top W v + \|v\|_W^2$ for symmetric `W`. -/
theorem weightedNormSq_add {W : Matrix n n ℝ} (hW : W.IsSymm) (u v : n → ℝ) :
    weightedNormSq W (u + v) =
      weightedNormSq W u + 2 * dotProduct u (W *ᵥ v) + weightedNormSq W v := by
  have hsymm : dotProduct v (W *ᵥ u) = dotProduct u (W *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hW.eq, dotProduct_comm]
  simp only [weightedNormSq_def, mulVec_add, add_dotProduct, dotProduct_add, hsymm]
  ring

/-- The future tracking cost
$J(w_{\mathrm{f}}) = \|w_{\mathrm{f}} - w_{\mathrm{ref}}\|_{W_{\mathrm{f}}}^2$
combined with the initial-trajectory slack penalty $\lambda_\sigma \|\sigma\|_2^2$ in the behavioral
predictive control Problem (1) (`eq:behavioral_control`, lines 143, 155–158). -/
@[expose, nolint defsWithUnderscore]
noncomputable def behavioralControlCost (W_f : Matrix n_f n_f ℝ) (w_ref : n_f → ℝ)
    (lambda_sigma : ℝ) (w_f : n_f → ℝ) (sigma : n_ini → ℝ) : ℝ :=
  weightedNormSq W_f (w_f - w_ref) + lambda_sigma * vecL2NormSq sigma

/-- The block-diagonal weighting matrix $W = \mathrm{diag}(\lambda_\sigma I, W_{\mathrm{f}})$
combining the initial slack weight $\lambda_\sigma I$ and the future tracking weight
$W_{\mathrm{f}}$ in Problem (2) (`eq:behavioral_control_proj`, lines 164–168). -/
@[expose, nolint defsWithUnderscore]
def behavioralWeightMatrix [DecidableEq n_ini] (lambda_sigma : ℝ)
    (W_f : Matrix n_f n_f ℝ) :
    Matrix (n_ini ⊕ n_f) (n_ini ⊕ n_f) ℝ :=
  fromBlocks (lambda_sigma • 1) 0 0 W_f

/-- **Equivalence of behavioral predictive control Problem (1) and weighted projection Problem (2)**
(Section II.C, lines 155–168): under the slack constraint $w_{\mathrm{ini}} = \hat{w}_{\mathrm{ini}}
+ \sigma$, the cost of Problem (1) for $w = \begin{bmatrix} w_{\mathrm{ini}} \\ w_{\mathrm{f}}
\end{bmatrix}$ equals the $W$-weighted squared distance
$\left\|w - \begin{bmatrix} \hat{w}_{\mathrm{ini}} \\ w_{\mathrm{ref}} \end{bmatrix}\right\|_W^2$
of Problem (2). -/
theorem behavioralControlCost_eq_weightedNormSq [DecidableEq n_ini] (W_f : Matrix n_f n_f ℝ)
    (w_ini_hat w_ini sigma : n_ini → ℝ) (w_ref w_f : n_f → ℝ) (lambda_sigma : ℝ)
    (hslack : w_ini = w_ini_hat + sigma) :
    behavioralControlCost W_f w_ref lambda_sigma w_f sigma =
      weightedNormSq (behavioralWeightMatrix lambda_sigma W_f)
        (Sum.elim w_ini w_f - Sum.elim w_ini_hat w_ref) := by
  have hsub : Sum.elim w_ini w_f - Sum.elim w_ini_hat w_ref =
      Sum.elim sigma (w_f - w_ref) := by
    ext (i | j) <;> simp [hslack]
  rw [hsub, weightedNormSq_def, behavioralWeightMatrix, fromBlocks_mulVec]
  have hcomp_l : (Sum.elim sigma (w_f - w_ref) ∘ Sum.inl) = sigma := rfl
  have hcomp_r : (Sum.elim sigma (w_f - w_ref) ∘ Sum.inr) = w_f - w_ref := rfl
  rw [hcomp_l, hcomp_r, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, behavioralControlCost,
    weightedNormSq_def, vecL2NormSq_def]
  rw [Finset.mul_sum]
  have hsq : (∑ x : n_ini, lambda_sigma * sigma x ^ 2) =
      ∑ x : n_ini, sigma x * (lambda_sigma * sigma x) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq, add_comm]

/-- The explicit stage-sum future tracking cost from Section II.C (line 143):
$$J(w_{\mathrm{f}}) = \sum_{i} \left(\|y_i - y_{\mathrm{ref}}\|_Q^2 +
  \|u_i - u_{\mathrm{ref}}\|_R^2\right),$$
for symmetric positive definite stage weights $Q \in \mathbb{R}^{p \times p}$ and
$R \in \mathbb{R}^{m \times m}$. -/
@[expose, nolint defsWithUnderscore]
def stageTrackingCost {T_f m p : Type*} [Fintype T_f] [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (u_ref : m → ℝ) (y_ref : p → ℝ)
    (u : T_f → m → ℝ) (y : T_f → p → ℝ) : ℝ :=
  ∑ i : T_f, (weightedNormSq Q (y i - y_ref) + weightedNormSq R (u i - u_ref))

/-- The block-diagonal future weighting matrix $W_{\mathrm{f}} = \mathrm{diag}(I_{T_{\mathrm{f}}}
\otimes R, I_{T_{\mathrm{f}}} \otimes Q)$ built from $R$ and $Q$ (Section II.C, line 168). -/
@[expose, nolint defsWithUnderscore]
def stageWeightMatrix {T_f m p : Type*} [DecidableEq T_f]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) :
    Matrix ((m × T_f) ⊕ (p × T_f)) ((m × T_f) ⊕ (p × T_f)) ℝ :=
  fromBlocks (blockDiagonal fun _ : T_f ↦ R) 0 0 (blockDiagonal fun _ : T_f ↦ Q)

private lemma dotProduct_blockDiagonal_const {T_f K : Type*} [Fintype T_f] [DecidableEq T_f]
    [Fintype K] (M : Matrix K K ℝ) (v : T_f → K → ℝ) :
    (fun kt : K × T_f ↦ v kt.2 kt.1) ⬝ᵥ
      ((blockDiagonal fun _ : T_f ↦ M) *ᵥ fun kt : K × T_f ↦ v kt.2 kt.1) =
    ∑ t : T_f, weightedNormSq M (v t) := by
  simp only [dotProduct, mulVec, blockDiagonal_apply, Fintype.sum_prod_type, weightedNormSq_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

/-- **Equivalence of the stage-sum tracking cost $J(w_{\mathrm{f}})$ and the block-diagonal
weighted norm $\|w_{\mathrm{f}} - w_{\mathrm{ref}}\|_{W_{\mathrm{f}}}^2$**
(Section II.C, lines 143 and 168). -/
theorem stageTrackingCost_eq_weightedNormSq {T_f m p : Type*}
    [Fintype T_f] [DecidableEq T_f] [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (u_ref : m → ℝ) (y_ref : p → ℝ)
    (u : T_f → m → ℝ) (y : T_f → p → ℝ) :
    stageTrackingCost Q R u_ref y_ref u y =
      weightedNormSq (stageWeightMatrix Q R)
        (Sum.elim (fun mt : m × T_f ↦ u mt.2 mt.1) (fun pt : p × T_f ↦ y pt.2 pt.1) -
          Sum.elim (fun mt : m × T_f ↦ u_ref mt.1) (fun pt : p × T_f ↦ y_ref pt.1)) := by
  have hsub :
      Sum.elim (fun mt : m × T_f ↦ u mt.2 mt.1) (fun pt : p × T_f ↦ y pt.2 pt.1) -
          Sum.elim (fun mt : m × T_f ↦ u_ref mt.1) (fun pt : p × T_f ↦ y_ref pt.1) =
        Sum.elim (fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1)
          (fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1) := by
    ext (⟨a, t⟩ | ⟨b, t⟩) <;> simp
  rw [hsub, weightedNormSq_def, stageWeightMatrix, fromBlocks_mulVec]
  have hcomp_l :
      (Sum.elim (fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1)
          (fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1) ∘ Sum.inl) =
        fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1 := rfl
  have hcomp_r :
      (Sum.elim (fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1)
          (fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1) ∘ Sum.inr) =
        fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1 := rfl
  rw [hcomp_l, hcomp_r, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  have hsplit :
      (Sum.elim (fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1)
          (fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1)) ⬝ᵥ
        Sum.elim ((blockDiagonal fun _ : T_f ↦ R) *ᵥ fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1)
          ((blockDiagonal fun _ : T_f ↦ Q) *ᵥ fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1) =
      (fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1) ⬝ᵥ
        ((blockDiagonal fun _ : T_f ↦ R) *ᵥ fun mt : m × T_f ↦ (u mt.2 - u_ref) mt.1) +
      (fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1) ⬝ᵥ
        ((blockDiagonal fun _ : T_f ↦ Q) *ᵥ fun pt : p × T_f ↦ (y pt.2 - y_ref) pt.1) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hsplit, dotProduct_blockDiagonal_const R (fun t ↦ u t - u_ref),
    dotProduct_blockDiagonal_const Q (fun t ↦ y t - y_ref),
    ← Finset.sum_add_distrib, stageTrackingCost]
  exact Finset.sum_congr rfl fun t _ ↦ add_comm _ _

private lemma posDef_fromBlocks_diag {a b : Type*} [Finite a] [Finite b]
    {A : Matrix a a ℝ} {B : Matrix b b ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite a
  have := Fintype.ofFinite b
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by
      simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
        hA.isHermitian.eq, hB.isHermitian.eq],
    fun v hv ↦ ?_⟩
  rw [star_trivial, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  have hsum : v ⬝ᵥ Sum.elim (A *ᵥ (v ∘ Sum.inl)) (B *ᵥ (v ∘ Sum.inr)) =
      (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hsum]
  have hnn1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) :=
    hA.posSemidef.dotProduct_mulVec_nonneg _
  have hnn2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) :=
    hB.posSemidef.dotProduct_mulVec_nonneg _
  by_cases h1 : v ∘ Sum.inl = 0
  · have h2 : v ∘ Sum.inr ≠ 0 := fun h2 ↦ hv <| by
      ext (i | j)
      · exact congrFun h1 i
      · exact congrFun h2 j
    have hpos : 0 < (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
      simpa [star_trivial] using hB.dotProduct_mulVec_pos h2
    linarith
  · have hpos : 0 < (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos h1
    linarith

private lemma posDef_blockDiagonal_const {T_f K : Type*} [Finite T_f] [DecidableEq T_f]
    [Finite K] {M : Matrix K K ℝ} (hM : M.PosDef) :
    (blockDiagonal fun _ : T_f ↦ M).PosDef := by
  have := Fintype.ofFinite T_f
  have := Fintype.ofFinite K
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by
      rw [IsHermitian, blockDiagonal_conjTranspose]
      congr 1; funext _; exact hM.isHermitian.eq,
    fun v hv ↦ ?_⟩
  rw [star_trivial]
  have heq : v ⬝ᵥ ((blockDiagonal fun _ : T_f ↦ M) *ᵥ v) =
      ∑ t : T_f, (fun k ↦ v (k, t)) ⬝ᵥ (M *ᵥ fun k ↦ v (k, t)) := by
    simp only [dotProduct, mulVec, blockDiagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  rw [heq]
  have hne : ∃ t : T_f, (fun k : K ↦ v (k, t)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext ⟨k, t⟩
    exact congrFun (hall t) k
  obtain ⟨t₀, ht₀⟩ := hne
  exact Finset.sum_pos'
    (fun t _ ↦ hM.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨t₀, Finset.mem_univ t₀, by simpa [star_trivial] using hM.dotProduct_mulVec_pos ht₀⟩

/-- When $Q \succ 0$ and $R \succ 0$, the block-diagonal future weight matrix
`stageWeightMatrix Q R` is symmetric positive definite (Section II.C, line 168). -/
theorem posDef_stageWeightMatrix {T_f m p : Type*}
    [Finite T_f] [DecidableEq T_f] [Finite m] [Finite p]
    {Q : Matrix p p ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) :
    (stageWeightMatrix (T_f := T_f) Q R).PosDef :=
  posDef_fromBlocks_diag (posDef_blockDiagonal_const hR) (posDef_blockDiagonal_const hQ)

omit [Fintype n_ini] [Fintype n_f] in
/-- When $\lambda_\sigma > 0$ and $W_{\mathrm{f}} \succ 0$, the full behavioral weighting matrix
$W = \mathrm{diag}(\lambda_\sigma I, W_{\mathrm{f}})$ is symmetric positive definite
(Section II.C, line 168). -/
theorem posDef_behavioralWeightMatrix [Finite n_ini] [Finite n_f] [DecidableEq n_ini]
    {lambda_sigma : ℝ} {W_f : Matrix n_f n_f ℝ} (hlam : 0 < lambda_sigma) (hWf : W_f.PosDef) :
    (behavioralWeightMatrix (n_ini := n_ini) lambda_sigma W_f).PosDef :=
  posDef_fromBlocks_diag ((Matrix.PosDef.one (n := n_ini) (R := ℝ)).smul hlam) hWf

/-- The $W$-weighted behavioral projector $P_B^W := B (B^\top W B)^{-1} B^\top$ onto
$\mathcal{B}_L = \mathrm{col}(B)$ (Section II.C, line 172). -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedProj (B : Matrix n d ℝ) (W : Matrix n n ℝ) : Matrix n n ℝ :=
  B * (Bᵀ * W * B)⁻¹ * Bᵀ

/-- Definitional expansion of `weightedProj`. -/
theorem weightedProj_def (B : Matrix n d ℝ) (W : Matrix n n ℝ) :
    weightedProj B W = B * (Bᵀ * W * B)⁻¹ * Bᵀ := rfl

/-- At `W = 1`, `weightedProj B 1` reduces to the unweighted orthogonal projector `orthProj B`. -/
@[simp, grind =]
theorem weightedProj_one [DecidableEq n] (B : Matrix n d ℝ) :
    weightedProj B 1 = orthProj B := by
  simp [weightedProj_def, orthProj_def]

/-- When `W` is symmetric, `weightedProj B W` is symmetric: $(P_B^W)^\top = P_B^W$. -/
theorem transpose_weightedProj (B : Matrix n d ℝ) {W : Matrix n n ℝ} (hW : W.IsSymm) :
    (weightedProj B W)ᵀ = weightedProj B W := by
  have hBWB : (Bᵀ * W * B).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hW.eq, Matrix.mul_assoc]
  calc (weightedProj B W)ᵀ
      = B * ((Bᵀ * W * B)ᵀ)⁻¹ * Bᵀ := by
        simp only [weightedProj_def, transpose_mul, transpose_transpose,
          transpose_nonsing_inv, Matrix.mul_assoc]
    _ = weightedProj B W := by rw [hBWB.eq, weightedProj_def]

/-- When `W` is positive definite and `B` has full column rank, the reduced weight matrix
$W_B = B^\top W B$ is positive definite. -/
theorem posDef_transpose_mul_posDef_mul {d' : Type*} [Fintype d']
    {B : Matrix n d' ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) :
    (Bᵀ * W * B).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hW.conjTranspose_mul_mul_same hB

/-- When `W` is positive definite and `B` has full column rank, $B^\top W B$ is invertible. -/
theorem isUnit_transpose_mul_posDef_mul {B : Matrix n d ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) :
    IsUnit (Bᵀ * W * B) :=
  (posDef_transpose_mul_posDef_mul hW hB).isUnit

/-- When `W` is positive definite and `B` has full column rank, the oblique projector
$P_B^W W$ fixes the basis columns: $(P_B^W W) B = B$. -/
theorem weightedProj_mul_weight_mul_self {B : Matrix n d ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) :
    weightedProj B W * W * B = B := by
  have hdet : IsUnit (Bᵀ * W * B).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_posDef_mul hW hB)
  calc weightedProj B W * W * B
      = B * ((Bᵀ * W * B)⁻¹ * (Bᵀ * W * B)) := by simp only [weightedProj_def, Matrix.mul_assoc]
    _ = B := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- When `W` is positive definite and `B` has full column rank, $P_B^W W$ is idempotent:
$(P_B^W W)^2 = P_B^W W$. -/
theorem weightedProj_mul_weight_idempotent {B : Matrix n d ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) :
    (weightedProj B W * W) * (weightedProj B W * W) = weightedProj B W * W := by
  calc (weightedProj B W * W) * (weightedProj B W * W)
      = (weightedProj B W * W * B) * (Bᵀ * W * B)⁻¹ * Bᵀ * W := by
        simp only [weightedProj_def, Matrix.mul_assoc]
    _ = weightedProj B W * W := by
        rw [weightedProj_mul_weight_mul_self hW hB, weightedProj_def]

/-- Optimal coordinate vector $z^\star = (B^\top W B)^{-1} B^\top W w_0 \in \mathbb{R}^d$ for the
unconstrained behavioral projection problem (2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def behavioralOptCoeff (B : Matrix n d ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ) :
    d → ℝ :=
  ((Bᵀ * W * B)⁻¹ * Bᵀ * W) *ᵥ w₀

/-- The closed-form unconstrained optimal behavioral trajectory
$w^\star_{\mathcal{B}} = P_B^W W w_0$ of Problem (2) when $\mathcal{C} = \mathbb{R}^{qL}$
(Section II.C, line 171). -/
@[expose, nolint defsWithUnderscore]
noncomputable def behavioralOptTraj (B : Matrix n d ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ) :
    n → ℝ :=
  (weightedProj B W * W) *ᵥ w₀

/-- Definitional expansion of `behavioralOptTraj`. -/
theorem behavioralOptTraj_def (B : Matrix n d ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ) :
    behavioralOptTraj B W w₀ = (weightedProj B W * W) *ᵥ w₀ := rfl

/-- `behavioralOptTraj B W w₀` equals `B *ᵥ behavioralOptCoeff B W w₀`, hence belongs to the
behavior $\mathcal{B}_L = \mathrm{col}(B)$. -/
theorem behavioralOptTraj_eq_mulVec_coeff (B : Matrix n d ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ) :
    behavioralOptTraj B W w₀ = B *ᵥ behavioralOptCoeff B W w₀ := by
  simp only [behavioralOptTraj, behavioralOptCoeff, weightedProj_def, ← mulVec_mulVec,
    Matrix.mul_assoc]

/-- `behavioralOptTraj B W w₀` lies in `behaviorSubspace B`. -/
theorem behavioralOptTraj_mem_behaviorSubspace (B : Matrix n d ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) : behavioralOptTraj B W w₀ ∈ behaviorSubspace B :=
  ⟨behavioralOptCoeff B W w₀, (behavioralOptTraj_eq_mulVec_coeff B W w₀).symm⟩

/-- Normal equation for `behavioralOptTraj`: when $W \succ 0$ and $B$ has full column rank,
$B^\top W (w^\star_{\mathcal{B}} - w_0) = 0$. -/
theorem transpose_mul_weight_mulVec_behavioralOptTraj_sub {B : Matrix n d ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) (w₀ : n → ℝ) :
    (Bᵀ * W) *ᵥ (behavioralOptTraj B W w₀ - w₀) = 0 := by
  have hdet : IsUnit (Bᵀ * W * B).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_posDef_mul hW hB)
  have hmul : (Bᵀ * W) * (weightedProj B W * W) = Bᵀ * W := by
    calc (Bᵀ * W) * (weightedProj B W * W)
        = ((Bᵀ * W * B) * (Bᵀ * W * B)⁻¹) * Bᵀ * W := by
          simp only [weightedProj_def, Matrix.mul_assoc]
      _ = Bᵀ * W := by rw [mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [mulVec_sub, behavioralOptTraj_def, mulVec_mulVec, hmul, sub_self]

/-- **Pythagorean decomposition for the unconstrained behavioral projection Problem (2)**
(Section II.C, lines 163–172): for $W \succ 0$, full-column-rank $B$, and any candidate
trajectory $B z \in \mathcal{B}_L$,
$$\|B z - w_0\|_W^2 = \|w^\star_{\mathcal{B}} - w_0\|_W^2 +
  \|B z - w^\star_{\mathcal{B}}\|_W^2.$$ -/
theorem weightedNormSq_mulVec_sub_eq_add {B : Matrix n d ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) (w₀ : n → ℝ) (z : d → ℝ) :
    weightedNormSq W (B *ᵥ z - w₀) =
      weightedNormSq W (behavioralOptTraj B W w₀ - w₀) +
        weightedNormSq W (B *ᵥ z - behavioralOptTraj B W w₀) := by
  set wStar := behavioralOptTraj B W w₀
  set zStar := behavioralOptCoeff B W w₀
  have hW_symm : W.IsSymm := by simpa [IsSymm] using hW.isHermitian
  have hwStar : wStar = B *ᵥ zStar := behavioralOptTraj_eq_mulVec_coeff B W w₀
  have hsplit : B *ᵥ z - w₀ = (wStar - w₀) + B *ᵥ (z - zStar) := by
    rw [hwStar, mulVec_sub]; abel
  have horth : dotProduct (wStar - w₀) (W *ᵥ (B *ᵥ (z - zStar))) = 0 := by
    have h1 : dotProduct (wStar - w₀) (W *ᵥ (B *ᵥ (z - zStar))) =
        dotProduct (z - zStar) ((Bᵀ * W) *ᵥ (wStar - w₀)) := by
      rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_mul,
        hW_symm.eq, dotProduct_comm]
    rw [h1, transpose_mul_weight_mulVec_behavioralOptTraj_sub hW hB w₀, dotProduct_zero]
  rw [hsplit, weightedNormSq_add hW_symm, horth, mul_zero, add_zero,
    hwStar, ← mulVec_sub]

/-- **Unique global optimality of $w^\star_{\mathcal{B}} = P_B^W W w_0$ for unconstrained
Problem (2)** (Section II.C, lines 163–172): when $W \succ 0$ and $B$ has full column rank, a
trajectory $w \in \mathcal{B}_L$ minimizes $\|w - w_0\|_W^2$ over $\mathcal{B}_L$ if and only if
$w = w^\star_{\mathcal{B}}$. -/
theorem isMinOn_behavioralProj_iff {B : Matrix n d ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) (w₀ : n → ℝ)
    {w : n → ℝ} (hw : w ∈ behaviorSubspace B) :
    IsMinOn (fun v : n → ℝ ↦ weightedNormSq W (v - w₀)) (behaviorSubspace B) w ↔
      w = behavioralOptTraj B W w₀ := by
  obtain ⟨z, rfl⟩ := mem_behaviorSubspace_iff.mp hw
  rw [isMinOn_iff]
  constructor
  · intro hmin
    have hle := hmin (behavioralOptTraj B W w₀) (behavioralOptTraj_mem_behaviorSubspace B W w₀)
    change weightedNormSq W (B *ᵥ z - w₀) ≤
      weightedNormSq W (behavioralOptTraj B W w₀ - w₀) at hle
    rw [weightedNormSq_mulVec_sub_eq_add hW hB w₀ z] at hle
    have hnonneg :=
      weightedNormSq_nonneg_of_posSemidef hW.posSemidef (B *ᵥ z - behavioralOptTraj B W w₀)
    have hzero : weightedNormSq W (B *ᵥ z - behavioralOptTraj B W w₀) = 0 := by linarith
    exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff_of_posDef hW).mp hzero)
  · rintro h_eq v hv
    obtain ⟨z', rfl⟩ := mem_behaviorSubspace_iff.mp hv
    change weightedNormSq W (B *ᵥ z - w₀) ≤ weightedNormSq W (B *ᵥ z' - w₀)
    rw [h_eq, weightedNormSq_mulVec_sub_eq_add hW hB w₀ z']
    linarith [weightedNormSq_nonneg_of_posSemidef hW.posSemidef
      (B *ᵥ z' - behavioralOptTraj B W w₀)]

end BehavioralPredictiveControl

/-! ### Section II.D: Data-Driven Predictive Control (DeePC) and Lemma 1 -/

section DataDrivenPredictiveControl

variable {n D : Type*} [Fintype n] [Fintype D] [DecidableEq D]

/-- The unconstrained regularized DeePC objective
$\|H g - w_0\|_W^2 + \lambda_g \|g\|_2^2$ obtained by substituting the data-consistency constraint
$H g = \begin{bmatrix} \hat{w}_{\mathrm{ini}} + \sigma \\ w_{\mathrm{f}} \end{bmatrix}$ into the
cost of Problem (4) (`eq:DeePC`, lines 189–193 and proof of Lemma 1, line 219). -/
@[expose, nolint defsWithUnderscore]
noncomputable def deePCObjective (H : Matrix n D ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ)
    (lambda_g : ℝ) (g : D → ℝ) : ℝ :=
  weightedNormSq W (H *ᵥ g - w₀) + lambda_g * vecL2NormSq g

/-- Definitional formula for `deePCObjective`. -/
theorem deePCObjective_def {D' : Type*} [Fintype D'] (H : Matrix n D' ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (lambda_g : ℝ) (g : D' → ℝ) :
    deePCObjective H W w₀ lambda_g g =
      weightedNormSq W (H *ᵥ g - w₀) + lambda_g * vecL2NormSq g := rfl

/-- The regularized DeePC normal matrix $H^\top W H + \lambda_g I \in \mathbb{R}^{D \times D}$
is symmetric positive definite whenever $W \succ 0$ and $\lambda_g > 0$. -/
theorem posDef_transpose_mul_weight_mul_self_add_smul {D' : Type*} [DecidableEq D']
    {H : Matrix n D' ℝ} {W : Matrix n n ℝ} {lambda_g : ℝ}
    (hW : W.PosDef) (hlambda : 0 < lambda_g) :
    (Hᵀ * W * H + lambda_g • (1 : Matrix D' D' ℝ)).PosDef := by
  have h1 : (Hᵀ * W * H).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hW.posSemidef.conjTranspose_mul_mul_same H
  have h2 : (lambda_g • (1 : Matrix D' D' ℝ)).PosDef :=
    (Matrix.PosDef.one (n := D') (R := ℝ)).smul hlambda
  exact Matrix.PosDef.posSemidef_add h1 h2

/-- When $W \succ 0$ and $\lambda_g > 0$, the regularized DeePC normal matrix
$H^\top W H + \lambda_g I$ is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_weight_mul_self_add_smul {H : Matrix n D ℝ} {W : Matrix n n ℝ}
    {lambda_g : ℝ} (hW : W.PosDef) (hlambda : 0 < lambda_g) :
    IsUnit (Hᵀ * W * H + lambda_g • (1 : Matrix D D ℝ)) :=
  (posDef_transpose_mul_weight_mul_self_add_smul hW hlambda).isUnit

/-- The closed-form optimal DeePC weight vector
$g^\star = (H^\top W H + \lambda_g I)^{-1} H^\top W w_0$ from **Lemma 1** (`lemma:DeePC`,
lines 211–213). -/
@[expose, nolint defsWithUnderscore]
noncomputable def deePCOptG (H : Matrix n D ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ)
    (lambda_g : ℝ) : D → ℝ :=
  ((Hᵀ * W * H + lambda_g • 1)⁻¹ * Hᵀ * W) *ᵥ w₀

/-- Definitional expansion of `deePCOptG`. -/
theorem deePCOptG_def (H : Matrix n D ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ) (lambda_g : ℝ) :
    deePCOptG H W w₀ lambda_g = ((Hᵀ * W * H + lambda_g • 1)⁻¹ * Hᵀ * W) *ᵥ w₀ := rfl

/-- The closed-form optimal DeePC trajectory
$w^\star_{\mathrm{DeePC}} = H (H^\top W H + \lambda_g I)^{-1} H^\top W w_0$ from **Lemma 1**
(`lemma:DeePC`, lines 208–210). -/
@[expose, nolint defsWithUnderscore]
noncomputable def deePCOptTraj (H : Matrix n D ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ)
    (lambda_g : ℝ) : n → ℝ :=
  (H * (Hᵀ * W * H + lambda_g • 1)⁻¹ * Hᵀ * W) *ᵥ w₀

/-- Definitional expansion of `deePCOptTraj`. -/
theorem deePCOptTraj_def (H : Matrix n D ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ) (lambda_g : ℝ) :
    deePCOptTraj H W w₀ lambda_g = (H * (Hᵀ * W * H + lambda_g • 1)⁻¹ * Hᵀ * W) *ᵥ w₀ := rfl

/-- The optimal DeePC trajectory satisfies $w^\star_{\mathrm{DeePC}} = H g^\star$. -/
theorem deePCOptTraj_eq_mulVec_deePCOptG (H : Matrix n D ℝ) (W : Matrix n n ℝ) (w₀ : n → ℝ)
    (lambda_g : ℝ) :
    deePCOptTraj H W w₀ lambda_g = H *ᵥ deePCOptG H W w₀ lambda_g := by
  simp only [deePCOptTraj, deePCOptG, ← mulVec_mulVec, Matrix.mul_assoc]

/-- First-order optimality (normal equation) for `deePCOptG`: when $W \succ 0$ and $\lambda_g > 0$,
$(H^\top W H + \lambda_g I) g^\star = (H^\top W) w_0$. -/
theorem normal_eq_deePCOptG (H : Matrix n D ℝ) {W : Matrix n n ℝ} {lambda_g : ℝ}
    (hW : W.PosDef) (hlambda : 0 < lambda_g) (w₀ : n → ℝ) :
    (Hᵀ * W * H + lambda_g • 1) *ᵥ deePCOptG H W w₀ lambda_g = (Hᵀ * W) *ᵥ w₀ := by
  have hdet : IsUnit (Hᵀ * W * H + lambda_g • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_weight_mul_self_add_smul hW hlambda)
  have hmul : (Hᵀ * W * H + lambda_g • 1) * ((Hᵀ * W * H + lambda_g • 1)⁻¹ * Hᵀ * W) =
      Hᵀ * W := by
    calc (Hᵀ * W * H + lambda_g • 1) * ((Hᵀ * W * H + lambda_g • 1)⁻¹ * Hᵀ * W)
        = ((Hᵀ * W * H + lambda_g • 1) * (Hᵀ * W * H + lambda_g • 1)⁻¹) * Hᵀ * W := by
          simp only [Matrix.mul_assoc]
      _ = Hᵀ * W := by rw [mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [deePCOptG_def, mulVec_mulVec, hmul]

/-- Exact completion of squares for the unconstrained DeePC objective (proof of Lemma 1,
lines 217–223): for $W \succ 0$, $\lambda_g > 0$, and every $g \in \mathbb{R}^D$,
$$\mathcal{J}_{\mathrm{DeePC}}(g) = \mathcal{J}_{\mathrm{DeePC}}(g^\star) +
\|g - g^\star\|_{H^\top W H + \lambda_g I}^2.$$ -/
theorem deePCObjective_eq_add_weightedNormSq_sub {H : Matrix n D ℝ} {W : Matrix n n ℝ}
    {lambda_g : ℝ} (hW : W.PosDef) (hlambda : 0 < lambda_g) (w₀ : n → ℝ) (g : D → ℝ) :
    deePCObjective H W w₀ lambda_g g =
      deePCObjective H W w₀ lambda_g (deePCOptG H W w₀ lambda_g) +
        weightedNormSq (Hᵀ * W * H + lambda_g • 1) (g - deePCOptG H W w₀ lambda_g) := by
  set gStar := deePCOptG H W w₀ lambda_g
  set d := g - gStar
  have hW_symm : W.IsSymm := by simpa [IsSymm] using hW.isHermitian
  have hg : g = gStar + d := (add_sub_cancel gStar g).symm
  have hW_add : weightedNormSq W (H *ᵥ g - w₀) =
      weightedNormSq W (H *ᵥ gStar - w₀) +
        2 * dotProduct d ((Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀)) +
        weightedNormSq (Hᵀ * W * H) d := by
    have hsplit : H *ᵥ g - w₀ = (H *ᵥ gStar - w₀) + H *ᵥ d := by
      rw [hg, mulVec_add]; abel
    have hcross : dotProduct (H *ᵥ gStar - w₀) (W *ᵥ (H *ᵥ d)) =
        dotProduct d ((Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀)) := by
      rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_mul,
        hW_symm.eq, dotProduct_comm]
    have hquad : weightedNormSq W (H *ᵥ d) = weightedNormSq (Hᵀ * W * H) d := by
      rw [weightedNormSq_def, weightedNormSq_def, dotProduct_mulVec, ← mulVec_transpose,
        hW_symm.eq, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
        dotProduct_comm]
    rw [hsplit, weightedNormSq_add hW_symm, hcross, hquad]
  have hL2_add : vecL2NormSq g = vecL2NormSq gStar + 2 * dotProduct d gStar + vecL2NormSq d := by
    rw [hg, vecL2NormSq_add, dotProduct_comm gStar d]
  have hgrad : (Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀) + lambda_g • gStar = 0 := by
    have h1 : (Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀) =
        (Hᵀ * W * H) *ᵥ gStar - (Hᵀ * W) *ᵥ w₀ := by
      rw [mulVec_sub, mulVec_mulVec]
    have hnorm := normal_eq_deePCOptG H hW hlambda w₀
    simp only [add_mulVec, smul_mulVec, one_mulVec] at hnorm
    rw [h1, sub_add_eq_add_sub, hnorm, sub_self]
  have hcross_zero : dotProduct d ((Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀)) +
      lambda_g * dotProduct d gStar = 0 := by
    have h := congrArg (dotProduct d) hgrad
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using h
  have hquad_comb : weightedNormSq (Hᵀ * W * H) d + lambda_g * vecL2NormSq d =
      weightedNormSq (Hᵀ * W * H + lambda_g • 1) d := by
    simp only [weightedNormSq_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, vecL2NormSq_eq_dotProduct]
  rw [deePCObjective_def, deePCObjective_def, hW_add, hL2_add, ← hquad_comb]
  linear_combination 2 * hcross_zero

/-- **Lemma 1 (`lemma:DeePC`, Section II.D, lines 205–224)**:
In the absence of trajectory constraints ($\mathcal{C} = \mathbb{R}^{qL}$), for any symmetric
positive definite weight matrix $W \succ 0$ and regularization weight $\lambda_g > 0$:
1. $w^\star_{\mathrm{DeePC}} = H g^\star$;
2. $g^\star = (H^\top W H + \lambda_g I)^{-1} H^\top W w_0$ is the unique global minimizer of the
   unconstrained DeePC problem (4);
3. For every $g \neq g^\star$, the DeePC cost at $g$ is strictly larger than at $g^\star$. -/
theorem lemma_deePC {H : Matrix n D ℝ} {W : Matrix n n ℝ} {lambda_g : ℝ}
    (hW : W.PosDef) (hlambda : 0 < lambda_g) (w₀ : n → ℝ) :
    deePCOptTraj H W w₀ lambda_g = H *ᵥ deePCOptG H W w₀ lambda_g ∧
      (∀ g : D → ℝ,
        IsMinOn (deePCObjective H W w₀ lambda_g) Set.univ g ↔
          g = deePCOptG H W w₀ lambda_g) ∧
      (∀ g : D → ℝ, g ≠ deePCOptG H W w₀ lambda_g →
        deePCObjective H W w₀ lambda_g (deePCOptG H W w₀ lambda_g) <
          deePCObjective H W w₀ lambda_g g) := by
  have hPD : (Hᵀ * W * H + lambda_g • (1 : Matrix D D ℝ)).PosDef :=
    posDef_transpose_mul_weight_mul_self_add_smul hW hlambda
  refine ⟨deePCOptTraj_eq_mulVec_deePCOptG H W w₀ lambda_g, fun g ↦ ?_, fun g hne ↦ ?_⟩
  · rw [isMinOn_univ_iff]
    constructor
    · intro hmin
      have hle := hmin (deePCOptG H W w₀ lambda_g)
      rw [deePCObjective_eq_add_weightedNormSq_sub hW hlambda w₀ g] at hle
      have hnn :=
        weightedNormSq_nonneg_of_posSemidef hPD.posSemidef (g - deePCOptG H W w₀ lambda_g)
      have hzero : weightedNormSq (Hᵀ * W * H + lambda_g • 1)
          (g - deePCOptG H W w₀ lambda_g) = 0 := by linarith
      exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff_of_posDef hPD).mp hzero)
    · rintro rfl g'
      rw [deePCObjective_eq_add_weightedNormSq_sub hW hlambda w₀ g']
      linarith [weightedNormSq_nonneg_of_posSemidef hPD.posSemidef
        (g' - deePCOptG H W w₀ lambda_g)]
  · rw [deePCObjective_eq_add_weightedNormSq_sub hW hlambda w₀ g]
    linarith [weightedNormSq_pos_of_posDef hPD (sub_ne_zero.mpr hne)]

/-- **Constrained-pair form of Lemma 1 (`lemma:DeePC`, Section II.D, lines 189–215)**:
minimizing $\|w - w_0\|_W^2 + \lambda_g \|g\|_2^2$ over all pairs $(w, g) \in \mathbb{R}^{qL}
\times \mathbb{R}^D$ satisfying the data-consistency constraint $H g = w$ has the unique global
minimizer $(w^\star_{\mathrm{DeePC}}, g^\star)$. -/
theorem isMinOn_deePC_pair_iff {H : Matrix n D ℝ} {W : Matrix n n ℝ} {lambda_g : ℝ}
    (hW : W.PosDef) (hlambda : 0 < lambda_g) (w₀ : n → ℝ)
    {p : (n → ℝ) × (D → ℝ)} (hp : H *ᵥ p.2 = p.1) :
    IsMinOn (fun q : (n → ℝ) × (D → ℝ) ↦ weightedNormSq W (q.1 - w₀) + lambda_g * vecL2NormSq q.2)
        {q | H *ᵥ q.2 = q.1} p ↔
      p.1 = deePCOptTraj H W w₀ lambda_g ∧ p.2 = deePCOptG H W w₀ lambda_g := by
  have hL := lemma_deePC (H := H) hW hlambda w₀
  constructor
  · intro hmin
    have hg_min : IsMinOn (deePCObjective H W w₀ lambda_g) Set.univ p.2 := by
      intro g _
      have hle := hmin (show (H *ᵥ g, g) ∈ {q | H *ᵥ q.2 = q.1} from rfl)
      simpa [deePCObjective_def, hp] using hle
    have hg : p.2 = deePCOptG H W w₀ lambda_g := (hL.2.1 p.2).mp hg_min
    refine ⟨?_, hg⟩
    rw [← hp, hg, hL.1]
  · rintro ⟨hw, hg⟩ q hq
    have hmin_g : IsMinOn (deePCObjective H W w₀ lambda_g) Set.univ (deePCOptG H W w₀ lambda_g) :=
      (hL.2.1 _).mpr rfl
    have hle := hmin_g (Set.mem_univ q.2)
    change weightedNormSq W (p.1 - w₀) + lambda_g * vecL2NormSq p.2 ≤
      weightedNormSq W (q.1 - w₀) + lambda_g * vecL2NormSq q.2
    rw [hw, hg, hL.1, ← hq]
    simpa [deePCObjective_def] using hle

end DataDrivenPredictiveControl

end Papers.arxiv_2604_00900
