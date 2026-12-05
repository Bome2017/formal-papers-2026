module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Michael O'Neil,
   "Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree", arXiv:2608.11462,
   https://arxiv.org/abs/2608.11462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polyharmonic Spline Saddle-Point Systems, QR Reduction, and Domain Scaling Invariance

This module formalizes Sections 1 and 2 of Geoga and O'Neil (2026), *Linear-cost Polyharmonic
Spline Interpolation of Arbitrary Degree* (`arXiv:2608.11462`):

1. **Thin-plate spline kernel and squared-distance matrices**: `tpsProfile`, `tpsProfile_def`,
   `tpsProfile_eq`, `tpsKernel`, `tpsKernel_def`, `tpsKernel_eq`, `sqDistPowMatrix`,
   `sqDistPowMatrix_def`, `sqDistPowMatrix_apply`, `isSymm_sqDistPowMatrix`, `sqDistMatrix`,
   `sqDistMatrix_def`, `sqDistMatrix_apply`, and `norm_sub_sq_eq_sep`.
2. **Thin QR factorization with orthogonal complement and Householder reflectors**:
   `IsThinQRComplement`, `isThinQRComplement_def`, `IsThinQRComplement.isUnit_r`,
   `IsThinQRComplement.q_perp_transpose_mul_B`,
   `IsThinQRComplement.hasFullRowRank_q_perp_transpose`, `householderReflector`,
   `householderReflector_def`, `householderReflector_apply`, `isSymm_householderReflector`,
   `householderReflector_mul_self`, `isOrthogonal_listProd_householderReflector`,
   `exists_isThinQRComplement_of_mulVec_injective`, `exists_isThinQRComplement_polyEvalMatrix`,
   and `q_perp_transpose_mul_polyEvalMatrix_eq_zero`.
3. **Sequential null-space reduction and projected positive definiteness**:
   `saddleSystem_eq_sequential_iff`, `posDef_projectedSignedPhsMatrix`, and
   `posDef_projectedTpsMatrix`.
4. **Translation and domain-scaling invariance**: `phsKernelMatrix_add_const`,
   `phsKernelMatrix_smul_of_odd`, `phsKernelMatrix_smul_of_even`, `tpsKernelMatrix_smul`,
   `transpose_mul_sqDistPowMatrix_mul_eq_zero`, `projectedPhsKernelMatrix_smul`,
   `phsCoeffs_smul_nodes_inl`, and `polyharmonicInterpolant_smul_nodes`.
5. **Source erratum and 2D TPS witness**:
   `erratum_eq_phs_linsys_untransposed_counterexample` (showing that the untransposed block
   system written in `\eqref{eq:phs_linsys}` fails even at $n = S = 2$ on $\mathbb{R}^1$ while
   the transposed saddle-point system holds) and `exists_tps_qr_scaling_witness_fin_two`.

## Main declarations

* `tpsProfile`, `tpsProfile_def`, `tpsProfile_eq`, `tpsKernel`, `tpsKernel_def`, `tpsKernel_eq`,
  `sqDistPowMatrix`, `sqDistPowMatrix_def`, `sqDistPowMatrix_apply`, `isSymm_sqDistPowMatrix`,
  `sqDistMatrix`, `sqDistMatrix_def`, `sqDistMatrix_apply`, `norm_sub_sq_eq_sep`.
* `IsThinQRComplement`, `isThinQRComplement_def`, `IsThinQRComplement.isUnit_r`,
  `IsThinQRComplement.q_perp_transpose_mul_B`,
  `IsThinQRComplement.hasFullRowRank_q_perp_transpose`.
* `householderReflector`, `householderReflector_def`, `householderReflector_apply`,
  `isSymm_householderReflector`, `householderReflector_mul_self`,
  `isOrthogonal_listProd_householderReflector`.
* `exists_isThinQRComplement_of_mulVec_injective`, `exists_isThinQRComplement_polyEvalMatrix`,
  `q_perp_transpose_mul_polyEvalMatrix_eq_zero`.
* `saddleSystem_eq_sequential_iff`, `posDef_projectedSignedPhsMatrix`,
  `posDef_projectedTpsMatrix`.
* `phsKernelMatrix_add_const`, `phsKernelMatrix_smul_of_odd`, `phsKernelMatrix_smul_of_even`,
  `tpsKernelMatrix_smul`, `transpose_mul_sqDistPowMatrix_mul_eq_zero`,
  `projectedPhsKernelMatrix_smul`, `phsCoeffs_smul_nodes_inl`,
  `polyharmonicInterpolant_smul_nodes`.
* `erratum_eq_phs_linsys_untransposed_counterexample`, `exists_tps_qr_scaling_witness_fin_two`.

## Source correspondence

* Section 1: `\eqref{eq:phs_interp}`, `\eqref{eq:phs_fun}`,
  `\eqref{eq:phs_linsys}` (with block-transpose discrepancy documented in Erratum 1).
* Section 2: `\eqref{eq:M_rho}`, `\eqref{eq:norm_sep}`,
  `\eqref{eq:phs_linsys_solve}`.

## Formalization Notes

* **Erratum 1 (`\eqref{eq:phs_linsys}` block-transpose typo)**: The displayed block matrix
  writes $\bm{B}$ in the bottom-left $(2,1)$ block instead of $\bm{B}^\top$; see
  `erratum_eq_phs_linsys_untransposed_counterexample`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_11462

/-! ### 1. Thin-Plate Spline Kernel and Squared-Distance Matrices -/

section ThinPlateAndDistances

/-- The thin-plate spline radial profile $\varphi_{\mathrm{tps}}(r) = r^2 \log r$, coinciding
with `RadialBasis.polyharmonicProfile 2`. -/
noncomputable def tpsProfile (r : ℝ) : ℝ := RadialBasis.polyharmonicProfile 2 r

/-- Definitional formula for `tpsProfile`. -/
theorem tpsProfile_def (r : ℝ) : tpsProfile r = RadialBasis.polyharmonicProfile 2 r := rfl

/-- Closed-form algebraic expression for `tpsProfile`. -/
@[simp, grind =]
theorem tpsProfile_eq (r : ℝ) : tpsProfile r = r ^ 2 * Real.log r :=
  RadialBasis.polyharmonicProfile_of_even (by decide) r

/-- The thin-plate spline radial kernel $K_{\mathrm{tps}}(x, y) = \|x - y\|^2 \log \|x - y\|$,
coinciding with `RadialBasis.polyharmonicKernel 2`. -/
noncomputable def tpsKernel {E : Type*} [SeminormedAddCommGroup E] (x y : E) : ℝ :=
  RadialBasis.polyharmonicKernel 2 x y

/-- Definitional formula for `tpsKernel`. -/
theorem tpsKernel_def {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    tpsKernel x y = RadialBasis.polyharmonicKernel 2 x y := rfl

/-- Closed-form expression for `tpsKernel`. -/
@[simp, grind =]
theorem tpsKernel_eq {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    tpsKernel x y = ‖x - y‖ ^ 2 * Real.log ‖x - y‖ := by
  rw [tpsKernel_def, RadialBasis.polyharmonicKernel_def,
    RadialBasis.polyharmonicProfile_of_even (by decide)]

/-- The $m$-th power squared-distance matrix with $(i, j)$ entry $\|x_i - x_j\|^{2m}$. -/
noncomputable def sqDistPowMatrix (d m : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (‖x i - x j‖ ^ 2) ^ m

/-- Definitional formula for `sqDistPowMatrix`. -/
theorem sqDistPowMatrix_def (d m : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    sqDistPowMatrix d m x = Matrix.of fun i j ↦ (‖x i - x j‖ ^ 2) ^ m := rfl

/-- Entry formula for `sqDistPowMatrix`. -/
@[simp, grind =]
theorem sqDistPowMatrix_apply (d m : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    sqDistPowMatrix d m x i j = (‖x i - x j‖ ^ 2) ^ m := rfl

/-- Symmetry of `sqDistPowMatrix`. -/
theorem isSymm_sqDistPowMatrix (d m : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) : (sqDistPowMatrix d m x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sqDistPowMatrix_apply, norm_sub_rev]

/-- The pairwise squared-distance matrix with $(i, j)$ entry $\|x_i - x_j\|^2$. -/
noncomputable def sqDistMatrix (d : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℝ := sqDistPowMatrix d 1 x

/-- Definitional formula for `sqDistMatrix`. -/
theorem sqDistMatrix_def (d : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) : sqDistMatrix d x = sqDistPowMatrix d 1 x := rfl

/-- Entry formula for `sqDistMatrix`. -/
@[simp, grind =]
theorem sqDistMatrix_apply (d : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    sqDistMatrix d x i j = ‖x i - x j‖ ^ 2 := by
  simp [sqDistMatrix_def]

/-- Inner-product separation of squared Euclidean distance:
$\|u - v\|^2 = \|u\|^2 + \|v\|^2 - 2\langle u, v \rangle$. -/
theorem norm_sub_sq_eq_sep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫_ℝ :=
  (norm_sub_sq_real u v).trans (sub_add_eq_add_sub _ _ _)

end ThinPlateAndDistances

/-! ### 2. Thin QR Factorization with Orthogonal Complement and Householder Reflectors -/

section ThinQRAndHouseholder

/-- Predicate asserting that `B = Q * R` is a thin QR factorization with positive-diagonal upper
triangular `R` and orthogonal complement `Q_perp` completing `[Q  Q_perp]` to an orthogonal
matrix. -/
def IsThinQRComplement {n S K : ℕ} (B : Matrix (Fin n) (Fin S) ℝ)
    (Q : Matrix (Fin n) (Fin S) ℝ) (R : Matrix (Fin S) (Fin S) ℝ)
    (Q_perp : Matrix (Fin n) (Fin K) ℝ) : Prop :=
  B = Q * R ∧ R.IsUpperTriangular ∧ (∀ s, 0 < R s s) ∧
    Qᵀ * Q = 1 ∧ Q_perpᵀ * Q_perp = 1 ∧ Qᵀ * Q_perp = 0 ∧
    Q * Qᵀ + Q_perp * Q_perpᵀ = 1

/-- Definitional formula for `IsThinQRComplement`. -/
theorem isThinQRComplement_def {n S K : ℕ} (B : Matrix (Fin n) (Fin S) ℝ)
    (Q : Matrix (Fin n) (Fin S) ℝ) (R : Matrix (Fin S) (Fin S) ℝ)
    (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    IsThinQRComplement B Q R Q_perp =
      (B = Q * R ∧ R.IsUpperTriangular ∧ (∀ s, 0 < R s s) ∧
        Qᵀ * Q = 1 ∧ Q_perpᵀ * Q_perp = 1 ∧ Qᵀ * Q_perp = 0 ∧
        Q * Qᵀ + Q_perp * Q_perpᵀ = 1) := rfl

/-- The upper-triangular factor `R` in a thin QR complement is invertible. -/
theorem IsThinQRComplement.isUnit_r {n S K : ℕ} {B : Matrix (Fin n) (Fin S) ℝ}
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (h : IsThinQRComplement B Q R Q_perp) :
    IsUnit R := by
  rcases h with ⟨-, hR_tri, hR_pos, -⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hR_pos s).ne'

/-- Left multiplication by `Q_perpᵀ` annihilates `B`: `Q_perpᵀ * B = 0`. -/
theorem IsThinQRComplement.q_perp_transpose_mul_B {n S K : ℕ} {B : Matrix (Fin n) (Fin S) ℝ}
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (h : IsThinQRComplement B Q R Q_perp) :
    Q_perpᵀ * B = 0 := by
  rcases h with ⟨hB, -, -, -, -, hQQp, -⟩
  have hQpQ : Q_perpᵀ * Q = 0 := by
    rw [← Matrix.transpose_transpose Q, ← Matrix.transpose_mul, hQQp, Matrix.transpose_zero]
  rw [hB, ← Matrix.mul_assoc, hQpQ, Matrix.zero_mul]

/-- The orthogonal complement transpose `Q_perpᵀ` has full row rank. -/
theorem IsThinQRComplement.hasFullRowRank_q_perp_transpose {n S K : ℕ}
    {B : Matrix (Fin n) (Fin S) ℝ} {Q : Matrix (Fin n) (Fin S) ℝ}
    {R : Matrix (Fin S) (Fin S) ℝ} {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (h : IsThinQRComplement B Q R Q_perp) :
    Q_perpᵀ.HasFullRowRank := by
  rcases h with ⟨-, -, -, -, hQpQp, -, -⟩
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
  intro u
  exact ⟨Q_perp *ᵥ u, by rw [Matrix.mulVec_mulVec, hQpQp, Matrix.one_mulVec]⟩

/-- Real rank-one Householder reflector $I - 2 v v^\top$. -/
def householderReflector {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec v v

/-- Definitional formula for `householderReflector`. -/
theorem householderReflector_def {n : ℕ} (v : Fin n → ℝ) :
    householderReflector v = 1 - (2 : ℝ) • Matrix.vecMulVec v v := rfl

/-- Entry formula for `householderReflector`. -/
@[simp, grind =]
theorem householderReflector_apply {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    householderReflector v i j = (if i = j then (1 : ℝ) else 0) - 2 * (v i * v j) := by
  simp [householderReflector_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Every real Householder reflector is symmetric. -/
theorem isSymm_householderReflector {n : ℕ} (v : Fin n → ℝ) :
    (householderReflector v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, householderReflector_apply, eq_comm, mul_comm (v i) (v j)]

/-- Every unit-vector Householder reflector is an involution: $H^2 = I$. -/
theorem householderReflector_mul_self {n : ℕ} {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) :
    householderReflector v * householderReflector v = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin n, householderReflector v i k * householderReflector v k j =
      (if i = j then (1 : ℝ) else 0) - 4 * (v i * v j) +
        4 * (v i * (v ⬝ᵥ v) * v j) := by
    calc
      ∑ k : Fin n, householderReflector v i k * householderReflector v k j
        = ∑ k : Fin n,
            (((if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
              2 * ((if i = k then (1 : ℝ) else 0) * (v k * v j)) -
              2 * ((v i * v k) * (if k = j then (1 : ℝ) else 0)) +
              4 * (v i * (v k * v k) * v j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [householderReflector_apply]
          ring
      _ = (if i = j then (1 : ℝ) else 0) - 4 * (v i * v j) +
            4 * (v i * (v ⬝ᵥ v) * v j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) *
              (if k = j then (1 : ℝ) else 0)) = if i = j then 1 else 0 := by simp
          have h2 : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (v k * v j)) =
              v i * v j := by simp
          have h3 : (∑ k : Fin n, (v i * v k) * (if k = j then (1 : ℝ) else 0)) =
              v i * v j := by simp
          have h4 : (∑ k : Fin n, v i * (v k * v k) * v j) = v i * (v ⬝ᵥ v) * v j := by
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [h1, h2, h3, h4]
          ring
  rw [hsum, hv, Matrix.one_apply]
  ring

private lemma isOrthogonal_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ * A = 1 ∧ A * Aᵀ = 1) (hB : Bᵀ * B = 1 ∧ B * Bᵀ = 1) :
    (A * B)ᵀ * (A * B) = 1 ∧ (A * B) * (A * B)ᵀ = 1 := by
  refine ⟨?_, ?_⟩
  · calc (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hA.1, Matrix.mul_one, hB.1]
  · calc (A * B) * (A * B)ᵀ = A * (B * Bᵀ) * Aᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hB.2, Matrix.mul_one, hA.2]

/-- Any finite product of unit-vector Householder reflectors is orthogonal:
$H^\top H = I$ and $H H^\top = I$. -/
theorem isOrthogonal_listProd_householderReflector {n : ℕ} (vs : List (Fin n → ℝ))
    (hvs : ∀ v ∈ vs, v ⬝ᵥ v = 1) :
    ((vs.map householderReflector).prod)ᵀ * (vs.map householderReflector).prod = 1 ∧
      (vs.map householderReflector).prod * ((vs.map householderReflector).prod)ᵀ = 1 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons]
    have hsymm : (householderReflector v)ᵀ = householderReflector v :=
      isSymm_householderReflector v
    have hmul : householderReflector v * householderReflector v = 1 :=
      householderReflector_mul_self (hvs v List.mem_cons_self)
    exact isOrthogonal_mul (by rw [hsymm]; exact ⟨hmul, hmul⟩)
      (ih fun u hu ↦ hvs u (List.mem_cons_of_mem v hu))

private lemma euclideanSpace_inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma euclideanSpace_inner_single_left {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i := by
  simp [EuclideanSpace.inner_single_left]

/-- Constructive existence of a thin QR factorization with orthogonal complement for any
column-injective real matrix `B : Matrix (Fin n) (Fin S) ℝ` via `gramSchmidtNormed` and
`stdOrthonormalBasis` of the orthogonal complement. -/
theorem exists_isThinQRComplement_of_mulVec_injective {n S : ℕ}
    {B : Matrix (Fin n) (Fin S) ℝ} (hB : Function.Injective B.mulVec) :
    ∃ (Q : Matrix (Fin n) (Fin S) ℝ) (R : Matrix (Fin S) (Fin S) ℝ)
      (Q_perp : Matrix (Fin n) (Fin (n - S)) ℝ),
      IsThinQRComplement B Q R Q_perp := by
  let E := EuclideanSpace ℝ (Fin n)
  let b : Fin S → E := fun s ↦ WithLp.toLp 2 (fun i ↦ B i s)
  have hb_apply : ∀ s i, b s i = B i s := fun _ _ ↦ rfl
  have hb_li : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : B *ᵥ c = 0 := by
      ext i
      have hi := congrArg (fun v : E ↦ ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ) hc
      simp only [inner_sum, inner_smul_right, euclideanSpace_inner_single_left, hb_apply,
        inner_zero_right] at hi
      simpa only [Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using hi
    exact congrFun (hB (hmul.trans (Matrix.mulVec_zero B).symm))
  let q : Fin S → E := InnerProductSpace.gramSchmidtNormed ℝ b
  have hq : Orthonormal ℝ q := InnerProductSpace.gramSchmidtNormed_orthonormal hb_li
  let Q : Matrix (Fin n) (Fin S) ℝ := Matrix.of fun i s ↦ q s i
  let R : Matrix (Fin S) (Fin S) ℝ := Qᵀ * B
  have hR_inner : ∀ s j : Fin S, R s j = ⟪q s, b j⟫_ℝ := fun s j ↦ by
    rw [euclideanSpace_inner_eq_sum]
    simp [R, Q, Matrix.mul_apply, hb_apply]
  have hQQ : Qᵀ * Q = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin n, Qᵀ s₁ i * Q i s₂) = ⟪q s₁, q s₂⟫_ℝ := by
      rw [euclideanSpace_inner_eq_sum]; simp [Q]
    rw [hsum]
    by_cases h : s₁ = s₂
    · subst h; simp [hq.1 s₁]
    · simp [h, hq.2 h]
  have hR_tri : R.IsUpperTriangular := by
    intro s j hjs
    dsimp only [id_eq] at hjs
    rw [hR_inner s j]
    simp only [q, InnerProductSpace.gramSchmidtNormed, inner_smul_left, RCLike.conj_inv,
      RCLike.conj_ofReal]
    rw [InnerProductSpace.gramSchmidt_inv_triangular ℝ b hjs, mul_zero]
  have hR_pos : ∀ s : Fin S, 0 < R s s := by
    intro s
    rw [hR_inner s s]
    have hdef := InnerProductSpace.gramSchmidt_def' ℝ b s
    have hgs_ne : InnerProductSpace.gramSchmidt ℝ b s ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero s hb_li
    have hsum_ortho :
        ∑ k ∈ Finset.Iio s, ⟪q s,
          (⟪InnerProductSpace.gramSchmidt ℝ b k, b s⟫_ℝ /
            ‖InnerProductSpace.gramSchmidt ℝ b k‖ ^ 2) •
            InnerProductSpace.gramSchmidt ℝ b k⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [inner_smul_right]
      have horth : ⟪q s, InnerProductSpace.gramSchmidt ℝ b k⟫_ℝ = 0 := by
        simp only [q, InnerProductSpace.gramSchmidtNormed, inner_smul_left, RCLike.conj_inv,
          RCLike.conj_ofReal]
        rw [InnerProductSpace.gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hk).ne.symm, mul_zero]
      rw [horth, mul_zero]
    have hinner_eq : ⟪q s, b s⟫_ℝ = ‖InnerProductSpace.gramSchmidt ℝ b s‖ := by
      conv_lhs => rw [hdef]
      rw [inner_add_right, inner_sum]
      simp_rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
      rw [hsum_ortho, add_zero]
      simp only [q, InnerProductSpace.gramSchmidtNormed, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, sq, RCLike.ofReal_real_eq_id, id_eq]
      field_simp [norm_ne_zero_iff.mpr hgs_ne]
    rw [hinner_eq]
    exact norm_pos_iff.mpr hgs_ne
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range q)
  have hW_repr : ∀ v ∈ W, v = ∑ s : Fin S, ⟪q s, v⟫_ℝ • q s := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨s₀, rfl⟩ := hu
      rw [Finset.sum_eq_single s₀]
      · simp [hq.1 s₀]
      · intro s _ hs; simp [hq.2 hs]
      · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [inner_add_right, add_smul, Finset.sum_add_distrib, ← hu, ← hv]
    | smul c u _ hu =>
      simp only [inner_smul_right]
      conv_lhs => rw [hu, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ smul_smul c _ _
  have hb_mem_W : ∀ j : Fin S, b j ∈ W := by
    intro j
    have hle : Submodule.span ℝ (InnerProductSpace.gramSchmidt ℝ b '' Set.Iic j) ≤ W := by
      rw [← InnerProductSpace.span_gramSchmidtNormed]
      exact Submodule.span_mono (Set.image_subset_range q (Set.Iic j))
    exact hle (InnerProductSpace.mem_span_gramSchmidt ℝ b le_rfl)
  have hB : B = Q * R := by
    ext i j
    have hbj := congrArg (fun v : E ↦ ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ)
      (hW_repr (b j) (hb_mem_W j))
    simp only [euclideanSpace_inner_single_left, hb_apply, inner_sum, inner_smul_right] at hbj
    rw [hbj, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hR_inner s j, mul_comm]; rfl
  have hW_dim : Module.finrank ℝ W = S := by
    simpa [W] using Module.finrank_eq_card_basis (Module.Basis.span hq.linearIndependent)
  have hW_ortho_dim : Module.finrank ℝ Wᗮ = n - S := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have hE_dim : Module.finrank ℝ E = n := by simp [E]
    omega
  let b_perp : OrthonormalBasis (Fin (Module.finrank ℝ Wᗮ)) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  let q_perp : Fin (n - S) → E := fun k ↦ (b_perp (Fin.cast hW_ortho_dim.symm k) : E)
  have hq_perp : Orthonormal ℝ q_perp := by
    refine ⟨fun k ↦ b_perp.orthonormal.1 (Fin.cast hW_ortho_dim.symm k), fun k₁ k₂ hk ↦ ?_⟩
    exact b_perp.orthonormal.2 fun h ↦ hk (Fin.cast_injective _ h)
  let Q_perp : Matrix (Fin n) (Fin (n - S)) ℝ := Matrix.of fun i k ↦ q_perp k i
  have hQpQp : Q_perpᵀ * Q_perp = 1 := by
    ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin n, Q_perpᵀ k₁ i * Q_perp i k₂) = ⟪q_perp k₁, q_perp k₂⟫_ℝ := by
      rw [euclideanSpace_inner_eq_sum]; simp [Q_perp]
    rw [hsum]
    by_cases h : k₁ = k₂
    · subst h; simp [hq_perp.1 k₁]
    · simp [h, hq_perp.2 h]
  have hQQp : Qᵀ * Q_perp = 0 := by
    ext s k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ i : Fin n, Qᵀ s i * Q_perp i k) = ⟪q s, q_perp k⟫_ℝ := by
      rw [euclideanSpace_inner_eq_sum]; simp [Q, Q_perp]
    rw [hsum]
    exact (Submodule.mem_orthogonal W (q_perp k)).mp
      (b_perp (Fin.cast hW_ortho_dim.symm k)).2 (q s) (Submodule.subset_span ⟨s, rfl⟩)
  have hcomp : Q * Qᵀ + Q_perp * Q_perpᵀ = 1 := by
    have hproj_of : ∀ {M : ℕ} (U : Submodule ℝ E) {v : Fin M → E} (hv : Orthonormal ℝ v)
        (hv_mem : ∀ m, v m ∈ U) (hv_repr : ∀ w ∈ U, w = ∑ m : Fin M, ⟪v m, w⟫_ℝ • v m)
        (x : E), U.starProjection x = ∑ m : Fin M, ⟪v m, x⟫_ℝ • v m := by
      intro M U v hv hv_mem hv_repr x
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (U.sum_mem fun m _ ↦ U.smul_mem _ (hv_mem m)) fun w hw ↦ ?_
      rw [hv_repr w hw]
      simp only [inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ m' : Fin M, ⟪⟪v m', x⟫_ℝ • v m', v m⟫_ℝ) = ⟪v m, x⟫_ℝ := by
        rw [Finset.sum_eq_single m]
        · simp [inner_smul_left, hv.1 m, real_inner_comm]
        · intro m' _ hm'; simp [inner_smul_left, hv.2 hm']
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      rw [hsum, real_inner_comm x (v m), sub_self, mul_zero]
    have hproj_W := hproj_of W hq (fun s ↦ Submodule.subset_span ⟨s, rfl⟩) hW_repr
    have hproj_Wp := hproj_of Wᗮ hq_perp
      (fun k ↦ (b_perp (Fin.cast hW_ortho_dim.symm k)).2) fun w hw ↦ by
        have hrepr : w = ∑ x, ⟪(b_perp x : E), w⟫_ℝ • (b_perp x : E) := by
          have h := congrArg Subtype.val (b_perp.sum_repr ⟨w, hw⟩)
          simpa only [Submodule.coe_sum, Submodule.coe_smul, b_perp.repr_apply_apply,
            Submodule.coe_inner] using h.symm
        conv_lhs => rw [hrepr, ← Equiv.sum_comp (Fin.castOrderIso hW_ortho_dim).symm.toEquiv]
        rfl
    ext i j
    let ej : E := EuclideanSpace.single j (1 : ℝ)
    have hej := congrArg (fun v : E ↦ ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ)
      (Submodule.starProjection_add_starProjection_orthogonal (K := W) ej)
    rw [hproj_W ej, hproj_Wp ej] at hej
    simp only [inner_add_right, inner_sum, inner_smul_right, euclideanSpace_inner_single_left]
      at hej
    have hmul_cols : ∀ {M : ℕ} (v : Fin M → E),
        (Matrix.of (fun r c ↦ v c r) * (Matrix.of (fun r c ↦ v c r))ᵀ) i j =
          ∑ c : Fin M, ⟪v c, ej⟫_ℝ * v c i := by
      intro M v
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcj : ⟪v c, ej⟫_ℝ = v c j := by
        rw [real_inner_comm]; exact euclideanSpace_inner_single_left j (v c)
      rw [Matrix.of_apply, Matrix.transpose_apply, Matrix.of_apply, hcj, mul_comm]
    have hej_diag : ej i = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      have h := euclideanSpace_inner_single_left i ej
      rw [real_inner_comm] at h
      have h2 := euclideanSpace_inner_single_left j (EuclideanSpace.single i (1 : ℝ))
      rw [← h, h2, Matrix.one_apply]
      change (Pi.single i (1 : ℝ) : Fin n → ℝ) j = if i = j then 1 else 0
      simp [Pi.single_apply, eq_comm]
    rw [Matrix.add_apply, hmul_cols q, hmul_cols q_perp, ← hej_diag]
    exact hej
  exact ⟨Q, R, Q_perp, hB, hR_tri, hR_pos, hQQ, hQpQp, hQQp, hcomp⟩

/-- Constructive existence of a thin QR factorization with orthogonal complement for a
column-reindexed polynomial evaluation matrix `(RadialBasis.polyEvalMatrix d deg x).submatrix id e`
under polynomial unisolvency `RadialBasis.IsPolyUnisolventOn d deg x`. -/
theorem exists_isThinQRComplement_polyEvalMatrix {n d deg S : ℕ}
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (huni : RadialBasis.IsPolyUnisolventOn d deg x) :
    ∃ (Q : Matrix (Fin n) (Fin S) ℝ) (R : Matrix (Fin S) (Fin S) ℝ)
      (Q_perp : Matrix (Fin n) (Fin (n - S)) ℝ),
      IsThinQRComplement ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) Q R Q_perp := by
  refine exists_isThinQRComplement_of_mulVec_injective ?_
  intro c₁ c₂ hc
  have hsub : ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) *ᵥ (c₁ - c₂) = 0 := by
    rw [Matrix.mulVec_sub, hc, sub_self]
  let a : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ (c₁ - c₂) (e.symm α)
  let p : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ∑ α : MvPolynomial.PrincipalLattice d deg,
      a α * RadialBasis.euclideanMonomial d α.1 z
  have hp_mem : p ∈ RadialBasis.euclideanPolySubspace d deg := by
    have hfun : p = ∑ α : MvPolynomial.PrincipalLattice d deg,
        a α • RadialBasis.euclideanMonomial d α.1 := by
      ext z; simp [p, Finset.sum_apply]
    rw [hfun]
    exact (RadialBasis.euclideanPolySubspace d deg).sum_mem fun α _ ↦
      (RadialBasis.euclideanPolySubspace d deg).smul_mem (a α)
        (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace α.2)
  have hp_van : ∀ i : Fin n, p (x i) = 0 := by
    intro i
    have hi := congrFun hsub i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      RadialBasis.polyEvalMatrix_apply, Pi.zero_apply] at hi
    dsimp only [p]
    rw [← Equiv.sum_comp e]
    simpa [a, mul_comm] using hi
  have hp0 : p = 0 := (RadialBasis.isPolyUnisolventOn_iff.mp huni) p hp_mem hp_van
  have ha0 : a = 0 := by
    have hlin : ∑ α : MvPolynomial.PrincipalLattice d deg,
        a α • RadialBasis.euclideanMonomial d α.1 = 0 := by
      ext z; simpa [p, Finset.sum_apply] using congrFun hp0 z
    exact funext (Fintype.linearIndependent_iff.mp
      (RadialBasis.linearIndependent_euclideanMonomial d deg) a hlin)
  ext s
  have hs := congrFun ha0 (e s)
  simpa [a, sub_eq_zero] using hs

/-- Left multiplication by `Q_perpᵀ` annihilates `RadialBasis.polyEvalMatrix d deg x` when
`(Q, R, Q_perp)` is a thin QR complement of a column reindexing of `polyEvalMatrix d deg x`. -/
theorem q_perp_transpose_mul_polyEvalMatrix_eq_zero {n d deg S K : ℕ}
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hqr : IsThinQRComplement ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) Q R Q_perp) :
    Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0 := by
  have hB := hqr.q_perp_transpose_mul_B
  ext k α
  have hkα := congrFun (congrFun hB k) (e.symm α)
  simpa [Matrix.mul_apply] using hkα

end ThinQRAndHouseholder

/-! ### 3. Sequential Null-Space Reduction and Projected Positive Definiteness -/

section SequentialReductionAndPosDef

/-- Exact equivalence between the symmetric augmented saddle-point linear system
`fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0` and the sequential null-space system via
`IsThinQRComplement B Q R Q_perp`. -/
theorem saddleSystem_eq_sequential_iff {n S K : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin S) ℝ}
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hqr : IsThinQRComplement B Q R Q_perp)
    (w : Fin n → ℝ) (β : Fin S → ℝ) (f : Fin n → ℝ) :
    Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0 ↔
      ∃ u : Fin K → ℝ,
        w = Q_perp *ᵥ u ∧
        (Q_perpᵀ * M * Q_perp) *ᵥ u = Q_perpᵀ *ᵥ f ∧
        R *ᵥ β = Qᵀ *ᵥ (f - M *ᵥ w) := by
  have hR_unit_T : IsUnit Rᵀ := by
    obtain ⟨u, hu⟩ := hqr.isUnit_r
    subst hu
    exact ⟨⟨u.1ᵀ, u.2ᵀ, by rw [← Matrix.transpose_mul, u.4, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, u.3, Matrix.transpose_one]⟩, rfl⟩
  have hQpB : Q_perpᵀ * B = 0 := hqr.q_perp_transpose_mul_B
  rcases hqr with ⟨hB, -, -, hQQ, -, hQQp, hcomp⟩
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  have hL : (Sum.elim w β) ∘ Sum.inl = w := rfl
  have hR : (Sum.elim w β) ∘ Sum.inr = β := rfl
  rw [hL, hR]
  have hblock : Sum.elim (M *ᵥ w + B *ᵥ β) (Bᵀ *ᵥ w) = Sum.elim f 0 ↔
      M *ᵥ w + B *ᵥ β = f ∧ Bᵀ *ᵥ w = 0 := by
    refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      funext fun s ↦ congrFun h (Sum.inr s)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    ext k; cases k with
    | inl i => exact congrFun h1 i
    | inr s => exact congrFun h2 s
  rw [hblock]
  constructor
  · rintro ⟨h1, h2⟩
    have hQTw0 : Qᵀ *ᵥ w = 0 := by
      have hRT : Rᵀ *ᵥ (Qᵀ *ᵥ w) = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hB]
        exact h2
      exact Matrix.mulVec_injective_iff_isUnit.mpr hR_unit_T
        (hRT.trans (Matrix.mulVec_zero Rᵀ).symm)
    have hw_eq : w = Q_perp *ᵥ (Q_perpᵀ *ᵥ w) := by
      calc w = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (Q * Qᵀ + Q_perp * Q_perpᵀ) *ᵥ w := by rw [hcomp]
        _ = Q *ᵥ (Qᵀ *ᵥ w) + Q_perp *ᵥ (Q_perpᵀ *ᵥ w) := by
          rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = Q_perp *ᵥ (Q_perpᵀ *ᵥ w) := by rw [hQTw0, Matrix.mulVec_zero, zero_add]
    refine ⟨Q_perpᵀ *ᵥ w, hw_eq, ?_, ?_⟩
    · calc (Q_perpᵀ * M * Q_perp) *ᵥ (Q_perpᵀ *ᵥ w)
          = Q_perpᵀ *ᵥ (M *ᵥ (Q_perp *ᵥ (Q_perpᵀ *ᵥ w))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q_perpᵀ *ᵥ (M *ᵥ w) := by rw [← hw_eq]
        _ = Q_perpᵀ *ᵥ (M *ᵥ w) + (Q_perpᵀ * B) *ᵥ β := by rw [hQpB, Matrix.zero_mulVec, add_zero]
        _ = Q_perpᵀ *ᵥ (M *ᵥ w) + Q_perpᵀ *ᵥ (B *ᵥ β) := by
          rw [Matrix.mulVec_mulVec (M := Q_perpᵀ) (N := B)]
        _ = Q_perpᵀ *ᵥ (M *ᵥ w + B *ᵥ β) := by rw [Matrix.mulVec_add]
        _ = Q_perpᵀ *ᵥ f := by rw [h1]
    · have hBβ : B *ᵥ β = f - M *ᵥ w := eq_sub_of_add_eq' h1
      calc R *ᵥ β = (Qᵀ * Q * R) *ᵥ β := by rw [hQQ, Matrix.one_mul]
        _ = Qᵀ *ᵥ (B *ᵥ β) := by rw [hB, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = Qᵀ *ᵥ (f - M *ᵥ w) := by rw [hBβ]
  · rintro ⟨u, hw, hu, hβ⟩
    refine ⟨?_, ?_⟩
    · have hQp_res : Q_perpᵀ *ᵥ (f - M *ᵥ w) = 0 := by
        rw [Matrix.mulVec_sub, hw, Matrix.mulVec_mulVec (M := M) (N := Q_perp),
          Matrix.mulVec_mulVec (M := Q_perpᵀ) (N := M * Q_perp), ← Matrix.mul_assoc, hu, sub_self]
      have hr : f - M *ᵥ w = B *ᵥ β := by
        calc f - M *ᵥ w = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (f - M *ᵥ w) :=
            (Matrix.one_mulVec _).symm
          _ = (Q * Qᵀ + Q_perp * Q_perpᵀ) *ᵥ (f - M *ᵥ w) := by rw [hcomp]
          _ = Q *ᵥ (Qᵀ *ᵥ (f - M *ᵥ w)) + Q_perp *ᵥ (Q_perpᵀ *ᵥ (f - M *ᵥ w)) := by
            rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = Q *ᵥ (R *ᵥ β) + Q_perp *ᵥ 0 := by rw [hβ, hQp_res]
          _ = (Q * R) *ᵥ β + 0 := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero]
          _ = B *ᵥ β := by rw [← hB, add_zero]
      exact add_eq_of_eq_sub' hr.symm
    · rw [hw, hB, Matrix.transpose_mul]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hQQp, Matrix.mul_zero, Matrix.zero_mulVec]

private lemma sum_mul_mem_annihilator_of_transpose_mul_eq_zero {n K d deg : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) (u : Fin K → ℝ) :
    ∀ p ∈ RadialBasis.euclideanPolySubspace d deg,
      ∑ i : Fin n, (Q_perp *ᵥ u) i * p (x i) = 0 := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨α, rfl⟩ := hq
    have hcol : ∑ i : Fin n, (Q_perp *ᵥ u) i * RadialBasis.euclideanMonomial d α.1 (x i) =
        ∑ k : Fin K, u k * (Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x) k α := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        RadialBasis.polyEvalMatrix_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hcol, hperp]; simp
  | zero => simp
  | add q₁ q₂ _ _ hq₁ hq₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hq₁, hq₂, add_zero]
  | smul r q _ hq =>
    have hpull : (∑ i : Fin n, (Q_perp *ᵥ u) i * (r • q) (x i)) =
        r * ∑ i : Fin n, (Q_perp *ᵥ u) i * q (x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hpull, hq, mul_zero]

/-- **Positive definiteness of the projected signed PHS matrix**: for order $\ell \ge 1$,
polynomial degree $\lfloor \ell/2 \rfloor \le \mathrm{deg}$, distinct unisolvent nodes $x$,
and a full-column-rank orthogonal complement $Q_\perp$ annihilating the polynomial evaluation
matrix, the projected matrix $(-1)^{\lfloor \ell/2 \rfloor + 1} Q_\perp^\top M Q_\perp$ is
strictly positive definite. -/
theorem posDef_projectedSignedPhsMatrix {n K d ℓ deg : ℕ}
    (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hQp : Q_perpᵀ.HasFullRowRank)
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) :
    ((-1 : ℝ) ^ (ℓ / 2 + 1) •
      (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp)).PosDef := by
  let A : Matrix (Fin K) (Fin K) ℝ :=
    (-1 : ℝ) ^ (ℓ / 2 + 1) • (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp)
  have hA_symm : A.IsSymm := by
    have hM := RadialBasis.isSymm_phsKernelMatrix ℓ x
    dsimp only [A]
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA_symm fun u hu ↦ ?_
  have hinj_Qp : Function.Injective Q_perp.mulVec := by
    simpa only [Matrix.transpose_transpose] using hQp.transpose_mulVec_injective
  let c : Fin n → ℝ := Q_perp *ᵥ u
  have hc_ne : c ≠ 0 := fun hc0 ↦ hu (hinj_Qp (hc0.trans (Matrix.mulVec_zero Q_perp).symm))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel i₀.pos).symm⟩
  subst hm
  have hcpd := (Matrix.isStrictlyCPD_iff.mp
    (RadialBasis.isStrictlyCPD_signedPolyharmonicKernel (d := d) hℓ hdeg)).2
    m x hx c hc_ne (sum_mul_mem_annihilator_of_transpose_mul_eq_zero hperp u)
  have hquad : star u ⬝ᵥ (A *ᵥ u) =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        c a * c b * RadialBasis.signedPolyharmonicKernel ℓ (x a) (x b) := by
    have h1 : star u ⬝ᵥ (A *ᵥ u) =
        (-1 : ℝ) ^ (ℓ / 2 + 1) * (c ⬝ᵥ (RadialBasis.phsKernelMatrix ℓ x *ᵥ c)) := by
      simp only [A, Matrix.smul_mulVec, dotProduct_smul, star_trivial, smul_eq_mul]
      congr 1
      calc u ⬝ᵥ ((Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp) *ᵥ u)
          = u ⬝ᵥ (Q_perpᵀ *ᵥ (RadialBasis.phsKernelMatrix ℓ x *ᵥ c)) := by
            simp only [c, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (u ᵥ* Q_perpᵀ) ⬝ᵥ (RadialBasis.phsKernelMatrix ℓ x *ᵥ c) :=
            Matrix.dotProduct_mulVec u Q_perpᵀ _
        _ = c ⬝ᵥ (RadialBasis.phsKernelMatrix ℓ x *ᵥ c) := by
            rw [Matrix.vecMul_transpose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, RadialBasis.phsKernelMatrix_apply,
      RadialBasis.signedPolyharmonicKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hquad]
  exact hcpd

/-- **Positive definiteness of the projected thin-plate spline matrix**: for `1 ≤ deg`, distinct
nodes `x`, and a full-column-rank orthogonal complement `Q_perp` annihilating the
polynomial evaluation matrix, `Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp` is strictly
positive definite. -/
theorem posDef_projectedTpsMatrix {n K d deg : ℕ}
    (hdeg : 1 ≤ deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hQp : Q_perpᵀ.HasFullRowRank)
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) :
    (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp).PosDef := by
  simpa using posDef_projectedSignedPhsMatrix (by decide : 0 < 2) hdeg hx hQp hperp

end SequentialReductionAndPosDef

/-! ### 4. Translation and Domain-Scaling Invariance -/

section TranslationAndScaling

/-- **Translation invariance of the PHS kernel matrix**: shifting all nodes by a constant vector
`ξ` leaves `RadialBasis.phsKernelMatrix ℓ` unchanged. -/
theorem phsKernelMatrix_add_const (ℓ : ℕ) {d : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    RadialBasis.phsKernelMatrix ℓ (fun i ↦ x i + ξ) = RadialBasis.phsKernelMatrix ℓ x := by
  ext i j
  simp only [RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_def,
    add_sub_add_right_eq_sub]

/-- **Scaling homogeneity of odd-order PHS kernel matrices**: for odd `ℓ` and `0 ≤ ρ`,
`RadialBasis.phsKernelMatrix ℓ (fun i ↦ ρ • x i) = ρ ^ ℓ • RadialBasis.phsKernelMatrix ℓ x`. -/
theorem phsKernelMatrix_smul_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) {d : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    RadialBasis.phsKernelMatrix ℓ (fun i ↦ ρ • x i) =
      ρ ^ ℓ • RadialBasis.phsKernelMatrix ℓ x := by
  ext i j
  simp only [RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_def,
    RadialBasis.polyharmonicProfile_of_odd hℓ, Matrix.smul_apply, smul_eq_mul, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hρ, mul_pow]

/-- **Scaling decomposition of even-order PHS kernel matrices**: for positive even `ℓ` and
`0 < ρ`, scaling the nodes by `ρ` produces `ρ ^ ℓ • M + (ρ ^ ℓ * Real.log ρ) • sqDistPowMatrix`. -/
theorem phsKernelMatrix_smul_of_even {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (hℓ : Even ℓ)
    {d : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    RadialBasis.phsKernelMatrix ℓ (fun i ↦ ρ • x i) =
      ρ ^ ℓ • RadialBasis.phsKernelMatrix ℓ x +
        (ρ ^ ℓ * Real.log ρ) • sqDistPowMatrix d (ℓ / 2) x := by
  obtain ⟨m, rfl⟩ := hℓ
  have hm_pos : 0 < m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  ext i j
  simp only [RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_def,
    RadialBasis.polyharmonicProfile_of_even ⟨m, rfl⟩, Matrix.add_apply, Matrix.smul_apply,
    sqDistPowMatrix_apply, smul_eq_mul, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le, hdiv]
  set r : ℝ := ‖x i - x j‖
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · have h2m : m + m ≠ 0 := by omega
    simp [hr0, zero_pow h2m, zero_pow hm_pos.ne']
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr_ne)
    rw [Real.log_mul hρ.ne' hr_pos.ne', mul_pow]
    have hpow : (r ^ 2) ^ m = r ^ (m + m) := by rw [← pow_mul, two_mul]
    rw [hpow]; ring

/-- **Scaling decomposition of the thin-plate spline kernel matrix** ($\ell = 2$):
$M(\rho) = \rho^2 M + (\rho^2 \log \rho) \, [\norm{x_i - x_j}^2]_{i,j}$. -/
theorem tpsKernelMatrix_smul {d : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    RadialBasis.phsKernelMatrix 2 (fun j ↦ ρ • x j) =
      ρ ^ 2 • RadialBasis.phsKernelMatrix 2 x +
        (ρ ^ 2 * Real.log ρ) • sqDistMatrix d x := by
  simpa [sqDistMatrix_def] using
    phsKernelMatrix_smul_of_even (by decide : 0 < 2) (by decide : Even 2) x hρ

/-- **Annihilation of low-degree squared-distance powers**: for `m ≤ deg` and `Q_perp`
satisfying `Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0`, we have
`Q_perpᵀ * sqDistPowMatrix d m x * Q_perp = 0`. -/
theorem transpose_mul_sqDistPowMatrix_mul_eq_zero {n K d deg m : ℕ}
    (hm : m ≤ deg) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) :
    Q_perpᵀ * sqDistPowMatrix d m x * Q_perp = 0 := by
  have hann : ∀ u : Fin K → ℝ, ∀ p ∈ RadialBasis.euclideanPolySubspace d deg,
      ∑ i : Fin n, (Q_perp *ᵥ u) i * p (x i) = 0 :=
    sum_mul_mem_annihilator_of_transpose_mul_eq_zero hperp
  ext k₁ k₂
  rw [Matrix.zero_apply]
  let c₁ : Fin n → ℝ := fun i ↦ Q_perp i k₁
  let c₂ : Fin n → ℝ := fun i ↦ Q_perp i k₂
  have hc₁ : ∀ p ∈ RadialBasis.euclideanPolySubspace d deg, ∑ i : Fin n, c₁ i * p (x i) = 0 := by
    intro p hp
    simpa [c₁, Matrix.mulVec, dotProduct, Pi.single_apply] using hann (Pi.single k₁ 1) p hp
  have hc₂ : ∀ p ∈ RadialBasis.euclideanPolySubspace d deg, ∑ i : Fin n, c₂ i * p (x i) = 0 := by
    intro p hp
    simpa [c₂, Matrix.mulVec, dotProduct, Pi.single_apply] using hann (Pi.single k₂ 1) p hp
  have hc₁₂ : ∀ p ∈ RadialBasis.euclideanPolySubspace d deg,
      ∑ i : Fin n, (c₁ i + c₂ i) * p (x i) = 0 := fun p hp ↦ by
    simp only [add_mul, Finset.sum_add_distrib, hc₁ p hp, hc₂ p hp, add_zero]
  have h1 := RadialBasis.sum_sq_norm_sub_pow_eq_zero hc₁ hm
  have h2 := RadialBasis.sum_sq_norm_sub_pow_eq_zero hc₂ hm
  have h12 := RadialBasis.sum_sq_norm_sub_pow_eq_zero hc₁₂ hm
  have hentry : (Q_perpᵀ * sqDistPowMatrix d m x * Q_perp) k₁ k₂ =
      ∑ a : Fin n, ∑ b : Fin n, c₁ a * c₂ b * (‖x a - x b‖ ^ 2) ^ m := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sqDistPowMatrix_apply, c₁, c₂]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hcross : (∑ a : Fin n, ∑ b : Fin n, c₂ a * c₁ b * (‖x a - x b‖ ^ 2) ^ m) =
      ∑ a : Fin n, ∑ b : Fin n, c₁ a * c₂ b * (‖x a - x b‖ ^ 2) ^ m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm (c₂ b) (c₁ a), norm_sub_rev (x b) (x a)]
  have hpol_num : 2 * (∑ a : Fin n, ∑ b : Fin n, c₁ a * c₂ b * (‖x a - x b‖ ^ 2) ^ m) =
      (∑ a : Fin n, ∑ b : Fin n, (c₁ a + c₂ a) * (c₁ b + c₂ b) * (‖x a - x b‖ ^ 2) ^ m) -
        (∑ a : Fin n, ∑ b : Fin n, c₁ a * c₁ b * (‖x a - x b‖ ^ 2) ^ m) -
        (∑ a : Fin n, ∑ b : Fin n, c₂ a * c₂ b * (‖x a - x b‖ ^ 2) ^ m) := by
    have hexp :
        (∑ a : Fin n, ∑ b : Fin n, (c₁ a + c₂ a) * (c₁ b + c₂ b) * (‖x a - x b‖ ^ 2) ^ m) =
          (∑ a : Fin n, ∑ b : Fin n, c₁ a * c₁ b * (‖x a - x b‖ ^ 2) ^ m) +
          (∑ a : Fin n, ∑ b : Fin n, c₂ a * c₁ b * (‖x a - x b‖ ^ 2) ^ m) +
          (∑ a : Fin n, ∑ b : Fin n, c₁ a * c₂ b * (‖x a - x b‖ ^ 2) ^ m) +
          (∑ a : Fin n, ∑ b : Fin n, c₂ a * c₂ b * (‖x a - x b‖ ^ 2) ^ m) := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, add_assoc]
    rw [hexp, hcross]
    linarith
  rw [hentry]
  linarith

/-- **Scale invariance of the projected PHS kernel matrix**: for `0 < ℓ`, `ℓ / 2 ≤ deg`,
`Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0`, and `0 < ρ`, conjugating
`RadialBasis.phsKernelMatrix ℓ (fun j ↦ ρ • x j)` by `Q_perp` scales by `ρ ^ ℓ`. -/
theorem projectedPhsKernelMatrix_smul {n K d ℓ deg : ℕ}
    (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ (fun j ↦ ρ • x j) * Q_perp =
      ρ ^ ℓ • (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp) := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [phsKernelMatrix_smul_of_even hℓ hev x hρ, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      transpose_mul_sqDistPowMatrix_mul_eq_zero hdeg hperp, smul_zero, add_zero]
  · rw [phsKernelMatrix_smul_of_odd hodd x hρ.le, Matrix.mul_smul, Matrix.smul_mul]

private def bivariatePolySubspace (d m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ
    {F | ∃ k₁ k₂ : ℕ, k₁ + k₂ ≤ m ∧
      ∃ p ∈ RadialBasis.euclideanPolySubspace d k₁,
      ∃ q ∈ RadialBasis.euclideanPolySubspace d k₂,
        F = fun u v ↦ p u * q v}

private lemma mul_mem_bivariatePolySubspace {d m₁ m₂ : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : F ∈ bivariatePolySubspace d m₁) (hG : G ∈ bivariatePolySubspace d m₂) :
    F * G ∈ bivariatePolySubspace d (m₁ + m₂) := by
  induction hF using Submodule.span_induction with
  | mem F₁ hF₁ =>
    obtain ⟨k₁, k₂, hk, p₁, hp₁, q₁, hq₁, rfl⟩ := hF₁
    induction hG using Submodule.span_induction with
    | mem G₁ hG₁ =>
      obtain ⟨l₁, l₂, hl, p₂, hp₂, q₂, hq₂, rfl⟩ := hG₁
      refine Submodule.subset_span ⟨k₁ + l₁, k₂ + l₂, by omega,
        p₁ * p₂, RadialBasis.mul_mem_euclideanPolySubspace hp₁ hp₂,
        q₁ * q₂, RadialBasis.mul_mem_euclideanPolySubspace hq₁ hq₂,
        by ext u v; simp [Pi.mul_apply]; ring⟩
    | zero => simp
    | add G₁ G₂ _ _ h₁ h₂ =>
      simpa [mul_add] using (bivariatePolySubspace d (m₁ + m₂)).add_mem h₁ h₂
    | smul c G₁ _ h₁ =>
      rw [show (fun u v ↦ p₁ u * q₁ v) * (c • G₁) = c • ((fun u v ↦ p₁ u * q₁ v) * G₁) by
        ext u v; simp [mul_left_comm]]
      exact (bivariatePolySubspace d (m₁ + m₂)).smul_mem c h₁
  | zero => simp
  | add F₁ F₂ _ _ h₁ h₂ =>
    simpa [add_mul] using (bivariatePolySubspace d (m₁ + m₂)).add_mem h₁ h₂
  | smul c F₁ _ h₁ =>
    rw [show (c • F₁) * G = c • (F₁ * G) by ext u v; simp [mul_assoc]]
    exact (bivariatePolySubspace d (m₁ + m₂)).smul_mem c h₁

private lemma sq_norm_sub_mem_bivariatePolySubspace (d : ℕ) :
    (fun u v : EuclideanSpace ℝ (Fin d) ↦ ‖u - v‖ ^ 2) ∈ bivariatePolySubspace d 2 := by
  have hexpand : (fun u v : EuclideanSpace ℝ (Fin d) ↦ ‖u - v‖ ^ 2) =
      ∑ i : Fin d,
        ((fun u v ↦ (u i) ^ 2 * (1 : ℝ)) +
         (-2 : ℝ) • (fun u v ↦ (u i) * (v i)) +
         (fun u v ↦ (1 : ℝ) * (v i) ^ 2)) := by
    ext u v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand]
  refine (bivariatePolySubspace d 2).sum_mem fun i _ ↦ ?_
  let xi : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ u i
  let xi2 : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (u i) ^ 2
  let c1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  have hxi : xi ∈ RadialBasis.euclideanPolySubspace d 1 := by
    rw [show xi = RadialBasis.euclideanMonomial d (Pi.single i 1) from
      funext fun u ↦ (RadialBasis.euclideanMonomial_single_one d i u).symm]
    exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace
      (by classical simp [Pi.single_apply])
  have hxi2 : xi2 ∈ RadialBasis.euclideanPolySubspace d 2 := by
    rw [show xi2 = xi * xi by ext u; simp [xi2, xi, sq]]
    simpa only [Nat.reduceAdd] using RadialBasis.mul_mem_euclideanPolySubspace hxi hxi
  have h1 : c1 ∈ RadialBasis.euclideanPolySubspace d 0 :=
    RadialBasis.const_mem_euclideanPolySubspace d 0 1
  refine (bivariatePolySubspace d 2).add_mem
    ((bivariatePolySubspace d 2).add_mem ?_ ((bivariatePolySubspace d 2).smul_mem (-2) ?_)) ?_
  · exact Submodule.subset_span ⟨2, 0, le_rfl, xi2, hxi2, c1, h1, rfl⟩
  · exact Submodule.subset_span ⟨1, 1, le_rfl, xi, hxi, xi, hxi, rfl⟩
  · exact Submodule.subset_span ⟨0, 2, le_rfl, c1, h1, xi2, hxi2, rfl⟩

private lemma sq_norm_sub_pow_mem_bivariatePolySubspace (d m : ℕ) :
    (fun u v : EuclideanSpace ℝ (Fin d) ↦ (‖u - v‖ ^ 2) ^ m) ∈
      bivariatePolySubspace d (2 * m) := by
  induction m with
  | zero =>
    let c1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    exact Submodule.subset_span ⟨0, 0, le_rfl,
      c1, RadialBasis.const_mem_euclideanPolySubspace d 0 1,
      c1, RadialBasis.const_mem_euclideanPolySubspace d 0 1, by ext u v; simp [c1]⟩
  | succ m ih =>
    rw [show (fun u v : EuclideanSpace ℝ (Fin d) ↦ (‖u - v‖ ^ 2) ^ (m + 1)) =
        (fun u v ↦ (‖u - v‖ ^ 2) ^ m) * (fun u v ↦ ‖u - v‖ ^ 2) by ext u v; simp [pow_succ],
      Nat.mul_succ]
    exact mul_mem_bivariatePolySubspace ih (sq_norm_sub_mem_bivariatePolySubspace d)

private lemma sum_mul_sq_norm_sub_pow_mem_euclideanPolySubspace {d deg m : ℕ} {ι : Type*}
    [Fintype ι] {x : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hann : ∀ p ∈ RadialBasis.euclideanPolySubspace d deg, ∑ j, c j * p (x j) = 0)
    (hm : m ≤ deg) :
    (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j, c j * (‖z - x j‖ ^ 2) ^ m) ∈
      RadialBasis.euclideanPolySubspace d deg := by
  suffices hgen : ∀ F ∈ bivariatePolySubspace d (2 * m),
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j, c j * F z (x j)) ∈
        RadialBasis.euclideanPolySubspace d deg from
    hgen _ (sq_norm_sub_pow_mem_bivariatePolySubspace d m)
  intro F hF
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨k₁, k₂, hk, p, hp, q, hq, rfl⟩ := hG
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j, c j * (p z * q (x j))) =
        (∑ j, c j * q (x j)) • p := by
      ext z
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun]
    rcases le_or_gt k₁ deg with hk₁ | hk₁
    · exact (RadialBasis.euclideanPolySubspace d deg).smul_mem _
        (RadialBasis.monotone_euclideanPolySubspace d hk₁ hp)
    · have hk₂ : k₂ ≤ deg := by omega
      rw [hann q (RadialBasis.monotone_euclideanPolySubspace d hk₂ hq), zero_smul]
      exact (RadialBasis.euclideanPolySubspace d deg).zero_mem
  | zero =>
    simp_rw [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact (RadialBasis.euclideanPolySubspace d deg).zero_mem
  | add G₁ G₂ _ _ h₁ h₂ =>
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j, c j * (G₁ + G₂) z (x j)) =
        (fun z ↦ ∑ j, c j * G₁ z (x j)) + (fun z ↦ ∑ j, c j * G₂ z (x j)) := by
      ext z
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hfun]
    exact (RadialBasis.euclideanPolySubspace d deg).add_mem h₁ h₂
  | smul r G _ hG =>
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j, c j * (r • G) z (x j)) =
        r • (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j, c j * G z (x j)) := by
      ext z
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun]
    exact (RadialBasis.euclideanPolySubspace d deg).smul_mem r hG

private lemma eq_sum_euclideanPolyBasis_repr {d deg : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace d deg)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∑ α : MvPolynomial.PrincipalLattice d deg,
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨p, hp⟩ α *
        RadialBasis.euclideanMonomial d α.1 z = p z := by
  have hfun : (∑ α : MvPolynomial.PrincipalLattice d deg,
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨p, hp⟩ α •
        RadialBasis.euclideanMonomial d α.1) = p := by
    have h := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace d deg))
      ((RadialBasis.euclideanPolyBasis d deg).sum_repr ⟨p, hp⟩)
    simpa only [Submodule.subtype_apply, map_sum, map_smul,
      RadialBasis.coe_euclideanPolyBasis] using h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hfun z

private lemma sum_mul_euclideanMonomial_mem {d deg : ℕ}
    (a : MvPolynomial.PrincipalLattice d deg → ℝ) :
    (fun u ↦ ∑ α, a α * RadialBasis.euclideanMonomial d α.1 u) ∈
      RadialBasis.euclideanPolySubspace d deg := by
  have hfun : (fun u ↦ ∑ α, a α * RadialBasis.euclideanMonomial d α.1 u) =
      ∑ α : MvPolynomial.PrincipalLattice d deg,
        a α • RadialBasis.euclideanMonomial d α.1 := by
    ext u; simp [Finset.sum_apply]
  rw [hfun]
  exact (RadialBasis.euclideanPolySubspace d deg).sum_mem fun α _ ↦
    (RadialBasis.euclideanPolySubspace d deg).smul_mem (a α)
      (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace α.2)

private lemma sum_mul_eq_zero_of_monomials {d deg : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hmon : ∀ α : MvPolynomial.PrincipalLattice d deg,
      ∑ i, c i * RadialBasis.euclideanMonomial d α.1 (x i) = 0)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ RadialBasis.euclideanPolySubspace d deg) :
    ∑ i, c i * q (x i) = 0 := by
  have hq_exp : ∀ i, q (x i) = ∑ α,
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨q, hq⟩ α *
        RadialBasis.euclideanMonomial d α.1 (x i) :=
    fun i ↦ (eq_sum_euclideanPolyBasis_repr hq (x i)).symm
  calc ∑ i, c i * q (x i) =
        ∑ i, ∑ α, c i * ((RadialBasis.euclideanPolyBasis d deg).repr ⟨q, hq⟩ α *
          RadialBasis.euclideanMonomial d α.1 (x i)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hq_exp i, Finset.mul_sum]
    _ = ∑ α, (RadialBasis.euclideanPolyBasis d deg).repr ⟨q, hq⟩ α *
          ∑ i, c i * RadialBasis.euclideanMonomial d α.1 (x i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by simp [hmon]

private lemma isUnit_phsSaddleMatrix_smul {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg (fun i ↦ ρ • x i)) := by
  have hx : Function.Injective x := by
    intro i j hij
    by_contra hne
    let v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ :=
      Pi.single (Sum.inl i) (1 : ℝ) - Pi.single (Sum.inl j) (1 : ℝ)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hi := congrFun hv0 (Sum.inl i)
      simp [v, hne] at hi
    have hmul : RadialBasis.phsSaddleMatrix d ℓ deg x *ᵥ v = 0 := by
      ext k
      cases k with
      | inl m =>
        simp only [v, Matrix.mulVec, dotProduct, RadialBasis.phsSaddleMatrix_def,
          RadialBasis.phsKernelMatrix_apply, Matrix.fromBlocks_apply₁₁, Fintype.sum_sum_type,
          Pi.sub_apply, Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_zero,
          Finset.sum_const_zero, add_zero, mul_sub, Finset.sum_sub_distrib]
        simp [hij]
      | inr α =>
        simp only [v, Matrix.mulVec, dotProduct, RadialBasis.phsSaddleMatrix_def,
          Matrix.fromBlocks_apply₂₁, Fintype.sum_sum_type, Pi.sub_apply, Pi.single_apply,
          Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
          mul_sub, Finset.sum_sub_distrib]
        simp [hij]
    exact hv_ne (Matrix.mulVec_injective_iff_isUnit.mpr hunit
      (hmul.trans (Matrix.mulVec_zero _).symm))
  have huni : RadialBasis.IsPolyUnisolventOn d deg x := by
    by_contra hnot
    exact RadialBasis.not_isUnit_phsSaddleMatrix_of_not_isPolyUnisolventOn hnot hunit
  have hx' : Function.Injective (fun i ↦ ρ • x i) := by
    intro i j hij
    dsimp only at hij
    apply hx
    rw [← inv_smul_smul₀ hρ.ne' (x i), ← inv_smul_smul₀ hρ.ne' (x j), hij]
  have huni' : RadialBasis.IsPolyUnisolventOn d deg (fun i ↦ ρ • x i) := by
    let A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun z ↦ ρ • z
        invFun := fun z ↦ ρ⁻¹ • z
        left_inv := fun z ↦ inv_smul_smul₀ hρ.ne' z
        right_inv := fun z ↦ smul_inv_smul₀ hρ.ne' z
        map_add' := fun u v ↦ smul_add ρ u v
        map_smul' := fun r u ↦ smul_comm ρ r u }
    convert (RadialBasis.isPolyUnisolventOn_comp_linearEquiv_add (x := x) A 0).mpr huni using 2
    simp [A]
  exact (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn hℓ hdeg hx').mpr huni'

private lemma phsCoeffs_smul_nodes_aux {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg) {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x))
    {ρ : ℝ} (hρ : 0 < ρ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ a' : MvPolynomial.PrincipalLattice d deg → ℝ,
      RadialBasis.phsCoeffs d ℓ deg (fun i ↦ ρ • x i) (fun y ↦ f (ρ⁻¹ • y)) =
        Sum.elim (fun j ↦ ρ⁻¹ ^ ℓ * RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j)) a' ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        (∑ j, (ρ⁻¹ ^ ℓ * RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j)) *
            RadialBasis.polyharmonicKernel ℓ (ρ • z) (ρ • x j) +
          ∑ α, a' α * RadialBasis.euclideanMonomial d α.1 (ρ • z)) =
        RadialBasis.polyharmonicInterpolant d ℓ deg x f z := by
  let x' : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ ρ • x i
  let f' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f (ρ⁻¹ • y)
  let c : ι → ℝ := fun j ↦ RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j)
  let a : MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun α ↦ RadialBasis.phsCoeffs d ℓ deg x f (Sum.inr α)
  let c' : ι → ℝ := fun j ↦ ρ⁻¹ ^ ℓ * c j
  have hsol_orig := RadialBasis.phsSaddleMatrix_mulVec_phsCoeffs hunit f
  have helim_orig : RadialBasis.phsCoeffs d ℓ deg x f = Sum.elim c a := by
    ext k; cases k <;> rfl
  rw [helim_orig, RadialBasis.phsSaddleMatrix_mulVec_iff] at hsol_orig
  have hc_ann : ∀ p ∈ RadialBasis.euclideanPolySubspace d deg, ∑ j, c j * p (x j) = 0 :=
    fun p hp ↦ sum_mul_eq_zero_of_monomials hsol_orig.2 hp
  have hc'_mon : ∀ α : MvPolynomial.PrincipalLattice d deg,
      ∑ j, c' j * RadialBasis.euclideanMonomial d α.1 (x' j) = 0 := by
    intro α
    have hmem : (fun z ↦ RadialBasis.euclideanMonomial d α.1 ((ρ • LinearMap.id) z + 0)) ∈
        RadialBasis.euclideanPolySubspace d deg :=
      RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace
        (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace α.2)
        (ρ • LinearMap.id) 0
    have hmem' : (fun z ↦ RadialBasis.euclideanMonomial d α.1 (ρ • z)) ∈
        RadialBasis.euclideanPolySubspace d deg := by
      convert hmem using 2
      simp
    have hpull : (∑ j, c' j * RadialBasis.euclideanMonomial d α.1 (x' j)) =
        ρ⁻¹ ^ ℓ * ∑ j, c j * RadialBasis.euclideanMonomial d α.1 (ρ • x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c', x', mul_assoc]
    rw [hpull, hc_ann _ hmem', mul_zero]
  rcases Nat.even_or_odd ℓ with hev | hodd
  · let q_corr : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ∑ j, c j * (‖z - x j‖ ^ 2) ^ (ℓ / 2)
    have hq_corr_mem : q_corr ∈ RadialBasis.euclideanPolySubspace d deg :=
      sum_mul_sq_norm_sub_pow_mem_euclideanPolySubspace hc_ann hdeg
    let p_orig : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ∑ α, a α * RadialBasis.euclideanMonomial d α.1 z
    let p_target : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ p_orig z - Real.log ρ * q_corr z
    have hp_target_mem : p_target ∈ RadialBasis.euclideanPolySubspace d deg :=
      (RadialBasis.euclideanPolySubspace d deg).sub_mem (sum_mul_euclideanMonomial_mem a)
        ((RadialBasis.euclideanPolySubspace d deg).smul_mem (Real.log ρ) hq_corr_mem)
    let p' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p_target (ρ⁻¹ • y)
    have hp'_mem : p' ∈ RadialBasis.euclideanPolySubspace d deg := by
      convert RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace
        hp_target_mem (ρ⁻¹ • LinearMap.id) 0 using 2
      simp [p']
    let a' : MvPolynomial.PrincipalLattice d deg → ℝ :=
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨p', hp'_mem⟩
    have ha'_eval : ∀ z : EuclideanSpace ℝ (Fin d),
        ∑ α, a' α * RadialBasis.euclideanMonomial d α.1 (ρ • z) = p_target z := by
      intro z
      rw [eq_sum_euclideanPolyBasis_repr hp'_mem (ρ • z)]
      simp only [p', smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    have hker_eval : ∀ z : EuclideanSpace ℝ (Fin d),
        (∑ j, c' j * RadialBasis.polyharmonicKernel ℓ (ρ • z) (ρ • x j)) =
          (∑ j, c j * RadialBasis.polyharmonicKernel ℓ z (x j)) +
            Real.log ρ * q_corr z := by
      intro z
      obtain ⟨m, rfl⟩ := hev
      have hm_pos : 0 < m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      have hterm : ∀ j : ι,
          c' j * RadialBasis.polyharmonicKernel (m + m) (ρ • z) (ρ • x j) =
            c j * RadialBasis.polyharmonicKernel (m + m) z (x j) +
              Real.log ρ * (c j * (‖z - x j‖ ^ 2) ^ m) := by
        intro j
        simp only [c', RadialBasis.polyharmonicKernel_def,
          RadialBasis.polyharmonicProfile_of_even ⟨m, rfl⟩, ← smul_sub, norm_smul,
          Real.norm_of_nonneg hρ.le]
        set r : ℝ := ‖z - x j‖
        rcases eq_or_ne r 0 with hr0 | hr_ne
        · have h2m : m + m ≠ 0 := by omega
          simp [hr0, zero_pow h2m, zero_pow hm_pos.ne']
        · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr_ne)
          rw [Real.log_mul hρ.ne' hr_pos.ne', mul_pow]
          have hpow : (r ^ 2) ^ m = r ^ (m + m) := by rw [← pow_mul, two_mul]
          rw [hpow]
          have hinv : ρ⁻¹ ^ (m + m) * ρ ^ (m + m) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
          calc ρ⁻¹ ^ (m + m) * c j * ((ρ ^ (m + m) * r ^ (m + m)) * (Real.log ρ + Real.log r))
              = (ρ⁻¹ ^ (m + m) * ρ ^ (m + m)) * (c j * (r ^ (m + m) * Real.log r)) +
                  (ρ⁻¹ ^ (m + m) * ρ ^ (m + m)) * (Real.log ρ * (c j * r ^ (m + m))) := by
                ring
            _ = c j * (r ^ (m + m) * Real.log r) +
                  Real.log ρ * (c j * r ^ (m + m)) := by rw [hinv, one_mul, one_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, q_corr, hdiv]
    have hsol' : RadialBasis.phsSaddleMatrix d ℓ deg x' *ᵥ Sum.elim c' a' =
        Sum.elim (fun i ↦ f' (x' i)) 0 := by
      rw [RadialBasis.phsSaddleMatrix_mulVec_iff]
      refine ⟨fun i ↦ ?_, hc'_mon⟩
      simp only [x', f', smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      rw [hker_eval (x i), ha'_eval (x i)]
      simp only [p_target, p_orig]
      linarith [hsol_orig.1 i]
    have hcoeffs' : Sum.elim c' a' = RadialBasis.phsCoeffs d ℓ deg x' f' :=
      RadialBasis.phsCoeffs_eq_of_mulVec_eq (isUnit_phsSaddleMatrix_smul hℓ hdeg hunit hρ) hsol'
    refine ⟨a', hcoeffs'.symm, fun z ↦ ?_⟩
    rw [hker_eval z, ha'_eval z, RadialBasis.polyharmonicInterpolant_def]
    simp only [p_target, p_orig, c, a]; ring
  · let p_orig : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ∑ α, a α * RadialBasis.euclideanMonomial d α.1 z
    let p' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p_orig (ρ⁻¹ • y)
    have hp'_mem : p' ∈ RadialBasis.euclideanPolySubspace d deg := by
      convert RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace
        (sum_mul_euclideanMonomial_mem a) (ρ⁻¹ • LinearMap.id) 0 using 2
      simp [p', p_orig]
    let a' : MvPolynomial.PrincipalLattice d deg → ℝ :=
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨p', hp'_mem⟩
    have ha'_eval : ∀ z : EuclideanSpace ℝ (Fin d),
        ∑ α, a' α * RadialBasis.euclideanMonomial d α.1 (ρ • z) = p_orig z := by
      intro z
      rw [eq_sum_euclideanPolyBasis_repr hp'_mem (ρ • z)]
      simp only [p', smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    have hker_eval : ∀ z : EuclideanSpace ℝ (Fin d),
        (∑ j, c' j * RadialBasis.polyharmonicKernel ℓ (ρ • z) (ρ • x j)) =
          ∑ j, c j * RadialBasis.polyharmonicKernel ℓ z (x j) := by
      intro z
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c', RadialBasis.polyharmonicKernel_def,
        RadialBasis.polyharmonicProfile_of_odd hodd, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hρ.le, mul_pow]
      have hinv : ρ⁻¹ ^ ℓ * ρ ^ ℓ = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
      calc ρ⁻¹ ^ ℓ * c j * (ρ ^ ℓ * ‖z - x j‖ ^ ℓ)
          = (ρ⁻¹ ^ ℓ * ρ ^ ℓ) * (c j * ‖z - x j‖ ^ ℓ) := by ring
        _ = c j * ‖z - x j‖ ^ ℓ := by rw [hinv, one_mul]
    have hsol' : RadialBasis.phsSaddleMatrix d ℓ deg x' *ᵥ Sum.elim c' a' =
        Sum.elim (fun i ↦ f' (x' i)) 0 := by
      rw [RadialBasis.phsSaddleMatrix_mulVec_iff]
      refine ⟨fun i ↦ ?_, hc'_mon⟩
      simp only [x', f', smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      rw [hker_eval (x i), ha'_eval (x i)]
      exact hsol_orig.1 i
    have hcoeffs' : Sum.elim c' a' = RadialBasis.phsCoeffs d ℓ deg x' f' :=
      RadialBasis.phsCoeffs_eq_of_mulVec_eq (isUnit_phsSaddleMatrix_smul hℓ hdeg hunit hρ) hsol'
    refine ⟨a', hcoeffs'.symm, fun z ↦ ?_⟩
    rw [hker_eval z, ha'_eval z, RadialBasis.polyharmonicInterpolant_def]

/-- **Scaling law for radial PHS weights**: scaling the nodes by `ρ > 0` and rescaling the data
by `y ↦ f (ρ⁻¹ • y)` scales the radial weights `phsCoeffs ... (Sum.inl j)` by `ρ⁻¹ ^ ℓ`. -/
theorem phsCoeffs_smul_nodes_inl {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg) {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x))
    {ρ : ℝ} (hρ : 0 < ρ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : ι) :
    RadialBasis.phsCoeffs d ℓ deg (fun i ↦ ρ • x i) (fun y ↦ f (ρ⁻¹ • y)) (Sum.inl j) =
      ρ⁻¹ ^ ℓ * RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j) := by
  obtain ⟨a', hcoeffs, -⟩ := phsCoeffs_smul_nodes_aux hℓ hdeg hunit hρ f
  simpa only [Sum.elim_inl] using congrFun hcoeffs (Sum.inl j)

/-- **Domain-scaling invariance of the polyharmonic spline interpolant**: for any `ρ > 0`,
rescaling the nodes `x i ↦ ρ • x i` and data `f ↦ (fun y ↦ f (ρ⁻¹ • y))` leaves the
interpolant value at `ρ • z` unchanged. -/
theorem polyharmonicInterpolant_smul_nodes {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x))
    {ρ : ℝ} (hρ : 0 < ρ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    RadialBasis.polyharmonicInterpolant d ℓ deg (fun i ↦ ρ • x i)
        (fun y ↦ f (ρ⁻¹ • y)) (ρ • z) =
      RadialBasis.polyharmonicInterpolant d ℓ deg x f z := by
  obtain ⟨a', hcoeffs, heval⟩ := phsCoeffs_smul_nodes_aux hℓ hdeg hunit hρ f
  rw [RadialBasis.polyharmonicInterpolant_def, hcoeffs]
  simpa only [Sum.elim_inl, Sum.elim_inr] using heval z

end TranslationAndScaling

/-! ### 5. Source Erratum Counterexample and Concrete 2D TPS Witness -/

section ErratumAndWitness

private def principalLatticeFinTwoEquiv :
    Fin 2 ≃ MvPolynomial.PrincipalLattice 1 1 where
  toFun := ![⟨fun _ ↦ 0, by simp⟩, ⟨fun _ ↦ 1, by simp⟩]
  invFun α := if α.1 0 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv α := by
    ext j
    fin_cases j
    have hle := α.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hle
    dsimp only
    split_ifs with h0
    · simp [h0]
    · have h1 : α.1 0 = 1 := by omega
      simp [h1]

/-- **Erratum 1 counterexample**: in the block saddle-point system written with untransposed
bottom-left block `B`, even when `n = S = 2` on `EuclideanSpace ℝ (Fin 1)` (so the matrix
dimensions match), `Matrix.fromBlocks M B B 0 *ᵥ Sum.elim w β ≠ Sum.elim f 0` for interpolant
coefficients `(w, β)` satisfying nodal interpolation and the true transposed system
`Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0`. -/
theorem erratum_eq_phs_linsys_untransposed_counterexample :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (e : Fin 2 ≃ MvPolynomial.PrincipalLattice 1 1)
      (w β f : Fin 2 → ℝ),
      let M := RadialBasis.phsKernelMatrix 2 x
      let B := (RadialBasis.polyEvalMatrix 1 1 x).submatrix id e
      (∀ i, ∑ j, w j * RadialBasis.polyharmonicKernel 2 (x i) (x j) +
          ∑ s, β s * RadialBasis.euclideanMonomial 1 (e s).1 (x i) = f i) ∧
      Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0 ∧
      Matrix.fromBlocks M B B 0 *ᵥ Sum.elim w β ≠ Sum.elim f 0 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let e := principalLatticeFinTwoEquiv
  let w : Fin 2 → ℝ := ![1, -1]
  let β : Fin 2 → ℝ := ![1, 0]
  let f : Fin 2 → ℝ := ![1, 1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := RadialBasis.phsKernelMatrix 2 x
  let B : Matrix (Fin 2) (Fin 2) ℝ := (RadialBasis.polyEvalMatrix 1 1 x).submatrix id e
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 0]]
  have hM : M = 0 := by
    ext i j
    simp [M, x, RadialBasis.polyharmonicKernel_self]
  have hB : B = B₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, B₀, x, e, principalLatticeFinTwoEquiv, RadialBasis.euclideanMonomial_def]
  refine ⟨x, e, w, β, f, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [x, e, w, β, f, principalLatticeFinTwoEquiv, RadialBasis.polyharmonicKernel_self,
        RadialBasis.euclideanMonomial_def]
  · change Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0
    rw [hM, hB, Matrix.fromBlocks_mulVec]
    ext k
    cases k with
    | inl i => fin_cases i <;> simp [B₀, w, β, f, Matrix.mulVec, dotProduct]
    | inr s =>
      simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
      fin_cases s <;> simp [B₀, w]
  · change Matrix.fromBlocks M B B 0 *ᵥ Sum.elim w β ≠ Sum.elim f 0
    rw [hM, hB, Matrix.fromBlocks_mulVec]
    intro h
    have h0 := congrFun h (Sum.inr 0)
    simp [B₀, w, Matrix.mulVec, dotProduct] at h0

private def principalLatticeFinThreeEquiv :
    Fin 3 ≃ MvPolynomial.PrincipalLattice 2 1 where
  toFun := ![
    ⟨fun _ ↦ 0, by simp⟩,
    ⟨![1, 0], by simp⟩,
    ⟨![0, 1], by simp⟩]
  invFun α :=
    if α.1 0 = 1 then 1
    else if α.1 1 = 1 then 2
    else 0
  left_inv i := by fin_cases i <;> simp
  right_inv α := by
    have hle := α.2
    rw [Fin.sum_univ_two] at hle
    ext j
    dsimp only
    split_ifs with h0 h1
    · have h1' : α.1 1 = 0 := by omega
      fin_cases j <;> simp [h0, h1']
    · have h0' : α.1 0 = 0 := by omega
      fin_cases j <;> simp [h0', h1]
    · have h0' : α.1 0 = 0 := by omega
      have h1' : α.1 1 = 0 := by omega
      fin_cases j <;> simp [h0', h1']

/-- **Concrete 2D thin-plate spline QR and scaling witness**: on `EuclideanSpace ℝ (Fin 2)` with
4 unisolvent nodes (vertices of the unit square), `deg = 1` (`S = 3`, `K = 1`), and scaling factor
`ρ = 1 / 4`, there exists a thin QR complement `(Q, R, Q_perp)` such that `Q_perpᵀ * M * Q_perp`
is strictly positive definite and scales by `(1 / 4) ^ 2` under node rescaling `x ↦ (1 / 4) • x`. -/
theorem exists_tps_qr_scaling_witness_fin_two :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (e : Fin 3 ≃ MvPolynomial.PrincipalLattice 2 1)
      (Q : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
      (Q_perp : Matrix (Fin 4) (Fin 1) ℝ),
      Function.Injective x ∧
      RadialBasis.IsPolyUnisolventOn 2 1 x ∧
      IsThinQRComplement ((RadialBasis.polyEvalMatrix 2 1 x).submatrix id e) Q R Q_perp ∧
      (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp).PosDef ∧
      Q_perpᵀ * RadialBasis.phsKernelMatrix 2 (fun j ↦ (1 / 4 : ℝ) • x j) * Q_perp =
        (1 / 4 : ℝ) ^ 2 • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![
    WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![1, 1]]
  have hx : Function.Injective x := by
    intro i j hij
    have h0 : x i 0 = x j 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 : x i 1 = x j 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 h1 ⊢
  have huni : RadialBasis.IsPolyUnisolventOn 2 1 x := by
    rw [RadialBasis.isPolyUnisolventOn_iff]
    intro p hp hvan
    let c : MvPolynomial.PrincipalLattice 2 1 → ℝ :=
      (RadialBasis.euclideanPolyBasis 2 1).repr ⟨p, hp⟩
    have hp_eq : ∀ z, p z = ∑ α : MvPolynomial.PrincipalLattice 2 1,
        c α * RadialBasis.euclideanMonomial 2 α.1 z :=
      fun z ↦ (eq_sum_euclideanPolyBasis_repr hp z).symm
    have hsum3 : ∀ z, p z =
        c (principalLatticeFinThreeEquiv 0) *
          RadialBasis.euclideanMonomial 2 (principalLatticeFinThreeEquiv 0).1 z +
        c (principalLatticeFinThreeEquiv 1) *
          RadialBasis.euclideanMonomial 2 (principalLatticeFinThreeEquiv 1).1 z +
        c (principalLatticeFinThreeEquiv 2) *
          RadialBasis.euclideanMonomial 2 (principalLatticeFinThreeEquiv 2).1 z := by
      intro z
      rw [hp_eq z, ← Equiv.sum_comp principalLatticeFinThreeEquiv, Fin.sum_univ_three, add_assoc]
    have hv0 := hvan 0
    have hv1 := hvan 1
    have hv2 := hvan 2
    rw [hsum3 (x 0)] at hv0
    rw [hsum3 (x 1)] at hv1
    rw [hsum3 (x 2)] at hv2
    have hx00 : x 0 0 = 0 := rfl
    have hx01 : x 0 1 = 0 := rfl
    have hx10 : x 1 0 = 1 := rfl
    have hx11 : x 1 1 = 0 := rfl
    have hx20 : x 2 0 = 0 := rfl
    have hx21 : x 2 1 = 1 := rfl
    simp only [principalLatticeFinThreeEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two,
      hx00, hx01, hx10, hx11, hx20, hx21, pow_zero, pow_one, mul_one, mul_zero, add_zero]
      at hv0 hv1 hv2
    have hc0 : c (principalLatticeFinThreeEquiv 0) = 0 := hv0
    have hc1 : c (principalLatticeFinThreeEquiv 1) = 0 := by
      change c ⟨![1, 0], _⟩ = 0
      change c ⟨fun _ ↦ 0, _⟩ = 0 at hc0
      linarith
    have hc2 : c (principalLatticeFinThreeEquiv 2) = 0 := by
      change c ⟨![0, 1], _⟩ = 0
      change c ⟨fun _ ↦ 0, _⟩ = 0 at hc0
      linarith
    ext z
    rw [hsum3 z, hc0, hc1, hc2]
    simp
  obtain ⟨Q, R, Q_perp, hqr⟩ :=
    exists_isThinQRComplement_polyEvalMatrix principalLatticeFinThreeEquiv huni
  have hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix 2 1 x = 0 :=
    q_perp_transpose_mul_polyEvalMatrix_eq_zero principalLatticeFinThreeEquiv hqr
  have hpos : (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp).PosDef :=
    posDef_projectedTpsMatrix le_rfl hx hqr.hasFullRowRank_q_perp_transpose hperp
  have hscale : Q_perpᵀ * RadialBasis.phsKernelMatrix 2 (fun j ↦ (1 / 4 : ℝ) • x j) * Q_perp =
      (1 / 4 : ℝ) ^ 2 • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) :=
    projectedPhsKernelMatrix_smul (by decide : 0 < 2) le_rfl hperp (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨x, principalLatticeFinThreeEquiv, Q, R, Q_perp, hx, huni, hqr, hpos, hscale⟩

end ErratumAndWitness

end Papers.arxiv_2608_11462
