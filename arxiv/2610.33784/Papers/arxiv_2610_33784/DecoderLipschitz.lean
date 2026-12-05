module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Koike, Benjamin Peherstorfer,
   Elizabeth Qian, "Greedy Orthogonal Polynomial Manifolds with Lipschitz Control for
   Dimensionality Reduction and Reduced Modeling", arXiv:2610.33784 (v1),
   https://arxiv.org/abs/2610.33784. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2610_33784.OrthogonalLeastSquares

import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Decoder Jacobian Orthogonality and Convex-Domain Lipschitz Bound

Formalizes the Fréchet derivative of the orthogonal polynomial manifold decoder, Pythagorean
orthogonality between the linear encoder modes and nonlinear coefficient columns, the operator-norm
Jacobian bound, global Lipschitz continuity on convex reduced-coordinate domains, and convexity and
compactness of the dilated bounding box (`arXiv:2610.33784v1`).

## Main declarations

- **Decoder map & Fréchet derivative**: `Papers.«arxiv-2610.33784».featureDecoder`,
  `Papers.«arxiv-2610.33784».decoderJacobianCLM`,
  `Papers.«arxiv-2610.33784».hasFDerivAt_featureDecoder`.
- **Orthogonality & Jacobian norm bounds**:
  `Papers.«arxiv-2610.33784».inner_toEuclideanLin_colVec_eq_zero`,
  `Papers.«arxiv-2610.33784».norm_decoderJacobianCLM_apply_sq`,
  `Papers.«arxiv-2610.33784».opNorm_decoderJacobianCLM_sq_le`,
  `Papers.«arxiv-2610.33784».opNorm_sup_decoderJacobianCLM_sq_le`,
  `Papers.«arxiv-2610.33784».lipschitzOnWith_featureDecoder_of_convex`.
- **Polynomial feature gradients & compact convex domains**:
  `Papers.«arxiv-2610.33784».polyGrad`,
  `Papers.«arxiv-2610.33784».hasGradientAt_mvPolynomial_eval`,
  `Papers.«arxiv-2610.33784».continuous_polyGrad`,
  `Papers.«arxiv-2610.33784».lipschitzOnWith_polyFeatureDecoder_of_compact_convex`.
- **Dilated reduced-coordinate bounding box**: `Papers.«arxiv-2610.33784».axisBoundingBox`,
  `Papers.«arxiv-2610.33784».dilatedBox`, `Papers.«arxiv-2610.33784».convex_axisBoundingBox`,
  `Papers.«arxiv-2610.33784».convex_dilatedBox`,
  `Papers.«arxiv-2610.33784».isCompact_axisBoundingBox`,
  `Papers.«arxiv-2610.33784».isCompact_dilatedBox`.

## Source correspondence

- `sections/method.tex` (`\label{sec:lipschitz_constant}`):
  - `\label{eq:lipschitz_bound_generic}`: `decoderJacobianCLM`, `hasFDerivAt_featureDecoder`,
    `norm_decoderJacobianCLM_apply_sq`, `opNorm_decoderJacobianCLM_sq_le`,
    `opNorm_sup_decoderJacobianCLM_sq_le`, `lipschitzOnWith_featureDecoder_of_convex`,
    `lipschitzOnWith_polyFeatureDecoder_of_compact_convex`
- `sections/numerics.tex` (`\label{sec:numerics:setup}`, Lipschitz bound settings):
  - `axisBoundingBox`, `dilatedBox`, `convex_dilatedBox`,
    `isCompact_axisBoundingBox`, `isCompact_dilatedBox`

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2610_33784

/-! ### 1. Decoder map, Jacobian operator, and Fréchet differentiability -/

section Jacobian

variable {N n m : ℕ}

/-- The polynomial manifold decoder `Γ(ŝ) = s_ref + V ŝ + ∑_{k=1}^m b_k q_k(ŝ)` evaluated from
scalar feature functions `q_1, …, q_m : ℝ^n → ℝ` and coefficient matrix `B ∈ ℝ^{N × m}`. -/
def featureDecoder (sref : EuclideanSpace ℝ (Fin N)) (V : Matrix (Fin N) (Fin n) ℝ)
    (B : Matrix (Fin N) (Fin m) ℝ) (q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (shat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  sref + V.toEuclideanLin shat + ∑ k : Fin m, q k shat • colVec B k

theorem featureDecoder_def (sref : EuclideanSpace ℝ (Fin N)) (V : Matrix (Fin N) (Fin n) ℝ)
    (B : Matrix (Fin N) (Fin m) ℝ) (q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (shat : EuclideanSpace ℝ (Fin n)) :
    featureDecoder sref V B q shat =
      sref + V.toEuclideanLin shat + ∑ k : Fin m, q k shat • colVec B k := by
  rfl

/-- `featureDecoder` agrees with `polyManifoldDecoder` applied to `ŝ ↦ (q_1(ŝ), …, q_m(ŝ))`. -/
theorem featureDecoder_eq_polyManifoldDecoder (sref : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin n) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (shat : EuclideanSpace ℝ (Fin n)) :
    featureDecoder sref V B q shat =
      polyManifoldDecoder V sref B (fun z ↦ WithLp.toLp 2 (fun k ↦ q k z)) shat := by
  ext i
  simp [featureDecoder_def, polyManifoldDecoder_apply, affineDecoder_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, colVec_ofLp, mul_comm]

/-- The Jacobian continuous linear map `J_Γ(ŝ) x = V x + ∑_{k=1}^m ⟨g_k, x⟩ b_k` at a point
with feature gradients `g_k = ∇q_k(ŝ)`. -/
def decoderJacobianCLM (V : Matrix (Fin N) (Fin n) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  V.toEuclideanLin.toContinuousLinearMap +
    ∑ k : Fin m, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g k)).smulRight
      (colVec B k)

theorem decoderJacobianCLM_def (V : Matrix (Fin N) (Fin n) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    decoderJacobianCLM V B g =
      V.toEuclideanLin.toContinuousLinearMap +
        ∑ k : Fin m, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g k)).smulRight
          (colVec B k) := by
  rfl

@[simp]
theorem decoderJacobianCLM_apply (V : Matrix (Fin N) (Fin n) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    decoderJacobianCLM V B g x =
      V.toEuclideanLin x + ∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k := by
  simp [decoderJacobianCLM_def]

/-- If each feature `q_k` admits gradient `g_k(ŝ)` at `ŝ`, then `featureDecoder` has Fréchet
derivative `decoderJacobianCLM V B (fun k ↦ g_k ŝ)` at `ŝ`. -/
theorem hasFDerivAt_featureDecoder (sref : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin n) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (shat : EuclideanSpace ℝ (Fin n))
    (hq : ∀ k : Fin m, HasGradientAt (q k) (g k shat) shat) :
    HasFDerivAt (featureDecoder sref V B q)
      (decoderJacobianCLM V B (fun k ↦ g k shat)) shat := by
  have hlin :
      HasFDerivAt (fun z ↦ sref + V.toEuclideanLin.toContinuousLinearMap z)
        V.toEuclideanLin.toContinuousLinearMap shat :=
    (V.toEuclideanLin.toContinuousLinearMap.hasFDerivAt).const_add sref
  have hnonlin :
      HasFDerivAt (fun z ↦ ∑ k : Fin m, q k z • colVec B k)
        (∑ k : Fin m, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g k shat)).smulRight
          (colVec B k)) shat :=
    HasFDerivAt.fun_sum fun k _ ↦ (hq k).hasFDerivAt.smul_const (colVec B k)
  exact hlin.add hnonlin

end Jacobian

/-! ### 2. Column-space orthogonality and Jacobian operator-norm bound -/

section LipschitzBound

variable {N n M m : ℕ}

/-- If `Vᵀ * B = 0`, then `V x` is orthogonal in `ℝ^N` to every column `b_k` of `B`. -/
theorem inner_toEuclideanLin_colVec_eq_zero {V : Matrix (Fin N) (Fin n) ℝ}
    {B : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * B = 0)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    ⟪V.toEuclideanLin x, colVec B k⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, colVec_ofLp,
    RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum]
  calc ∑ i : Fin N, ∑ r : Fin n, B i k * (V i r * x.ofLp r)
      = ∑ r : Fin n, x.ofLp r * ∑ i : Fin N, Vᵀ r i * B i k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.transpose_apply]
        ring
    _ = ∑ r : Fin n, x.ofLp r * (Vᵀ * B) r k := by
        simp only [Matrix.mul_apply]
    _ = 0 := by
        have hrow : ∀ r : Fin n, (Vᵀ * B) r k = 0 := fun r ↦ by
          have := congr_fun hVB r
          exact congr_fun this k
        simp [hrow]

/-- When `V` has orthonormal columns (`Vᵀ * V = 1`), `‖V x‖_2 = ‖x‖_2`. -/
theorem norm_toEuclideanLin_of_isOrthonormalCols {V : Matrix (Fin N) (Fin n) ℝ}
    (hV : V.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin n)) :
    ‖V.toEuclideanLin x‖ = ‖x‖ := by
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hsq : ‖V.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : Fin N, ∑ r₁ : Fin n, ∑ r₂ : Fin n, (V i r₁ * x.ofLp r₁) * (V i r₂ * x.ofLp r₂)
        = ∑ r₁ : Fin n, ∑ r₂ : Fin n,
            x.ofLp r₁ * (x.ofLp r₂ * ∑ i : Fin N, Vᵀ r₁ i * V i r₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.transpose_apply]
          ring
      _ = ∑ r₁ : Fin n, ∑ r₂ : Fin n,
            x.ofLp r₁ * (x.ofLp r₂ * (1 : Matrix (Fin n) (Fin n) ℝ) r₁ r₂) := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
          have h12 : ∑ i : Fin N, Vᵀ r₁ i * V i r₂ = (Vᵀ * V) r₁ r₂ := by
            simp only [Matrix.mul_apply]
          rw [h12, hVtV]
      _ = ∑ r : Fin n, x.ofLp r * x.ofLp r := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          simp [Matrix.one_apply]
  nlinarith [norm_nonneg (V.toEuclideanLin x), norm_nonneg x]

/-- Pythagorean decomposition of `‖J_Γ(ŝ) x‖_2^2` when `V` has orthonormal columns and
`Vᵀ * B = 0`: `‖J_Γ(ŝ) x‖_2^2 = ‖x‖_2^2 + ‖∑_k ⟨g_k, x⟩ b_k‖_2^2`. -/
theorem norm_decoderJacobianCLM_apply_sq {V : Matrix (Fin N) (Fin n) ℝ}
    (hV : V.IsOrthonormalCols) {B : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * B = 0)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖decoderJacobianCLM V B g x‖ ^ 2 =
      ‖x‖ ^ 2 + ‖∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k‖ ^ 2 := by
  rw [decoderJacobianCLM_apply, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_toEuclideanLin_of_isOrthonormalCols hV]
  have horth : ⟪V.toEuclideanLin x, ∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k⟫_ℝ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right, inner_toEuclideanLin_colVec_eq_zero hVB x k, mul_zero]
  have horth' : ⟪∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k, V.toEuclideanLin x⟫_ℝ = 0 := by
    rw [real_inner_comm, horth]
  rw [horth, horth']
  ring

/-- Operator-norm squared bound on the decoder Jacobian:
`‖J_Γ(ŝ)‖^2 ≤ 1 + (2 / M) (∑_{k=1}^m η_k √a_k(B))^2`. -/
theorem opNorm_decoderJacobianCLM_sq_le (hM : 0 < M)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    {B : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * B = 0)
    {g : Fin m → EuclideanSpace ℝ (Fin n)} {η : Fin m → ℝ}
    (hg : ∀ k : Fin m, ‖g k‖ ≤ η k) :
    ‖decoderJacobianCLM V B g‖ ^ 2 ≤
      1 + (2 / (M : ℝ)) * (∑ k : Fin m, η k * Real.sqrt (featureImportance M B k)) ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hη_nonneg : ∀ k : Fin m, 0 ≤ η k := fun k ↦ (norm_nonneg (g k)).trans (hg k)
  have hsqrt_eq : ∀ k : Fin m,
      Real.sqrt (2 / (M : ℝ)) * Real.sqrt (featureImportance M B k) = ‖colVec B k‖ := by
    intro k
    rw [featureImportance_def, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (norm_nonneg (colVec B k))]
    congr 1
    field_simp
    exact Real.sq_sqrt (sq_nonneg _)
  have hsum_eq :
      Real.sqrt (2 / (M : ℝ)) * ∑ k : Fin m, η k * Real.sqrt (featureImportance M B k) =
        ∑ k : Fin m, η k * ‖colVec B k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hsqrt_eq k]
    ring
  set S : ℝ := ∑ k : Fin m, η k * ‖colVec B k‖
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη_nonneg k) (norm_nonneg (colVec B k))
  have hS_sq :
      S ^ 2 = (2 / (M : ℝ)) * (∑ k : Fin m, η k * Real.sqrt (featureImportance M B k)) ^ 2 := by
    rw [← hsum_eq, mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hS_sq]
  have hbound_vec : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖decoderJacobianCLM V B g x‖ ≤ Real.sqrt (1 + S ^ 2) * ‖x‖ := by
    intro x
    have hnonlin : ‖∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k‖ ≤ S * ‖x‖ := by
      calc ‖∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k‖
          ≤ ∑ k : Fin m, ‖⟪g k, x⟫_ℝ • colVec B k‖ := norm_sum_le _ _
        _ = ∑ k : Fin m, |⟪g k, x⟫_ℝ| * ‖colVec B k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ k : Fin m, (η k * ‖x‖) * ‖colVec B k‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (colVec B k))
            exact (abs_real_inner_le_norm (g k) x).trans
              (mul_le_mul_of_nonneg_right (hg k) (norm_nonneg x))
        _ = S * ‖x‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsq_le : ‖decoderJacobianCLM V B g x‖ ^ 2 ≤ (Real.sqrt (1 + S ^ 2) * ‖x‖) ^ 2 := by
      rw [norm_decoderJacobianCLM_apply_sq hV hVB g x, mul_pow,
        Real.sq_sqrt (by positivity)]
      have hnl_sq : ‖∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k‖ ^ 2 ≤ (S * ‖x‖) ^ 2 := by
        nlinarith [norm_nonneg (∑ k : Fin m, ⟪g k, x⟫_ℝ • colVec B k),
          mul_nonneg hS_nonneg (norm_nonneg x)]
      nlinarith
    nlinarith [norm_nonneg (decoderJacobianCLM V B g x),
      mul_nonneg (Real.sqrt_nonneg (1 + S ^ 2)) (norm_nonneg x)]
  have hop : ‖decoderJacobianCLM V B g‖ ≤ Real.sqrt (1 + S ^ 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound_vec
  nlinarith [norm_nonneg (decoderJacobianCLM V B g),
    Real.sq_sqrt (show 0 ≤ 1 + S ^ 2 by positivity)]

/-- Supremum Jacobian bound (`\label{eq:lipschitz_bound_generic}`):
`sup_{ŝ ∈ Ω} ‖J_Γ(ŝ)‖^2 ≤ 1 + (2 / M) (∑_{k=1}^m η_k √a_k(B))^2` where
`η_k = sup_{ŝ ∈ Ω} ‖g_k(ŝ)‖_2`. -/
theorem opNorm_sup_decoderJacobianCLM_sq_le (hM : 0 < M)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    {B : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * B = 0)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (hBdd : ∀ k : Fin m, BddAbove ((fun z ↦ ‖g k z‖) '' Ω)) :
    sSup ((fun z ↦ ‖decoderJacobianCLM V B (fun k ↦ g k z)‖ ^ 2) '' Ω) ≤
      1 + (2 / (M : ℝ)) *
        (∑ k : Fin m, sSup ((fun z ↦ ‖g k z‖) '' Ω) *
          Real.sqrt (featureImportance M B k)) ^ 2 := by
  refine csSup_le (hΩ_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact opNorm_decoderJacobianCLM_sq_le hM hV hVB fun k ↦ le_csSup (hBdd k) ⟨z, hz, rfl⟩

/-- On any convex domain `Ω ⊆ ℝ^n`, the polynomial manifold decoder `Γ` is Lipschitz on `Ω`
with constant `√(1 + (2 / M) (∑_{k=1}^m η_k √a_k(B))^2)`. -/
theorem lipschitzOnWith_featureDecoder_of_convex (hM : 0 < M)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    {B : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * B = 0)
    (sref : EuclideanSpace ℝ (Fin N))
    (q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    {η : Fin m → ℝ}
    (hq : ∀ k : Fin m, ∀ shat ∈ Ω, HasGradientAt (q k) (g k shat) shat)
    (hg : ∀ k : Fin m, ∀ shat ∈ Ω, ‖g k shat‖ ≤ η k) :
    LipschitzOnWith
      (Real.toNNReal (Real.sqrt
        (1 + (2 / (M : ℝ)) * (∑ k : Fin m, η k * Real.sqrt (featureImportance M B k)) ^ 2)))
      (featureDecoder sref V B q) Ω := by
  set L : ℝ :=
    Real.sqrt (1 + (2 / (M : ℝ)) * (∑ k : Fin m, η k * Real.sqrt (featureImportance M B k)) ^ 2)
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  refine hΩ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (f' := fun shat ↦ decoderJacobianCLM V B (fun k ↦ g k shat))
    (fun shat hshat ↦
      (hasFDerivAt_featureDecoder sref V B q g shat
        (fun k ↦ hq k shat hshat)).hasFDerivWithinAt)
    (fun shat hshat ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nonneg]
  have hsq := opNorm_decoderJacobianCLM_sq_le hM hV hVB (fun k ↦ hg k shat hshat)
  have hL_sq : L ^ 2 =
      1 + (2 / (M : ℝ)) * (∑ k : Fin m, η k * Real.sqrt (featureImportance M B k)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [norm_nonneg (decoderJacobianCLM V B (fun k ↦ g k shat))]

end LipschitzBound

/-! ### 3. Polynomial feature gradients and compact convex domains -/

section PolyFeatures

variable {N n M m : ℕ}

/-- Euclidean gradient vector `∇p(z) = (∂_{z_1} p(z), …, ∂_{z_n} p(z))` of a multivariate
polynomial `p ∈ ℝ[X_1, …, X_n]`. -/
def polyGrad (p : MvPolynomial (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun r : Fin n ↦ MvPolynomial.eval z.ofLp (MvPolynomial.pderiv r p))

theorem polyGrad_def (p : MvPolynomial (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    polyGrad p z =
      WithLp.toLp 2 (fun r : Fin n ↦ MvPolynomial.eval z.ofLp (MvPolynomial.pderiv r p)) := by
  rfl

@[simp]
theorem polyGrad_ofLp (p : MvPolynomial (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    (polyGrad p z).ofLp r = MvPolynomial.eval z.ofLp (MvPolynomial.pderiv r p) := by
  rfl

/-- Evaluation of a multivariate polynomial `p` on `EuclideanSpace ℝ (Fin n)` has gradient
`polyGrad p z` at every point `z`. -/
theorem hasGradientAt_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval w.ofLp p)
      (polyGrad p z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (p.hasFDerivAt_eval (EuclideanSpace.equiv (Fin n) ℝ z)).comp z
    (EuclideanSpace.equiv (Fin n) ℝ).hasFDerivAt
  convert hcomp using 1
  · ext v
    rfl
  · ext v
    simp [PiLp.inner_apply, polyGrad_ofLp, mul_comm]
    rfl

/-- The gradient map `z ↦ ∇p(z)` of a multivariate polynomial is continuous. -/
theorem continuous_polyGrad (p : MvPolynomial (Fin n) ℝ) :
    Continuous (polyGrad p) := by
  have hev : Continuous (fun w : Fin n → ℝ ↦
      fun r : Fin n ↦ MvPolynomial.eval w (MvPolynomial.pderiv r p)) :=
    continuous_pi fun r ↦ MvPolynomial.continuous_eval (p := MvPolynomial.pderiv r p)
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (hev.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)

/-- On any compact convex domain `Ω ⊆ ℝ^n`, the polynomial manifold decoder built from
multivariate polynomials `q_1, …, q_m` is Lipschitz on `Ω` with constant
`√(1 + (2 / M) (∑_{k=1}^m η_k √a_k(B))^2)` where `η_k = sup_{z ∈ Ω} ‖∇q_k(z)‖_2`. -/
theorem lipschitzOnWith_polyFeatureDecoder_of_compact_convex (hM : 0 < M)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    {B : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * B = 0)
    (sref : EuclideanSpace ℝ (Fin N)) (q : Fin m → MvPolynomial (Fin n) ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) :
    LipschitzOnWith
      (Real.toNNReal (Real.sqrt
        (1 + (2 / (M : ℝ)) *
          (∑ k : Fin m, sSup ((fun z ↦ ‖polyGrad (q k) z‖) '' Ω) *
            Real.sqrt (featureImportance M B k)) ^ 2)))
      (featureDecoder sref V B (fun k z ↦ MvPolynomial.eval z.ofLp (q k))) Ω := by
  refine lipschitzOnWith_featureDecoder_of_convex hM hV hVB sref
    (fun k z ↦ MvPolynomial.eval z.ofLp (q k)) (fun k z ↦ polyGrad (q k) z) hΩ_conv
    (fun k z _ ↦ hasGradientAt_mvPolynomial_eval (q k) z) (fun k z hz ↦ ?_)
  have hbdd : BddAbove ((fun w ↦ ‖polyGrad (q k) w‖) '' Ω) :=
    (hΩ_comp.image (continuous_polyGrad (q k)).norm).bddAbove
  exact le_csSup hbdd ⟨z, hz, rfl⟩

end PolyFeatures

/-! ### 4. Dilated reduced-coordinate bounding box -/

section DilatedBox

variable {n : ℕ}

/-- The smallest axis-aligned bounding box `Ω_0 = { z ∈ ℝ^n | ∀ r, lo r ≤ z_r ≤ hi r }`. -/
def axisBoundingBox (lo hi : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { z | ∀ r : Fin n, lo r ≤ z.ofLp r ∧ z.ofLp r ≤ hi r }

theorem axisBoundingBox_def (lo hi : Fin n → ℝ) :
    axisBoundingBox lo hi = { z | ∀ r : Fin n, lo r ≤ z.ofLp r ∧ z.ofLp r ≤ hi r } := by
  rfl

/-- The dilated domain `Ω_δ = ŝ_c + (1 + δ)(Ω_0 - ŝ_c)` used to bound feature gradients
away from the training coordinates. -/
def dilatedBox (sc : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun z ↦ sc + (1 + δ) • (z - sc)) '' Ω₀

theorem dilatedBox_def (sc : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    dilatedBox sc δ Ω₀ = (fun z ↦ sc + (1 + δ) • (z - sc)) '' Ω₀ := by
  rfl

/-- Every axis-aligned bounding box is convex. -/
theorem convex_axisBoundingBox (lo hi : Fin n → ℝ) : Convex ℝ (axisBoundingBox lo hi) := by
  intro x hx y hy a b ha hb hab r
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · calc lo r = (a + b) * lo r := by rw [hab, one_mul]
      _ = a * lo r + b * lo r := by ring
      _ ≤ a * x.ofLp r + b * y.ofLp r :=
          add_le_add (mul_le_mul_of_nonneg_left (hx r).1 ha)
            (mul_le_mul_of_nonneg_left (hy r).1 hb)
  · calc a * x.ofLp r + b * y.ofLp r
        ≤ a * hi r + b * hi r :=
          add_le_add (mul_le_mul_of_nonneg_left (hx r).2 ha)
            (mul_le_mul_of_nonneg_left (hy r).2 hb)
      _ = (a + b) * hi r := by ring
      _ = hi r := by rw [hab, one_mul]

/-- The dilated bounding box `Ω_δ = ŝ_c + (1 + δ)(Ω_0 - ŝ_c)` is convex whenever `Ω_0` is
convex. -/
theorem convex_dilatedBox (sc : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : Convex ℝ Ω₀) :
    Convex ℝ (dilatedBox sc δ Ω₀) := by
  let T : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z ↦ sc + (1 + δ) • (z - sc)
      linear := (1 + δ) • LinearMap.id
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
        module }
  exact hΩ₀.affine_image T

/-- Every axis-aligned bounding box `[lo, hi]` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_axisBoundingBox (lo hi : Fin n → ℝ) :
    IsCompact (axisBoundingBox lo hi) := by
  have heq : axisBoundingBox lo hi =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹'
        (Set.pi Set.univ fun r : Fin n ↦ Set.Icc (lo r) (hi r)) := by
    ext z
    simp [axisBoundingBox_def, Pi.le_def, forall_and]
  rw [heq, (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The dilated bounding box `Ω_δ` is compact whenever `Ω_0` is compact. -/
theorem isCompact_dilatedBox (sc : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsCompact Ω₀) :
    IsCompact (dilatedBox sc δ Ω₀) :=
  hΩ₀.image (by fun_prop)

end DilatedBox

end Papers.arxiv_2610_33784
