module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitriy Kompaneets,
"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a
Trade-Off Triangle for Scalar Summaries", arXiv:2606.11222 (v1),
https://arxiv.org/abs/2606.11222.
Original paper copyright (c) 2026 Dmitriy Kompaneets, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Rat

/-!
# The Semantic Information Law: Frame-Conditional Uniqueness (`arXiv:2606.11222`, §§2–3, App. A)

Formalizes **Section 2**, **Section 3** (`\label{sec:sil}`, Theorem 1
`\label{thm:sil}`), and **Appendix A** of Dmitriy Kompaneets,
*A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a Trade-Off
Triangle for Scalar Summaries* (`arXiv:2606.11222v1`), proved under standard Lean axioms.

Includes `embeddingMean`, Hermitian PSD `embeddingCov`, exact $r$-fold `replicateCloud`,
`semanticInfoLaw`, end-to-end Appendix A Theorem 1 directly on $F(\mu, C)$ (`IsSILMeanCovMeasure`,
`sil_meanCov_uniqueness`, `sil_meanCov_uniqueness_pos`, `isSILMeanCovMeasure_of_scale`) via
`Matrix.IsHermitian.spectral_theorem` and `Matrix.IsHermitian.rank_eq_card_non_zero_eigs`, the
reduced $(S, D)$ characterization (`IsSILFrameMeasure`, `sil_frame_uniqueness`), the benchmark
`silBenchmarkCloud`, and Case-1 raw-cloud counterexamples `not_continuous_semanticInfoLaw` and
`semanticInfoLaw_single_replicate_increases`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_11222

open scoped Matrix BigOperators RealInnerProductSpace

variable {k n : ℕ}

/-! ### Section 2: Embedding Cloud, Empirical Mean, and Empirical Covariance -/

/-- Empirical mean $\mu_T = \frac{1}{k} \sum_{i=1}^k e_i$. -/
def embeddingMean (X : Fin k → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (k : ℝ)⁻¹ • ∑ i : Fin k, X i

/-- Definitional expansion of `embeddingMean`. -/
theorem embeddingMean_def (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    embeddingMean X = (k : ℝ)⁻¹ • ∑ i : Fin k, X i := by rfl

/-- Coordinate evaluation of `embeddingMean`. -/
@[simp, grind =]
theorem embeddingMean_apply (X : Fin k → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    embeddingMean X a = (k : ℝ)⁻¹ * ∑ i : Fin k, X i a := by simp [embeddingMean, Finset.sum_apply]

/-- The empirical mean of a non-empty constant cloud equals the constant vector. -/
@[simp]
theorem embeddingMean_const (hk : 0 < k) (v : EuclideanSpace ℝ (Fin n)) :
    embeddingMean (fun _ : Fin k ↦ v) = v := by
  ext a; simp [Nat.cast_ne_zero.mpr hk.ne']

/-- Centered segment deviations sum to zero for any non-empty embedding cloud. -/
theorem sum_sub_embeddingMean_eq_zero (hk : 0 < k) (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin k, (X i - embeddingMean X) = 0 := by
  ext a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, embeddingMean_apply,
    nsmul_eq_mul, PiLp.zero_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_mul, sub_self]

/-- Translating all segment embeddings by $v$ translates `embeddingMean` by $v$. -/
theorem embeddingMean_add_const (hk : 0 < k)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    embeddingMean (fun i : Fin k ↦ X i + v) = embeddingMean X + v := by
  ext a
  simp only [embeddingMean_apply, PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_mul]

/-- Orthogonal equivariance of `embeddingMean`. -/
theorem embeddingMean_comp_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : embeddingMean (U ∘ X) = U (embeddingMean X) := by
  simp [embeddingMean, map_smul, map_sum]

/-- Empirical covariance $C_T = \frac{1}{k} \sum_{i=1}^k (e_i - \mu_T)(e_i - \mu_T)^\top$. -/
def embeddingCov (X : Fin k → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (k : ℝ)⁻¹ • ∑ i : Fin k,
    Matrix.of fun a b ↦ (X i - embeddingMean X) a * (X i - embeddingMean X) b

/-- Definitional expansion of `embeddingCov`. -/
theorem embeddingCov_def (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    embeddingCov X = (k : ℝ)⁻¹ • ∑ i : Fin k,
      Matrix.of fun a b ↦ (X i - embeddingMean X) a * (X i - embeddingMean X) b := by rfl

/-- Matrix entry evaluation of `embeddingCov`. -/
@[simp, grind =]
theorem embeddingCov_apply (X : Fin k → EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    embeddingCov X a b =
      (k : ℝ)⁻¹ * ∑ i : Fin k, (X i - embeddingMean X) a * (X i - embeddingMean X) b := by
  simp [embeddingCov, Matrix.sum_apply]

/-- The empirical covariance matrix of a constant embedding cloud is zero. -/
@[simp]
theorem embeddingCov_const (v : EuclideanSpace ℝ (Fin n)) :
    embeddingCov (fun _ : Fin k ↦ v) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> ext a b
  · simp [embeddingCov]
  · simp [embeddingMean_const hk]

/-- The empirical covariance matrix `embeddingCov X` is symmetric. -/
theorem isSymm_embeddingCov (X : Fin k → EuclideanSpace ℝ (Fin n)) : (embeddingCov X).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, embeddingCov_apply]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The empirical covariance matrix `embeddingCov X` is Hermitian. -/
theorem isHermitian_embeddingCov (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    (embeddingCov X).IsHermitian := by
  ext a b; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (isSymm_embeddingCov X) a) b

/-- Explicit sum-of-squares formula for the quadratic form $v^\top C_T v$. -/
theorem embeddingCov_quadraticForm_eq (X : Fin k → EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    dotProduct v ((embeddingCov X).mulVec v) =
      (k : ℝ)⁻¹ * ∑ i : Fin k, (∑ a : Fin n, v a * (X i - embeddingMean X) a) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, embeddingCov_apply, Finset.mul_sum, Finset.sum_mul, sq]
  trans ∑ a : Fin n, ∑ i : Fin k, ∑ b : Fin n,
      (k : ℝ)⁻¹ * (v a * (X i - embeddingMean X) a * (v b * (X i - embeddingMean X) b))
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Non-negativity of the quadratic form $v^\top C_T v \ge 0$ for `embeddingCov`. -/
theorem embeddingCov_quadraticForm_nonneg (X : Fin k → EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((embeddingCov X).mulVec v) := by
  rw [embeddingCov_quadraticForm_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The empirical covariance matrix `embeddingCov X` is positive semidefinite. -/
theorem posSemidef_embeddingCov (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    (embeddingCov X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨isHermitian_embeddingCov X, fun v ↦ by simpa using embeddingCov_quadraticForm_nonneg X v⟩

/-- Translation invariance of `embeddingCov`. -/
theorem embeddingCov_add_const (X : Fin k → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : embeddingCov (fun i : Fin k ↦ X i + v) = embeddingCov X := by
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> ext a b
  · simp [embeddingCov]
  · simp [embeddingCov_apply, embeddingMean_add_const hk]

/-! ### Exact Segment Replication & Orthogonal Rank Invariance -/

/-- Exact $r$-fold replication of a segment embedding cloud (`\label{sec:sil}`, Axiom 2). -/
def replicateCloud (r : ℕ) (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    Fin (r * k) → EuclideanSpace ℝ (Fin n) :=
  fun idx ↦ X (finProdFinEquiv.symm idx).2

/-- Definitional expansion of `replicateCloud`. -/
theorem replicateCloud_def (r : ℕ) (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    replicateCloud r X = fun idx ↦ X (finProdFinEquiv.symm idx).2 := by rfl

/-- Segment lookup in `replicateCloud`. -/
@[simp, grind =]
theorem replicateCloud_apply (r : ℕ) (X : Fin k → EuclideanSpace ℝ (Fin n)) (idx : Fin (r * k)) :
    replicateCloud r X idx = X (finProdFinEquiv.symm idx).2 := by rfl

/-- Summing any function over the $r$-fold replicated cloud multiplies the sum by $r$. -/
theorem sum_replicateCloud (r : ℕ) {M : Type*} [AddCommMonoid M]
    (X : Fin k → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → M) :
    ∑ idx : Fin (r * k), g (replicateCloud r X idx) = r • ∑ i : Fin k, g (X i) := by
  rw [← finProdFinEquiv.sum_comp]; simp [replicateCloud, Fintype.sum_prod_type]

/-- Exact $r$-fold replication preserves `embeddingMean` for $r > 0$. -/
theorem embeddingMean_replicateCloud {r : ℕ} (hr : 0 < r)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    embeddingMean (replicateCloud r X) = embeddingMean X := by
  ext a; rw [embeddingMean_apply, embeddingMean_apply, sum_replicateCloud r X (fun v ↦ v a)]
  simp only [nsmul_eq_mul, Nat.cast_mul, mul_inv_rev]
  rw [mul_assoc (k : ℝ)⁻¹, ← mul_assoc (r : ℝ)⁻¹,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), one_mul]

/-- Exact $r$-fold replication preserves `embeddingCov` for $r > 0$. -/
theorem embeddingCov_replicateCloud {r : ℕ} (hr : 0 < r)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    embeddingCov (replicateCloud r X) = embeddingCov X := by
  ext a b
  rw [embeddingCov_apply, embeddingCov_apply, embeddingMean_replicateCloud hr X,
    sum_replicateCloud r X (fun v ↦ (v - embeddingMean X) a * (v - embeddingMean X) b)]
  simp only [nsmul_eq_mul, Nat.cast_mul, mul_inv_rev]
  rw [mul_assoc (k : ℝ)⁻¹, ← mul_assoc (r : ℝ)⁻¹,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), one_mul]

/-- Exact $r$-fold replication preserves covariance rank for $r > 0$. -/
theorem rank_embeddingCov_replicateCloud {r : ℕ} (hr : 0 < r)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    (embeddingCov (replicateCloud r X)).rank = (embeddingCov X).rank := by
  rw [embeddingCov_replicateCloud hr X]

/-- Rescaling a matrix by any nonzero scalar $c \ne 0$ preserves its rank. -/
theorem rank_smul_pos (c : ℝ) (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    (c • M).rank = M.rank := by
  have hrange : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by rw [Matrix.mulVec_smul, hx]⟩, fun ⟨x, hx⟩ ↦
      ⟨c⁻¹ • x, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]⟩⟩
  rw [Matrix.rank, Matrix.rank, hrange]

/-- Action of `embeddingCov` as an inner-product-weighted sum in `EuclideanSpace ℝ (Fin n)`. -/
theorem embeddingCov_mulVec_eq (X : Fin k → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    (embeddingCov X).mulVec w.ofLp =
      ((k : ℝ)⁻¹ • ∑ i : Fin k, ⟪X i - embeddingMean X, w⟫ • (X i - embeddingMean X)).ofLp := by
  ext a
  simp only [Matrix.mulVec, dotProduct, embeddingCov_apply, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal invariance of covariance rank under linear isometry equivalences. -/
theorem rank_embeddingCov_comp_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    (embeddingCov (U ∘ X)).rank = (embeddingCov X).rank := by
  let φ : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans
      (U.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)))
  have hconj : ∀ v, (embeddingCov (U ∘ X)).mulVec (φ v) = φ ((embeddingCov X).mulVec v) := by
    intro v; let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    change (embeddingCov (U ∘ X)).mulVec (U w).ofLp =
      (U (WithLp.toLp 2 ((embeddingCov X).mulVec w.ofLp))).ofLp
    rw [embeddingCov_mulVec_eq (U ∘ X) (U w), embeddingCov_mulVec_eq X w]; congr 1
    have hsub : ∀ i, (U ∘ X) i - embeddingMean (U ∘ X) = U (X i - embeddingMean X) :=
      fun i ↦ by rw [Function.comp_apply, embeddingMean_comp_linearIsometryEquiv, ← map_sub]
    simp_rw [hsub, U.inner_map_map]; rw [map_smul, map_sum]; simp_rw [map_smul]
  have hrange : LinearMap.range (embeddingCov (U ∘ X)).mulVecLin =
      Submodule.map (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        (LinearMap.range (embeddingCov X).mulVecLin) := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(embeddingCov X).mulVec (φ.symm x), ⟨φ.symm x, rfl⟩,
        by rw [← hconj (φ.symm x), φ.apply_symm_apply, hx]⟩,
      fun ⟨_, ⟨x, hx⟩, hy⟩ ↦ ⟨φ x, by rw [hconj x, hx, hy]⟩⟩
  rw [Matrix.rank, Matrix.rank, hrange, LinearEquiv.finrank_map_eq]

/-! ### Section 3: The Semantic Information Law Scalar -/

/-- Frame-conditional SIL scalar $I_E(T) = \|\mu_T - \mu_0\| \cdot \mathrm{rank}(C_T)$. -/
def semanticInfoLaw (X : Fin k → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖embeddingMean X - μ₀‖ * ((embeddingCov X).rank : ℝ)

/-- Definitional expansion of `semanticInfoLaw`. -/
theorem semanticInfoLaw_def (X : Fin k → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) :
    semanticInfoLaw X μ₀ = ‖embeddingMean X - μ₀‖ * ((embeddingCov X).rank : ℝ) := by rfl

/-- Scaled SIL scalar $c \cdot \|\mu_T - \mu_0\| \cdot \mathrm{rank}(C_T)$. -/
def semanticInfoLawScaled (c : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * semanticInfoLaw X μ₀

/-- Definitional expansion of `semanticInfoLawScaled`. -/
theorem semanticInfoLawScaled_def (c : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) :
    semanticInfoLawScaled c X μ₀ = c * semanticInfoLaw X μ₀ := by rfl

/-- `semanticInfoLaw` is always non-negative. -/
theorem semanticInfoLaw_nonneg (X : Fin k → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) : 0 ≤ semanticInfoLaw X μ₀ := by
  rw [semanticInfoLaw_def]; positivity

/-- On a constant embedding cloud, `semanticInfoLaw` vanishes. -/
@[simp]
theorem semanticInfoLaw_const (v μ₀ : EuclideanSpace ℝ (Fin n)) :
    semanticInfoLaw (fun _ : Fin k ↦ v) μ₀ = 0 := by simp [semanticInfoLaw]

/-- When $\mu_X = \mu_0$, `semanticInfoLaw` vanishes. -/
theorem semanticInfoLaw_eq_zero_of_embeddingMean_eq (X : Fin k → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) (h : embeddingMean X = μ₀) :
    semanticInfoLaw X μ₀ = 0 := by simp [semanticInfoLaw, h]

/-- Invariance of `semanticInfoLaw` under exact $r$-fold cloud replication for $r > 0$. -/
theorem semanticInfoLaw_replicateCloud {r : ℕ} (hr : 0 < r)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n)) :
    semanticInfoLaw (replicateCloud r X) μ₀ = semanticInfoLaw X μ₀ := by
  simp [semanticInfoLaw, embeddingMean_replicateCloud hr, embeddingCov_replicateCloud hr]

/-- Orthogonal invariance of the mean shift norm $\|\mu_T - \mu_0\|$. -/
theorem norm_embeddingMean_comp_linearIsometryEquiv_sub
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (X : Fin k → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n)) :
    ‖embeddingMean (U ∘ X) - U μ₀‖ = ‖embeddingMean X - μ₀‖ := by
  rw [embeddingMean_comp_linearIsometryEquiv, ← map_sub, U.norm_map]

/-- Orthogonal invariance of `semanticInfoLaw` (Axiom 5). -/
theorem semanticInfoLaw_comp_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (X : Fin k → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n)) :
    semanticInfoLaw (U ∘ X) (U μ₀) = semanticInfoLaw X μ₀ := by
  simp [semanticInfoLaw, norm_embeddingMean_comp_linearIsometryEquiv_sub,
    rank_embeddingCov_comp_linearIsometryEquiv]

/-! ### Appendix A: Steps 1–5 Building Blocks -/

/-- Transitive action of the orthogonal group on spheres via Householder reflection. -/
theorem exists_linearIsometryEquiv_apply_eq_of_norm_eq
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : ‖x‖ = ‖y‖) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U x = y := by
  by_cases h : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ _, h⟩
  · let w : EuclideanSpace ℝ (Fin n) := x - y
    have hw_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun z ↦ z - (2 * ⟪w, z⟫ / ‖w‖ ^ 2) • w
        map_add' := fun z₁ z₂ ↦ by rw [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun c z ↦ by
          rw [RingHom.id_apply, smul_sub c z, smul_smul, real_inner_smul_right]; congr 2; ring }
    have hf_invol : ∀ z, f (f z) = z := fun z ↦ by
      dsimp [f]; rw [inner_sub_right, real_inner_smul_right, hww, sub_sub, ← add_smul,
        show 2 * ⟪w, z⟫ / ‖w‖ ^ 2 +
            2 * (⟪w, z⟫ - 2 * ⟪w, z⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 = 0 by
          rw [div_mul_cancel₀ _ hw_ne]; ring, zero_smul, sub_zero]
    have hf_norm : ∀ z, ‖f z‖ = ‖z‖ := fun z ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← real_inner_self_eq_norm_sq (f z), ← real_inner_self_eq_norm_sq z]; dsimp [f]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm w z, hww]
        have : 2 * ⟪w, z⟫ / ‖w‖ ^ 2 * (2 * ⟪w, z⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) =
            2 * (2 * ⟪w, z⟫ / ‖w‖ ^ 2 * ⟪w, z⟫) := by rw [div_mul_cancel₀ _ hw_ne]; ring
        linarith
    refine ⟨{ LinearEquiv.ofInvolutive f hf_invol with norm_map' := hf_norm }, ?_⟩
    change x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w = y
    have hwx : 2 * ⟪w, x⟫ = ‖w‖ ^ 2 := by
      dsimp [w]; rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm y x, hxy]; ring
    rw [hwx, div_self hw_ne, one_smul, sub_sub_cancel]

/-- **Appendix A, Step 1**: Rotation-invariant dependence on $\mu$ factors through
$\|\mu - \mu_0\|$. -/
theorem sil_step1_mean_shift_reduction (hn : 0 < n) (μ₀ : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h_orth : ∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) u,
      f (μ₀ + U (u - μ₀)) = f u) :
    ∃ g : ℝ → ℝ, ∀ u, f u = g ‖u - μ₀‖ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  refine ⟨fun s ↦ f (μ₀ + s • e₀), fun u ↦ ?_⟩
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq (u - μ₀) (‖u - μ₀‖ • e₀)
    (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), show ‖e₀‖ = 1 by simp [e₀], mul_one])
  rw [← h_orth U u, hU]

/-- **Appendix A, Steps 2–3 (Scale Elimination)**: Positive rescaling invariance reduces a
non-negative spectrum to its support $\{i \mid \lambda_i \ne 0\}$. -/
theorem sil_step2_step3_scale_to_support (D : (Fin n → ℝ) → ℝ)
    (h_scale : ∀ (c eig : Fin n → ℝ), (∀ i, 0 < c i) → D (fun i ↦ c i * eig i) = D eig)
    {eig₁ eig₂ : Fin n → ℝ} (h₁ : ∀ i, 0 ≤ eig₁ i) (h₂ : ∀ i, 0 ≤ eig₂ i)
    (h_supp : ∀ i, eig₁ i = 0 ↔ eig₂ i = 0) : D eig₁ = D eig₂ := by
  have hnorm : ∀ eig : Fin n → ℝ, (∀ i, 0 ≤ eig i) →
      D eig = D (fun i ↦ if eig i = 0 then 0 else 1) := fun eig heig ↦ by
    let c : Fin n → ℝ := fun i ↦ if eig i = 0 then 1 else (eig i)⁻¹
    rw [← h_scale c eig fun i ↦ by
      dsimp [c]
      split_ifs with h0
      · exact one_pos
      · exact inv_pos.mpr (lt_of_le_of_ne (heig i) (Ne.symm h0))]
    congr 1; ext i; dsimp [c]; split_ifs with h0
    · simp [h0]
    · exact inv_mul_cancel₀ h0
  rw [hnorm eig₁ h₁, hnorm eig₂ h₂]; congr 1; ext i; simp [h_supp i]

/-- **Appendix A, Steps 2–3 (Spectrum to Rank)**: Permutation- and support-only spectral
invariants depend solely on spectral rank $|\{i \mid \lambda_i \ne 0\}|$. -/
theorem sil_step2_step3_spectrum_to_rank (D : (Fin n → ℝ) → ℝ)
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (eig : Fin n → ℝ), D (eig ∘ σ) = D eig)
    (h_supp : ∀ eig₁ eig₂ : Fin n → ℝ, (∀ i, eig₁ i = 0 ↔ eig₂ i = 0) → D eig₁ = D eig₂)
    (eig₁ eig₂ : Fin n → ℝ)
    (h_rank : (Finset.univ.filter (fun i : Fin n ↦ eig₁ i ≠ 0)).card =
      (Finset.univ.filter (fun i : Fin n ↦ eig₂ i ≠ 0)).card) : D eig₁ = D eig₂ := by
  let p : Fin n → Prop := fun i ↦ eig₁ i ≠ 0
  let q : Fin n → Prop := fun i ↦ eig₂ i ≠ 0
  have hcpq : Fintype.card {i : Fin n // p i} = Fintype.card {i : Fin n // q i} := by
    simpa [p, q, Fintype.card_subtype] using h_rank
  let e₁ := (Fintype.equivOfCardEq hcpq).symm
  let e₂ : {i : Fin n // ¬q i} ≃ {i : Fin n // ¬p i} :=
    (Fintype.equivOfCardEq (show Fintype.card {i : Fin n // ¬p i} =
      Fintype.card {i : Fin n // ¬q i} by
        rw [Fintype.card_subtype_compl p, Fintype.card_subtype_compl q, hcpq])).symm
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl q).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p))
  rw [← h_perm σ eig₁]
  refine h_supp (eig₁ ∘ σ) eig₂ fun i ↦ not_iff_not.mp ?_
  change p (σ i) ↔ q i; dsimp [σ]
  by_cases hqi : q i
  · rw [Equiv.sumCompl_symm_apply_of_pos hqi]; simp [(e₁ ⟨i, hqi⟩).2, hqi]
  · rw [Equiv.sumCompl_symm_apply_of_neg hqi]; simp [(e₂ ⟨i, hqi⟩).2, hqi]

/-- **Appendix A, Step 4**: Any additive $G : \mathbb{N} \to \mathbb{R}$ satisfies
$G(d) = G(1) \cdot d$. -/
theorem sil_step4_nat_cauchy_add (G : ℕ → ℝ)
    (h_add : ∀ d₁ d₂ : ℕ, G (d₁ + d₂) = G d₁ + G d₂) (d : ℕ) : G d = G 1 * (d : ℝ) := by
  induction d with
  | zero =>
    have h0 : G 0 + G 0 = G 0 := by simpa using (h_add 0 0).symm
    have : G 0 = 0 := by linarith
    simp [this]
  | succ d ih => rw [h_add d 1, ih, Nat.cast_add, Nat.cast_one]; ring

/-- **Appendix A, Step 5 (Non-negative Domain)**: Continuous additive functions on $[0, \infty)$
satisfy $a(s) = a(1) \cdot s$. -/
theorem sil_step5_nonneg_cauchy_continuous (a : ℝ → ℝ)
    (h_add : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → a (s₁ + s₂) = a s₁ + a s₂)
    (h_cont : ContinuousOn a (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) : a s = a 1 * s := by
  have hnat : ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → a ((m : ℝ) * x) = (m : ℝ) * a x := fun m ↦ by
    induction m with
    | zero =>
      intro x _; have h0 : a 0 = a 0 + a 0 := by simpa using h_add 0 0 le_rfl le_rfl
      have : a 0 = 0 := by linarith
      simp [this]
    | succ m ih =>
      intro x hx; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        h_add ((m : ℝ) * x) x (mul_nonneg (Nat.cast_nonneg m) hx) hx, ih hx]; ring
  have hrat : ∀ q : ℚ, a |(q : ℝ)| = a 1 * |(q : ℝ)| := fun q ↦ by
    have hq_abs : |(q : ℝ)| = ((q.num.natAbs : ℕ) : ℝ) / ((q.den : ℕ) : ℝ) := by
      have hn : |(q.num : ℝ)| = ((q.num.natAbs : ℕ) : ℝ) := by
        rcases Int.natAbs_eq q.num with h | h <;> rw [h] <;> simp
      rw [Rat.cast_def, abs_div, abs_of_nonneg (a := (q.den : ℝ)) (Nat.cast_nonneg q.den), hn]
    have hd : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr q.pos).ne'
    exact mul_left_cancel₀ hd (by
      rw [← hnat q.den (abs_nonneg (q : ℝ)),
        show (q.den : ℝ) * |(q : ℝ)| = ((q.num.natAbs : ℕ) : ℝ) * 1 by
          rw [hq_abs, mul_div_cancel₀ _ hd, mul_one],
        hnat q.num.natAbs zero_le_one, hq_abs]; field_simp)
  have hfun : (fun x : ℝ ↦ a |x|) = (fun x : ℝ ↦ a 1 * |x|) :=
    Rat.denseRange_cast.equalizer (h_cont.comp_continuous continuous_abs fun _ ↦ abs_nonneg _)
      (continuous_const.mul continuous_abs) (funext hrat)
  simpa [abs_of_nonneg hs] using congrFun hfun s

/-- **Appendix A, Step 5 (Full Real Line)**: Continuous additive functions on $\mathbb{R}$
satisfy $a(s) = a(1) \cdot s$. -/
theorem sil_step5_real_cauchy_continuous (a : ℝ → ℝ)
    (h_add : ∀ s₁ s₂ : ℝ, a (s₁ + s₂) = a s₁ + a s₂) (h_cont : Continuous a) (s : ℝ) :
    a s = a 1 * s := by
  have h_nn : ∀ x : ℝ, 0 ≤ x → a x = a 1 * x := fun x hx ↦
    sil_step5_nonneg_cauchy_continuous a (fun s₁ s₂ _ _ ↦ h_add s₁ s₂) h_cont.continuousOn hx
  rcases le_total 0 s with hs | hs
  · exact h_nn s hs
  · have h0 : a 0 = 0 := by
      have h00 : a 0 = a 0 + a 0 := by simpa using h_add 0 0
      linarith
    have hneg : a s + a (-s) = 0 := by rw [← h_add s (-s), add_neg_cancel, h0]
    linarith [h_nn (-s) (neg_nonneg.mpr hs)]

/-! ### Appendix A: End-to-End Theorem 1 Derivation on $F(\mu, C)$ -/

/-- Full Appendix A structural axioms for a semantic information functional
$F(\mu, C)$ on mean vectors $\mu \in \mathbb{R}^n$ and PSD covariances $C$. -/
structure IsSILMeanCovMeasure (μ₀ : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop where
  /-- Axiom 5: orthogonal invariance of $\mu$ around $\mu_0$. -/
  orth_mean : ∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) μ C,
    C.PosSemidef → F (μ₀ + U (μ - μ₀)) C = F μ C
  /-- Axiom 5: orthogonal conjugation invariance of PSD $C$. -/
  orth_cov : ∀ (U : Matrix.unitaryGroup (Fin n) ℝ) μ C,
    C.PosSemidef → F μ (U.1 * C * star U.1) = F μ C
  /-- Axiom 2 / Step 3: positive diagonal eigenvalue rescaling invariance. -/
  scale_diag : ∀ μ (d c : Fin n → ℝ), (∀ i, 0 ≤ d i) → (∀ i, 0 < c i) →
    F μ (Matrix.diagonal (fun i ↦ c i * d i)) = F μ (Matrix.diagonal d)
  /-- Axiom 3: novelty monotonicity in $\|\mu - \mu_0\|$ for fixed PSD $C$. -/
  mono_shift : ∀ μ₁ μ₂ C, C.PosSemidef → ‖μ₁ - μ₀‖ ≤ ‖μ₂ - μ₀‖ → F μ₁ C ≤ F μ₂ C
  /-- Axiom 4 / Step 4: idea additivity across orthogonal-support non-negative diagonal $C$. -/
  add_rank : ∀ μ (d₁ d₂ : Fin n → ℝ), (∀ i, 0 ≤ d₁ i) → (∀ i, 0 ≤ d₂ i) →
    (∀ i, d₁ i = 0 ∨ d₂ i = 0) →
    F μ (Matrix.diagonal (d₁ + d₂)) = F μ (Matrix.diagonal d₁) + F μ (Matrix.diagonal d₂)
  /-- Axiom 4 / Step 5: idea additivity in shift norm along any unit vector $v$. -/
  add_shift : ∀ v, ‖v‖ = 1 → ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → ∀ C,
    C.PosSemidef → F (μ₀ + (s₁ + s₂) • v) C = F (μ₀ + s₁ • v) C + F (μ₀ + s₂ • v) C
  /-- Axiom 6: continuity of $s \mapsto F(\mu_0 + s v, C)$ on $[0, \infty)$. -/
  continuous_shift : ∀ v, ‖v‖ = 1 → ∀ C, C.PosSemidef →
    ContinuousOn (fun s : ℝ ↦ F (μ₀ + s • v) C) (Set.Ici 0)

private theorem posSemidef_diagonal_of_nonneg {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; by_cases h : i = j
             · subst h; simp
             · simp [Matrix.conjTranspose_apply, h, Ne.symm h], fun x ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)]

private def permUnitary (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℝ :=
  ⟨Matrix.of fun i j ↦ if σ i = j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, star_trivial,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.apply_symm_apply]
    · intro k _ hk; simp [show σ k ≠ i from fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h⟩

private theorem permUnitary_conj_diagonal (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    (permUnitary σ).1 * Matrix.diagonal d * star (permUnitary σ).1 = Matrix.diagonal (d ∘ σ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, permUnitary,
    Matrix.of_apply, star_trivial]
  have h1 : ∀ k : Fin n,
      (∑ x : Fin n, (if σ i = x then (1 : ℝ) else 0) * if x = k then d x else 0) =
        if σ i = k then d (σ i) else 0 := fun k ↦ by
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : σ i = k <;> simp [h]
    · intro x _ hx; simp [Ne.symm hx]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simp_rw [h1]; rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, Function.comp_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show σ j ≠ σ i from fun heq ↦ h (σ.injective heq).symm]
  · intro k _ hk; simp [Ne.symm hk]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem rank_unitary_conj (U : Matrix.unitaryGroup (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : (U.1 * C * star U.1).rank = C.rank := by
  have hUs : IsUnit (star U.1).det := by
    rw [← Matrix.UnitaryGroup.inv_val]; exact Matrix.UnitaryGroup.det_isUnit U⁻¹
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUs,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.UnitaryGroup.det_isUnit U)]

private def rankDiag (n r : ℕ) : Fin n → ℝ := fun i ↦ if (i : ℕ) < r then 1 else 0

private theorem rankDiag_nonneg (n r : ℕ) (i : Fin n) : 0 ≤ rankDiag n r i := by
  dsimp [rankDiag]; split_ifs <;> norm_num

private theorem card_filter_rankDiag {r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ rankDiag n r i ≠ 0)).card = r := by
  have hsub : Finset.univ.filter (fun i : Fin n ↦ rankDiag n r i ≠ 0) =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r) := by ext i; simp [rankDiag]
  rw [hsub, ← Fintype.card_subtype]
  simpa using Fintype.card_congr (α := {i : Fin n // (i : ℕ) < r}) (β := Fin r)
    ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩, fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hr⟩, j.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Converse of Theorem 1: for any $c \ge 0$, $F(\mu, C) = c \cdot \|\mu - \mu_0\| \cdot
\mathrm{rank}(C)$ satisfies `IsSILMeanCovMeasure μ₀`. -/
theorem isSILMeanCovMeasure_of_scale (μ₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ) (hc : 0 ≤ c) :
    IsSILMeanCovMeasure μ₀ (fun μ C ↦ c * ‖μ - μ₀‖ * (C.rank : ℝ)) where
  orth_mean U μ C _ := by rw [add_sub_cancel_left, U.norm_map]
  orth_cov U μ C _ := by rw [rank_unitary_conj U C]
  scale_diag μ d s _ hs := by
    rw [show (Matrix.diagonal (fun i ↦ s i * d i)).rank = (Matrix.diagonal d).rank by
      rw [Matrix.rank_diagonal, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp [(hs i).ne'])]
  mono_shift μ₁ μ₂ C _ hle :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc) (Nat.cast_nonneg _)
  add_rank μ d₁ d₂ _ _ hdisj := by
    have hr : (Matrix.diagonal (d₁ + d₂)).rank =
        (Matrix.diagonal d₁).rank + (Matrix.diagonal d₂).rank := by
      rw [Matrix.rank_diagonal, Matrix.rank_diagonal, Matrix.rank_diagonal,
        Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
        ← Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_filter]
          intro i _ h1 h2; rcases hdisj i with h | h <;> [exact h1 h; exact h2 h])]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Pi.add_apply]; rcases hdisj i with h | h <;> simp [h]
    rw [hr]; push_cast; ring
  add_shift v hv s₁ s₂ hs₁ hs₂ C _ := by
    have hn : ∀ s ≥ 0, ‖μ₀ + s • v - μ₀‖ = s := fun s hs ↦ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs, hv, mul_one]
    rw [hn s₁ hs₁, hn s₂ hs₂, hn (s₁ + s₂) (add_nonneg hs₁ hs₂)]; ring
  continuous_shift v _ C _ :=
    ((continuous_const.mul (((continuous_const.add
      (continuous_id.smul continuous_const)).sub continuous_const).norm)).mul
      continuous_const).continuousOn

private theorem sil_meanCov_eq_rankDiag {μ₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsSILMeanCovMeasure μ₀ F) (μ : EuclideanSpace ℝ (Fin n))
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    F μ C = F μ (Matrix.diagonal (rankDiag n C.rank)) := by
  have heig_nn : ∀ i, 0 ≤ hC.1.eigenvalues i := hC.eigenvalues_nonneg
  have hF_diag : F μ C = F μ (Matrix.diagonal hC.1.eigenvalues) := by
    conv_lhs => rw [show C = hC.1.eigenvectorUnitary.1 * Matrix.diagonal hC.1.eigenvalues *
      star hC.1.eigenvectorUnitary.1 by
      simpa [Unitary.conjStarAlgAut_apply] using hC.1.spectral_theorem]
    exact hF.orth_cov hC.1.eigenvectorUnitary μ _ (posSemidef_diagonal_of_nonneg heig_nn)
  rw [hF_diag]
  let D : (Fin n → ℝ) → ℝ := fun d ↦ F μ (Matrix.diagonal (fun i ↦ |d i|))
  have hD_perm : ∀ (σ : Equiv.Perm (Fin n)) d, D (d ∘ σ) = D d := fun σ d ↦ by
    change F μ (Matrix.diagonal ((fun i ↦ |d i|) ∘ σ)) = _
    rw [← permUnitary_conj_diagonal σ (fun i ↦ |d i|)]
    exact hF.orth_cov (permUnitary σ) μ _ (posSemidef_diagonal_of_nonneg fun _ ↦ abs_nonneg _)
  have hD_scale : ∀ (s d : Fin n → ℝ), (∀ i, 0 < s i) → D (fun i ↦ s i * d i) = D d :=
    fun s d hs ↦ by
      dsimp [D]
      rw [show (fun i ↦ |s i * d i|) = (fun i ↦ s i * |d i|) from
        funext fun i ↦ by rw [abs_mul, abs_of_pos (hs i)]]
      exact hF.scale_diag μ (fun i ↦ |d i|) s (fun _ ↦ abs_nonneg _) hs
  have hD_supp : ∀ (d₁ d₂ : Fin n → ℝ), (∀ i, d₁ i = 0 ↔ d₂ i = 0) → D d₁ = D d₂ :=
    fun d₁ d₂ hsupp ↦ by
      have hD_abs : ∀ d, D d = D (fun i ↦ |d i|) := fun d ↦ by dsimp [D]; simp [abs_abs]
      rw [hD_abs d₁, hD_abs d₂]
      exact sil_step2_step3_scale_to_support D hD_scale (fun _ ↦ abs_nonneg _)
        (fun _ ↦ abs_nonneg _) (fun i ↦ by simp [hsupp i])
  have hC_le : C.rank ≤ n := by
    rw [hC.1.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  have hEq := sil_step2_step3_spectrum_to_rank D hD_perm hD_supp hC.1.eigenvalues
    (rankDiag n C.rank) (by
      rw [card_filter_rankDiag hC_le, hC.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype])
  rw [← show D hC.1.eigenvalues = F μ (Matrix.diagonal hC.1.eigenvalues) by
      dsimp [D]; congr 2; ext i; exact abs_of_nonneg (heig_nn i),
    ← show D (rankDiag n C.rank) = F μ (Matrix.diagonal (rankDiag n C.rank)) by
      dsimp [D]; congr 2; ext i; exact abs_of_nonneg (rankDiag_nonneg n C.rank i), hEq]

/-- **Appendix A, Steps 2–3 on PSD Matrices**: Under `IsSILMeanCovMeasure`, the spectral theorem
reduces $F(\mu, C)$ on PSD matrices to depend only on $\mathrm{rank}(C)$. -/
theorem sil_meanCov_eq_of_rank_eq {μ₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsSILMeanCovMeasure μ₀ F) (μ : EuclideanSpace ℝ (Fin n))
    {C₁ C₂ : Matrix (Fin n) (Fin n) ℝ} (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (hrank : C₁.rank = C₂.rank) : F μ C₁ = F μ C₂ := by
  rw [sil_meanCov_eq_rankDiag hF μ hC₁, sil_meanCov_eq_rankDiag hF μ hC₂, hrank]

/-- **Theorem 1 (`\label{thm:sil}`, Appendix A `\label{app:sil}`) — End-to-End Uniqueness on
$F(\mu, C)$**: For $n > 0$, any `IsSILMeanCovMeasure μ₀ F` equals
$c \cdot \|\mu - \mu_0\| \cdot \mathrm{rank}(C)$ for some $c \ge 0$ on all PSD $C$, and equals
`semanticInfoLawScaled c X μ₀` on every segment embedding cloud $X$. -/
theorem sil_meanCov_uniqueness (hn : 0 < n) (μ₀ : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hF : IsSILMeanCovMeasure μ₀ F) :
    ∃ c ≥ 0,
      (∀ μ C, C.PosSemidef → F μ C = c * ‖μ - μ₀‖ * (C.rank : ℝ)) ∧
      (∀ {k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)),
        F (embeddingMean X) (embeddingCov X) = semanticInfoLawScaled c X μ₀) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let E₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (rankDiag n 1)
  have hE₁_psd : E₁.PosSemidef := posSemidef_diagonal_of_nonneg (rankDiag_nonneg n 1)
  let c : ℝ := F (μ₀ + e₀) E₁
  have hc_nn : 0 ≤ c := by
    have h0 := hF.add_shift e₀ he₀ 0 0 le_rfl le_rfl E₁ hE₁_psd
    simp only [add_zero, zero_smul] at h0
    have h := hF.mono_shift μ₀ (μ₀ + e₀) E₁ hE₁_psd
      (by rw [sub_self, norm_zero, add_sub_cancel_left, he₀]; exact zero_le_one)
    linarith
  have hrank_lin : ∀ (μ : EuclideanSpace ℝ (Fin n)) (r : ℕ), r ≤ n →
      F μ (Matrix.diagonal (rankDiag n r)) = F μ E₁ * (r : ℝ) := fun μ r ↦ by
    induction r with
    | zero =>
      intro _; have h := hF.add_rank μ 0 0 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ Or.inl rfl)
      simp only [add_zero] at h
      have hZ : F μ (Matrix.diagonal (0 : Fin n → ℝ)) = 0 := by linarith
      rw [show rankDiag n 0 = 0 by ext i; simp [rankDiag], hZ, Nat.cast_zero, mul_zero]
    | succ r ih =>
      intro hr
      let d₂ : Fin n → ℝ := fun i ↦ if (i : ℕ) = r then 1 else 0
      have hd₂_nn : ∀ i, 0 ≤ d₂ i := fun i ↦ by dsimp [d₂]; split_ifs <;> norm_num
      have hdisj : ∀ i, rankDiag n r i = 0 ∨ d₂ i = 0 := fun i ↦ by
        dsimp [rankDiag, d₂]; by_cases hlt : (i : ℕ) < r
        · exact Or.inr (ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne)
        · exact Or.inl (ite_eq_right_iff.mpr fun h ↦ absurd h hlt)
      have hsum : rankDiag n r + d₂ = rankDiag n (r + 1) := by
        ext i; dsimp [rankDiag, d₂]; by_cases hlt : (i : ℕ) < r
        · simp [hlt, Nat.lt_succ_of_lt hlt, hlt.ne]
        · by_cases heq : (i : ℕ) = r
          · subst heq; simp
          · simp [hlt, heq, show ¬ (i : ℕ) < r + 1 from fun h ↦
              (lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim hlt heq]
      have hd₂_rank : (Matrix.diagonal d₂).rank = 1 := by
        rw [Matrix.rank_diagonal, Fintype.card_subtype,
          show Finset.univ.filter (fun i : Fin n ↦ d₂ i ≠ 0) = {⟨r, hr⟩} by
            ext i; simp [d₂, Fin.ext_iff], Finset.card_singleton]
      rw [← hsum, hF.add_rank μ (rankDiag n r) d₂ (rankDiag_nonneg n r) hd₂_nn hdisj,
        ih (Nat.le_of_succ_le hr),
        sil_meanCov_eq_rankDiag hF μ (posSemidef_diagonal_of_nonneg hd₂_nn), hd₂_rank,
        Nat.cast_add, Nat.cast_one]; ring
  have hmain : ∀ μ C, C.PosSemidef → F μ C = c * ‖μ - μ₀‖ * (C.rank : ℝ) := fun μ C hC ↦ by
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq (μ - μ₀) (‖μ - μ₀‖ • e₀)
      (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one])
    have hC_le : C.rank ≤ n := by
      rw [hC.1.rank_eq_card_non_zero_eigs]
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    have h5 : F (μ₀ + ‖μ - μ₀‖ • e₀) E₁ = c * ‖μ - μ₀‖ := by
      simpa [c] using sil_step5_nonneg_cauchy_continuous (fun s ↦ F (μ₀ + s • e₀) E₁)
        (fun s₁ s₂ hs₁ hs₂ ↦ hF.add_shift e₀ he₀ s₁ s₂ hs₁ hs₂ E₁ hE₁_psd)
        (hF.continuous_shift e₀ he₀ E₁ hE₁_psd) (norm_nonneg (μ - μ₀))
    rw [← hF.orth_mean U μ C hC, hU, sil_meanCov_eq_rankDiag hF _ hC,
      hrank_lin _ C.rank hC_le, h5]
  refine ⟨c, hc_nn, hmain, fun X ↦ ?_⟩
  rw [hmain (embeddingMean X) (embeddingCov X) (posSemidef_embeddingCov X),
    semanticInfoLawScaled_def, semanticInfoLaw_def, mul_assoc]

/-- **Theorem 1 with Unique Positive Scale $c > 0$**. -/
theorem sil_meanCov_uniqueness_pos (hn : 0 < n) (μ₀ : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hF : IsSILMeanCovMeasure μ₀ F) (hpos : ∃ μ C, C.PosSemidef ∧ 0 < F μ C) :
    ∃! c : ℝ, 0 < c ∧
      (∀ μ C, C.PosSemidef → F μ C = c * ‖μ - μ₀‖ * (C.rank : ℝ)) ∧
      (∀ {k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)),
        F (embeddingMean X) (embeddingCov X) = semanticInfoLawScaled c X μ₀) := by
  obtain ⟨c, hc_nn, hmain, hcloud⟩ := sil_meanCov_uniqueness hn μ₀ F hF
  obtain ⟨μ₁, C₁, hC₁, hF₁⟩ := hpos
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun h0 ↦ by
    rw [hmain μ₁ C₁ hC₁, ← h0, zero_mul, zero_mul] at hF₁; exact lt_irrefl 0 hF₁
  refine ⟨c, ⟨hc_pos, hmain, hcloud⟩, fun c' ⟨_, hmain', _⟩ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  let E₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (rankDiag n 1)
  have hE₁_psd : E₁.PosSemidef := posSemidef_diagonal_of_nonneg (rankDiag_nonneg n 1)
  have h1 := hmain (μ₀ + e₀) E₁ hE₁_psd
  have h2 := hmain' (μ₀ + e₀) E₁ hE₁_psd
  rw [add_sub_cancel_left, show ‖e₀‖ = 1 by simp [e₀],
    show E₁.rank = 1 by rw [Matrix.rank_diagonal, Fintype.card_subtype, card_filter_rankDiag hn]]
    at h1 h2
  norm_num at h1 h2; linarith

/-! ### Reduced $(S, D)$ Frame-Conditional Characterization (Steps 4–6) -/

/-- Reduced frame-conditional SIL axioms on $(S, D) \in [0, \infty) \times \mathbb{N}$
(Steps 4–6 of Appendix A). -/
structure IsSILFrameMeasure (F : ℝ → ℕ → ℝ) : Prop where
  /-- Axiom 3: $F(\cdot, d)$ is non-decreasing on $[0, \infty)$. -/
  mono_shift : ∀ d : ℕ, MonotoneOn (fun s ↦ F s d) (Set.Ici 0)
  /-- Axiom 4 (rank): $F(s, d_1 + d_2) = F(s, d_1) + F(s, d_2)$ for $s \ge 0$. -/
  add_rank : ∀ s : ℝ, 0 ≤ s → ∀ d₁ d₂ : ℕ, F s (d₁ + d₂) = F s d₁ + F s d₂
  /-- Axiom 4 (shift): $F(s_1 + s_2, d) = F(s_1, d) + F(s_2, d)$ for $s_1, s_2 \ge 0$. -/
  add_shift : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → ∀ d : ℕ, F (s₁ + s₂) d = F s₁ d + F s₂ d
  /-- Axiom 6: $F(\cdot, d)$ is continuous on $[0, \infty)$. -/
  continuous_shift : ∀ d : ℕ, ContinuousOn (fun s ↦ F s d) (Set.Ici 0)

/-- Any bilinear product $F(s, d) = c \cdot s \cdot d$ with $c \ge 0$ satisfies
`IsSILFrameMeasure`. -/
theorem isSILFrameMeasure_of_scale (c : ℝ) (hc : 0 ≤ c) :
    IsSILFrameMeasure (fun s d ↦ c * s * (d : ℝ)) where
  mono_shift d _ _ _ _ hs :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc) (Nat.cast_nonneg d)
  add_rank _ _ _ _ := by push_cast; ring
  add_shift _ _ _ _ _ := by ring
  continuous_shift _ := ((continuous_const.mul continuous_id).mul continuous_const).continuousOn

/-- **Appendix A, Steps 4–6 (Reduced $(S, D)$ Characterization)**. -/
theorem sil_frame_uniqueness (F : ℝ → ℕ → ℝ) :
    (IsSILFrameMeasure F ↔ ∃ c ≥ 0, ∀ s ≥ 0, ∀ d : ℕ, F s d = c * s * (d : ℝ)) := by
  constructor
  · intro hF
    have h0 : F 0 1 = 0 := by
      have h := hF.add_shift 0 0 le_rfl le_rfl 1; simp only [add_zero] at h; linarith
    refine ⟨F 1 1, ?_, fun s hs d ↦ ?_⟩
    · linarith [hF.mono_shift 1 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
        (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) zero_le_one]
    · rw [sil_step4_nat_cauchy_add (fun r ↦ F s r) (hF.add_rank s hs) d,
        sil_step5_nonneg_cauchy_continuous (fun x ↦ F x 1)
          (fun s₁ s₂ hs₁ hs₂ ↦ hF.add_shift s₁ s₂ hs₁ hs₂ 1) (hF.continuous_shift 1) hs]
  · rintro ⟨c, hc, hEq⟩; have hm := isSILFrameMeasure_of_scale c hc
    exact ⟨fun d s₁ hs₁ s₂ hs₂ hs ↦ by
        dsimp only; rw [hEq s₁ hs₁ d, hEq s₂ hs₂ d]; exact hm.mono_shift d hs₁ hs₂ hs,
      fun s hs d₁ d₂ ↦ by rw [hEq s hs (d₁ + d₂), hEq s hs d₁, hEq s hs d₂]; push_cast; ring,
      fun s₁ s₂ hs₁ hs₂ d ↦ by
        rw [hEq (s₁ + s₂) (add_nonneg hs₁ hs₂) d, hEq s₁ hs₁ d, hEq s₂ hs₂ d]; ring,
      fun d ↦ (hm.continuous_shift d).congr fun s hs ↦ hEq s hs d⟩

/-- **Reduced $(S, D)$ Characterization with Strict Positivity**. -/
theorem sil_frame_uniqueness_pos (F : ℝ → ℕ → ℝ) :
    (IsSILFrameMeasure F ∧ 0 < F 1 1) ↔
      ∃! c : ℝ, 0 < c ∧ ∀ s ≥ 0, ∀ d : ℕ, F s d = c * s * (d : ℝ) := by
  constructor
  · rintro ⟨hF, hpos⟩; obtain ⟨c, _, hEq⟩ := (sil_frame_uniqueness F).mp hF
    have hc11 : F 1 1 = c := by have h := hEq 1 zero_le_one 1; norm_num at h; linarith
    refine ⟨F 1 1, ⟨hpos, fun s hs d ↦ by rw [hEq s hs d, hc11]⟩, fun c' ⟨_, hEq'⟩ ↦ ?_⟩
    have h := hEq' 1 zero_le_one 1; norm_num at h; linarith
  · rintro ⟨c, ⟨hc_pos, hEq⟩, _⟩
    refine ⟨(sil_frame_uniqueness F).mpr ⟨c, hc_pos.le, hEq⟩, ?_⟩
    have h := hEq 1 zero_le_one 1; norm_num at h; linarith

/-! ### Concrete Non-Degenerate Benchmark & Raw-Cloud Discrepancy Counterexamples -/

/-- Concrete 3-segment cloud in $\mathbb{R}^2$ with $\mu_T = (3, 4)$ and
$C_T = \begin{pmatrix} 6 & -3 \\ -3 & 6 \end{pmatrix}$. -/
def silBenchmarkCloud : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![6, 4], WithLp.toLp 2 ![0, 7], WithLp.toLp 2 ![3, 1]]

/-- Definitional expansion of `silBenchmarkCloud`. -/
theorem silBenchmarkCloud_def :
    silBenchmarkCloud =
      ![WithLp.toLp 2 ![6, 4], WithLp.toLp 2 ![0, 7], WithLp.toLp 2 ![3, 1]] := by rfl

/-- Explicit empirical mean $\mu_T = (3, 4)$ of `silBenchmarkCloud`. -/
theorem embeddingMean_silBenchmarkCloud :
    embeddingMean silBenchmarkCloud = WithLp.toLp 2 ![3, 4] := by
  ext a; fin_cases a <;>
    simp [embeddingMean_apply, silBenchmarkCloud, Fin.sum_univ_three] <;> norm_num

/-- The mean displacement norm $\|\mu_T - 0\|$ of `silBenchmarkCloud` equals $5$. -/
theorem norm_embeddingMean_silBenchmarkCloud : ‖embeddingMean silBenchmarkCloud - 0‖ = 5 := by
  rw [sub_zero, embeddingMean_silBenchmarkCloud, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [show ‖(WithLp.toLp 2 ![(3 : ℝ), 4]) 0‖ ^ 2 + ‖(WithLp.toLp 2 ![(3 : ℝ), 4]) 1‖ ^ 2 =
      (5 : ℝ) ^ 2 by change ‖(3 : ℝ)‖ ^ 2 + ‖(4 : ℝ)‖ ^ 2 = (5 : ℝ) ^ 2; norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Explicit empirical covariance $C_T = \begin{pmatrix} 6 & -3 \\ -3 & 6 \end{pmatrix}$. -/
theorem embeddingCov_silBenchmarkCloud : embeddingCov silBenchmarkCloud = !![6, -3; -3, 6] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [embeddingCov_apply, silBenchmarkCloud, Fin.sum_univ_three] <;> norm_num

/-- The determinant of `embeddingCov silBenchmarkCloud` is $27 > 0$. -/
theorem det_embeddingCov_silBenchmarkCloud : (embeddingCov silBenchmarkCloud).det = 27 := by
  rw [embeddingCov_silBenchmarkCloud, Matrix.det_fin_two_of]; norm_num

/-- The covariance matrix of `silBenchmarkCloud` has full rank $2$. -/
theorem rank_embeddingCov_silBenchmarkCloud : (embeddingCov silBenchmarkCloud).rank = 2 := by
  have htop : LinearMap.range (embeddingCov silBenchmarkCloud).mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro y _
    refine LinearMap.mem_range.mpr ⟨![(2 * y 0 + y 1) / 9, (y 0 + 2 * y 1) / 9], ?_⟩
    ext a; fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, embeddingCov_silBenchmarkCloud] <;> ring
  rw [Matrix.rank, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Explicit value $I_E(T) = 5 \cdot 2 = 10$ on `silBenchmarkCloud`. -/
theorem semanticInfoLaw_silBenchmarkCloud : semanticInfoLaw silBenchmarkCloud 0 = 10 := by
  rw [semanticInfoLaw_def, norm_embeddingMean_silBenchmarkCloud,
    rank_embeddingCov_silBenchmarkCloud]; norm_num

/-- Strict positivity of `semanticInfoLaw` on `silBenchmarkCloud`. -/
theorem semanticInfoLaw_silBenchmarkCloud_pos : 0 < semanticInfoLaw silBenchmarkCloud 0 := by
  rw [semanticInfoLaw_silBenchmarkCloud]; norm_num

/-- One-parameter family $X(t) = ((1, 0), (1, t))$ in $\mathbb{R}^2$ exhibiting rank-drop
discontinuity of `semanticInfoLaw` at $t = 0$. -/
def silDiscontinuityCloud (t : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, t]]

/-- Definitional expansion of `silDiscontinuityCloud`. -/
theorem silDiscontinuityCloud_def (t : ℝ) :
    silDiscontinuityCloud t = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, t]] := by rfl

/-- Segment lookup in `silDiscontinuityCloud`. -/
@[simp, grind =]
theorem silDiscontinuityCloud_apply (t : ℝ) (i : Fin 2) :
    silDiscontinuityCloud t i =
      (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, t]] : Fin 2 → _) i := by rfl

/-- **Case-1 Counterexample to Literal Raw-Embedding Continuity (Axiom 6)**:
For $X(t) = ((1, 0), (1, t))$ in $\mathbb{R}^2$, $I_E(X(0), 0) = 0$ while $I_E(X(t), 0) \ge 1$
for all $t \ne 0$, so $t \mapsto I_E(X(t), 0)$ is not continuous at $0$. -/
theorem not_continuous_semanticInfoLaw :
    semanticInfoLaw (silDiscontinuityCloud 0) 0 = 0 ∧
      (∀ t : ℝ, t ≠ 0 → 1 ≤ semanticInfoLaw (silDiscontinuityCloud t) 0) ∧
      ¬ ContinuousAt (fun t : ℝ ↦ semanticInfoLaw (silDiscontinuityCloud t) 0) 0 := by
  have hzero : semanticInfoLaw (silDiscontinuityCloud 0) 0 = 0 := by
    have hc : silDiscontinuityCloud 0 = fun _ : Fin 2 ↦ WithLp.toLp 2 ![1, 0] := by
      ext i a; fin_cases i <;> fin_cases a <;> simp [silDiscontinuityCloud]
    rw [hc, semanticInfoLaw_const]
  have hge : ∀ t : ℝ, t ≠ 0 → 1 ≤ semanticInfoLaw (silDiscontinuityCloud t) 0 := fun t ht ↦ by
    have hm : embeddingMean (silDiscontinuityCloud t) = WithLp.toLp 2 ![1, t / 2] := by
      ext a; fin_cases a <;>
        simp [embeddingMean_apply, silDiscontinuityCloud, Fin.sum_univ_two] <;> ring
    have hc : embeddingCov (silDiscontinuityCloud t) = Matrix.diagonal ![0, t ^ 2 / 4] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [embeddingCov_apply, silDiscontinuityCloud, Fin.sum_univ_two] <;> ring
    have hr : (embeddingCov (silDiscontinuityCloud t)).rank = 1 := by
      rw [hc, Matrix.rank_diagonal, Fintype.card_subtype,
        show Finset.univ.filter (fun i : Fin 2 ↦ (![0, t ^ 2 / 4] : Fin 2 → ℝ) i ≠ 0) = {1} by
          ext i; fin_cases i <;> simp [div_ne_zero (pow_ne_zero 2 ht) (by norm_num : (4 : ℝ) ≠ 0)],
        Finset.card_singleton]
    rw [semanticInfoLaw_def, hr, Nat.cast_one, mul_one, sub_zero, hm, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by
      change (1 : ℝ) ≤ ‖(1 : ℝ)‖ ^ 2 + ‖t / 2‖ ^ 2
      rw [norm_one, one_pow]; linarith [sq_nonneg ‖t / 2‖]))
  refine ⟨hzero, hge, fun hcont ↦ ?_⟩
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont 1 one_pos
  have ht_pos : 0 < δ / 2 := half_pos hδ_pos
  have hlt := hδ (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
  rw [hzero, Real.dist_eq, sub_zero,
    abs_of_nonneg (le_trans zero_le_one (hge (δ / 2) ht_pos.ne'))] at hlt
  linarith [hge (δ / 2) ht_pos.ne']

/-- **Case-1 Counterexample to Single-Segment Replication Non-Increase (Axiom 2)**:
In $\mathbb{R}^1$ with $\mu_0 = 0$, $X = (0, 2)$ has $I_E(X, 0) = 1$, whereas single-segment
replication $X' = (0, 2, 2)$ has $I_E(X', 0) = 4 / 3 > 1$. -/
theorem semanticInfoLaw_single_replicate_increases :
    semanticInfoLaw (![WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![2]]) 0 = 1 ∧
      semanticInfoLaw
        (![WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![2], WithLp.toLp 2 ![2]]) 0 = 4 / 3 ∧
      semanticInfoLaw (![WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![2]]) 0 <
        semanticInfoLaw
          (![WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![2], WithLp.toLp 2 ![2]]) 0 := by
  let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
  let X' : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2], WithLp.toLp 2 ![2]]
  have hrank1 : ∀ {a : ℝ}, a ≠ 0 → (Matrix.diagonal ![a]).rank = 1 := fun {a} ha ↦ by
    rw [Matrix.rank_diagonal, Fintype.card_subtype,
      show Finset.univ.filter (fun i : Fin 1 ↦ (![a] : Fin 1 → ℝ) i ≠ 0) = {0} by
        ext i; fin_cases i; simp [ha], Finset.card_singleton]
  have hIX : semanticInfoLaw X 0 = 1 := by
    have hm : embeddingMean X = WithLp.toLp 2 ![1] := by
      ext a; fin_cases a; simp [embeddingMean_apply, X, Fin.sum_univ_two]
    have hc : embeddingCov X = Matrix.diagonal ![1] := by
      ext a b; fin_cases a; fin_cases b; simp [embeddingCov_apply, X, Fin.sum_univ_two]; norm_num
    rw [semanticInfoLaw_def, sub_zero, hm, hc, hrank1 one_ne_zero, EuclideanSpace.norm_eq,
      Fin.sum_univ_one]
    change Real.sqrt (‖(1 : ℝ)‖ ^ 2) * (1 : ℕ) = 1; norm_num
  have hIX' : semanticInfoLaw X' 0 = 4 / 3 := by
    have hm : embeddingMean X' = WithLp.toLp 2 ![4 / 3] := by
      ext a; fin_cases a; simp [embeddingMean_apply, X', Fin.sum_univ_three]; norm_num
    have hc : embeddingCov X' = Matrix.diagonal ![8 / 9] := by
      ext a b; fin_cases a; fin_cases b; simp [embeddingCov_apply, X', Fin.sum_univ_three]; norm_num
    rw [semanticInfoLaw_def, sub_zero, hm, hc, hrank1 (by norm_num), EuclideanSpace.norm_eq,
      Fin.sum_univ_one]
    change Real.sqrt (‖(4 / 3 : ℝ)‖ ^ 2) * (1 : ℕ) = 4 / 3
    rw [Real.norm_of_nonneg (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨hIX, hIX', by rw [hIX, hIX']; norm_num⟩

end Papers.arxiv_2606_11222

end
