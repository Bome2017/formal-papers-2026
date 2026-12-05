module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Friedland, Assaf Naor, Pierre Youssef,
   "On the Banach--Mazur radius of $\ell_\infty^n$", arXiv:2608.21112,
   https://arxiv.org/abs/2608.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21112.Compactness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Proof of Lemma 2: Relating $\gamma_{\mathbf{X}}$ and $\kappa_{\mathbf{X}}(t)$

This module formalizes Section 2 of Friedland, Naor, and Youssef, *On the Banach--Mazur radius of
$\ell_\infty^n$* (`arXiv:2608.21112`), establishing Lemma 2:
$$\gamma_{\mathbf{X}} \sqrt{n} = \min\big\{\kappa_{\mathbf{X}}(t) + t \kappa_{\mathbf{X}}(t)^2 :
  t \ge 0\big\}.$$

## Main results

* `Papers.arxiv_2608_21112.ogParam_mul_sqrt_le_of_gl`: equation (9) for invertible matrices
  $T, C \in \mathrm{GL}_n(\mathbb{R})$ with $\tau_{\mathbf{X}}(T) \le 1$ and
  $C \in \mathrm{conv}\,\Sigma_{\mathbf{X}}$.
* `Papers.arxiv_2608_21112.ogParam_mul_sqrt_le_of_mem_feasibleSet`: extension to arbitrary
  positive definite $A \in \Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$ via
  invertible perturbations.
* `Papers.arxiv_2608_21112.ogParam_mul_sqrt_le_kappaParam`: the key inequality
  $\gamma_{\mathbf{X}} \sqrt{n} \le \kappa_{\mathbf{X}}(t) + t \kappa_{\mathbf{X}}(t)^2$ for
  all $t \ge 0$.
* `Papers.arxiv_2608_21112.isLeast_relate_optimizations` and
  `Papers.arxiv_2608_21112.lemma_relate_optimizations`: Lemma 2 of the paper.
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix MatrixOrder
open Set Filter Topology

namespace Papers.arxiv_2608_21112

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section PrivateHelpers

/-- Symmetry of the bilinear form of a symmetric real matrix. -/
private theorem dotProduct_mulVec_comm_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) (x y : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

/-- The squared Euclidean norm of `A *ᵥ x` equals `(A *ᵥ x) ⬝ᵥ (A *ᵥ x)`. -/
private theorem norm_sq_toEuclideanCLM_eq_dotProduct (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 x)‖ ^ 2 = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.toEuclideanCLM_apply_apply]; rfl

/-- Symmetry of the inverse of a symmetric real matrix. -/
private theorem inv_transpose_eq_of_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    (A⁻¹)ᵀ = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hA]

/-- Congruence of a positive semidefinite real matrix is positive semidefinite. -/
private theorem posSemidef_mul_mul_transpose {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (B : Matrix (Fin n) (Fin n) ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · have hAsym : Aᵀ = A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hAsym, Matrix.mul_assoc]
  · simp only [star_trivial]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA).2 (Bᵀ *ᵥ v)

/-- If $Q$ is symmetric positive definite, then $(1 + Q)^{-2} \preceq Q^{-2}$ as quadratic forms. -/
private theorem dotProduct_one_add_inv_sq_le_inv_sq {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (w : Fin n → ℝ) :
    ((1 + Q)⁻¹ *ᵥ w) ⬝ᵥ ((1 + Q)⁻¹ *ᵥ w) ≤ (Q⁻¹ *ᵥ w) ⬝ᵥ (Q⁻¹ *ᵥ w) := by
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.2 hQ.det_pos.ne')
  have h1Q_det : IsUnit (1 + Q).det := isUnit_iff_ne_zero.2 (Matrix.PosDef.one.add hQ).det_pos.ne'
  have h1Q_mul_inv : (1 + Q) * (1 + Q)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + Q) h1Q_det
  have h1Q_inv_mul : (1 + Q)⁻¹ * (1 + Q) = 1 := Matrix.nonsing_inv_mul (1 + Q) h1Q_det
  have hcomm : Q * (1 + Q) = (1 + Q) * Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  have hcomm_inv : Q * (1 + Q)⁻¹ = (1 + Q)⁻¹ * Q := by
    calc Q * (1 + Q)⁻¹ = (1 + Q)⁻¹ * ((1 + Q) * Q) * (1 + Q)⁻¹ := by
          rw [← Matrix.mul_assoc, h1Q_inv_mul, Matrix.one_mul]
      _ = (1 + Q)⁻¹ * Q * ((1 + Q) * (1 + Q)⁻¹) := by rw [← hcomm]; simp [Matrix.mul_assoc]
      _ = (1 + Q)⁻¹ * Q := by rw [h1Q_mul_inv, Matrix.mul_one]
  let v : Fin n → ℝ := (1 + Q)⁻¹ *ᵥ (Q⁻¹ *ᵥ w)
  have hQv : Q *ᵥ v = (1 + Q)⁻¹ *ᵥ w := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, hcomm_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ_mul_inv,
      Matrix.mul_one]
  have h1Qv : v + Q *ᵥ v = Q⁻¹ *ᵥ w := by
    have h1 : (1 + Q) *ᵥ v = Q⁻¹ *ᵥ w := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, h1Q_mul_inv, Matrix.one_mulVec]
    rw [← h1, Matrix.add_mulVec, Matrix.one_mulVec]
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hvQv : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hQ.posSemidef).2 v
  have hexp : (Q⁻¹ *ᵥ w) ⬝ᵥ (Q⁻¹ *ᵥ w) =
      v ⬝ᵥ v + 2 * (v ⬝ᵥ (Q *ᵥ v)) + (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
    rw [← h1Qv, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (Q *ᵥ v) v]; ring
  rw [← hQv, hexp]; linarith

/-- Triangle inequality in `ℓ₂^n` for pointwise-dominated nonnegative vectors. -/
private theorem sqrt_sum_sq_le_sum_of_pointwise {m : ℕ} {a : Fin n → ℝ}
    {b : Fin m → Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j i, 0 ≤ b j i) (hle : ∀ i, a i ≤ ∑ j : Fin m, b j i) :
    Real.sqrt (∑ i : Fin n, a i ^ 2) ≤ ∑ j : Fin m, Real.sqrt (∑ i : Fin n, b j i ^ 2) := by
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (b j)
  have hv_norm : ∀ j : Fin m, ‖v j‖ = Real.sqrt (∑ i : Fin n, b j i ^ 2) := fun j ↦ by
    rw [EuclideanSpace.norm_eq]
    exact congr_arg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [v, Real.norm_eq_abs, sq_abs])
  have hsq : ∑ i : Fin n, a i ^ 2 ≤ ∑ i : Fin n, (∑ j : Fin m, b j i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ sq_le_sq'
      (by linarith [ha i, Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hb j i]) (hle i)
  have hsum_norm : ‖∑ j : Fin m, v j‖ = Real.sqrt (∑ i : Fin n, (∑ j : Fin m, b j i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congr_arg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hcoord : (∑ j : Fin m, v j) i = ∑ j : Fin m, b j i := by simp [v]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  calc Real.sqrt (∑ i : Fin n, a i ^ 2)
      ≤ Real.sqrt (∑ i : Fin n, (∑ j : Fin m, b j i) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖∑ j : Fin m, v j‖ := hsum_norm.symm
    _ ≤ ∑ j : Fin m, ‖v j‖ := norm_sum_le Finset.univ v
    _ = ∑ j : Fin m, Real.sqrt (∑ i : Fin n, b j i ^ 2) := by simp_rw [hv_norm]

/-- Two-term triangle inequality in `ℓ₂^n` for pointwise-dominated nonnegative vectors. -/
private theorem sqrt_sum_sq_le_add_of_pointwise {a b c : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hle : ∀ i, a i ≤ b i + c i) :
    Real.sqrt (∑ i : Fin n, a i ^ 2) ≤
      Real.sqrt (∑ i : Fin n, b i ^ 2) + Real.sqrt (∑ i : Fin n, c i ^ 2) := by
  let f : Fin 2 → Fin n → ℝ := ![b, c]
  have hf : ∀ j i, 0 ≤ f j i := fun j i ↦ by fin_cases j <;> simp [f, hb i, hc i]
  have hle' : ∀ i, a i ≤ ∑ j : Fin 2, f j i := fun i ↦ by simpa [f, Fin.sum_univ_two] using hle i
  simpa [f, Fin.sum_univ_two] using sqrt_sum_sq_le_sum_of_pointwise ha hf hle'

/-- Every matrix $B \in \Lambda_{\mathbf{X}}$ factors as $B = S S^\top$ with
$\sum_{i=1}^n \|S e_i\|_{\mathbf{X}}^2 \le 1$. -/
private theorem exists_factor_of_mem_lambdaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ lambdaSet e) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ,
      S * Sᵀ = B ∧ ∑ i : Fin n, ‖e (WithLp.toLp 2 (S.col i))‖ ^ 2 ≤ 1 := by
  obtain ⟨s, x, hs, hx, hsum_s, hBeq⟩ := (mem_lambdaSet_iff e B).1 hB
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ Real.sqrt (s i) * x i a
  refine ⟨S, ?_, ?_⟩
  · rw [hBeq]; ext a b
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq := Real.mul_self_sqrt (hs i)
    calc Real.sqrt (s i) * x i a * (Real.sqrt (s i) * x i b)
        = (Real.sqrt (s i) * Real.sqrt (s i)) * (x i a * x i b) := by ring
      _ = s i * (x i a * x i b) := by rw [hsq]
  · calc ∑ i : Fin n, ‖e (WithLp.toLp 2 (S.col i))‖ ^ 2
        = ∑ i : Fin n, s i * ‖e (WithLp.toLp 2 (x i))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcol : WithLp.toLp 2 (S.col i) = Real.sqrt (s i) • WithLp.toLp 2 (x i) := by
              ext a; simp [S, Matrix.col_apply]
            rw [hcol, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              mul_pow, Real.sq_sqrt (hs i)]
      _ ≤ ∑ i : Fin n, s i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hxi : ‖e (WithLp.toLp 2 (x i))‖ ≤ 1 := (mem_coordUnitBall_iff e (x i)).1 (hx i)
            have hxi2 : ‖e (WithLp.toLp 2 (x i))‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg (e (WithLp.toLp 2 (x i)))]
            nlinarith [hs i]
      _ ≤ 1 := hsum_s

/-- Upper bound on `tauParam e M` by the `ℓ₂`-sum of the `X`-norms of the columns of `M`. -/
private theorem tauParam_le_sqrt_sum_col_sq (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    tauParam e M ≤ Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 (M.col i))‖ ^ 2) := by
  let s : Fin n → ℝ := fun i ↦ ‖e (WithLp.toLp 2 (M.col i))‖ ^ 2
  let x : Fin n → Fin n → ℝ := fun i ↦
    if M.col i = 0 then 0 else ‖e (WithLp.toLp 2 (M.col i))‖⁻¹ • M.col i
  have hpos_of : ∀ i, M.col i ≠ 0 → 0 < ‖e (WithLp.toLp 2 (M.col i))‖ := fun i h0 ↦
    norm_pos_iff.2 fun he0 ↦ h0 (congr_arg WithLp.ofLp (e.injective (he0.trans (map_zero e).symm)))
  refine tauParam_le_of_rep e M (s := s) (x := x) (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) ?_
  · dsimp [x]
    split_ifs with h0
    · exact zero_mem_coordUnitBall e
    · have hpos := hpos_of i h0
      rw [mem_coordUnitBall_iff]
      change ‖e (‖e (WithLp.toLp 2 (M.col i))‖⁻¹ • WithLp.toLp 2 (M.col i))‖ ≤ 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
        inv_mul_cancel₀ hpos.ne']
  · rw [mul_transpose_eq_sum_vecMulVec_col]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext a b
    dsimp [s, x]
    split_ifs with h0
    · simp [h0, Matrix.vecMulVec_apply]
    · simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [(hpos_of i h0).ne']

/-- Every real square matrix `T₀` admits `δ₀ > 0` such that `T₀ + δ • 1` is invertible for all
`δ ∈ (0, δ₀)`. -/
private theorem exists_pos_forall_det_add_smul_one_ne_zero (T₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, (T₀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
  classical
  let p : Polynomial ℝ := (-T₀).charpoly
  have hp_ne : p ≠ 0 := (-T₀).charpoly_monic.ne_zero
  have heval : ∀ δ : ℝ, p.eval δ = (T₀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
    intro δ
    dsimp [p, Matrix.charpoly, Matrix.charmatrix]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp [add_comm]
    · simp [hij]
  let Spos : Finset ℝ := p.roots.toFinset.filter fun r ↦ 0 < r
  have hmem_Spos : ∀ {δ : ℝ}, 0 < δ → (T₀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 →
      δ ∈ Spos := fun {δ} hδpos hdet ↦ by
    have hroot : δ ∈ p.roots :=
      (Polynomial.mem_roots hp_ne).2 (by rw [Polynomial.IsRoot, heval, hdet])
    exact Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hroot, hδpos⟩
  by_cases hne : Spos.Nonempty
  · exact ⟨Spos.min' hne, (Finset.mem_filter.1 (Spos.min'_mem hne)).2,
      fun δ hδ hdet ↦ not_lt_of_ge (Spos.min'_le δ (hmem_Spos hδ.1 hdet)) hδ.2⟩
  · exact ⟨1, zero_lt_one, fun δ hδ hdet ↦ hne ⟨δ, hmem_Spos hδ.1 hdet⟩⟩

end PrivateHelpers

section RelateOptimizations

/-- For $t \ge 0$ and invertible matrices $T, C \in \mathrm{GL}_n(\mathbb{R})$ with
$\tau_{\mathbf{X}}(T) \le 1$ and $C \in \mathrm{conv}\,\Sigma_{\mathbf{X}}$,
$$\gamma_{\mathbf{X}} \sqrt{n} \le \|(T T^\top + t C)^{-1/2}\|_{\mathbf{X} \to \ell_2^n}
  + t \|(T T^\top + t C)^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2.$$ -/
theorem ogParam_mul_sqrt_le_of_gl (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 ≤ t) (T C : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hT : tauParam e (T : Matrix (Fin n) (Fin n) ℝ) ≤ 1)
    (hC : (C : Matrix (Fin n) (Fin n) ℝ) ∈ convexHull ℝ (sigmaSet e))
    (hA : ((T : Matrix (Fin n) (Fin n) ℝ) * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ +
      t • (C : Matrix (Fin n) (Fin n) ℝ)).PosDef) :
    ogParam e * Real.sqrt (n : ℝ) ≤ invSqrtOpNorm e hA + t * invSqrtOpNorm e hA ^ 2 := by
  let Tmat : Matrix (Fin n) (Fin n) ℝ := (T : Matrix (Fin n) (Fin n) ℝ)
  let Cmat : Matrix (Fin n) (Fin n) ℝ := (C : Matrix (Fin n) (Fin n) ℝ)
  let A : Matrix (Fin n) (Fin n) ℝ := Tmat * Tmatᵀ + t • Cmat
  -- Step 1: Extract `S` with `S * Sᵀ = T * Tᵀ` and `∑ ‖S e_i‖_X^2 ≤ 1` (Eq. (11)).
  obtain ⟨S, hSS, hS_col_sum⟩ :=
    exists_factor_of_mem_lambdaSet e ((mem_lambdaSet_iff_exists_mat e _).2 ⟨Tmat, hT, rfl⟩)
  have hS_det : S.det ≠ 0 := by
    intro h0
    have h1 : (Tmat * Tmatᵀ).det = 0 := by
      rw [← hSS, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    exact mul_ne_zero T.det_ne_zero T.det_ne_zero h1
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.2 hS_det
  have hST_unit : IsUnit Sᵀ.det := by simpa [Matrix.det_transpose] using hS_unit
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hST_mul_inv : Sᵀ * (Sᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Sᵀ hST_unit
  have hST_inv_mul : (Sᵀ)⁻¹ * Sᵀ = 1 := Matrix.nonsing_inv_mul Sᵀ hST_unit
  -- Step 2: Rank-one decomposition of `C` and Eq. (12).
  obtain ⟨m, lam, y, hlam, hlam_sum, hy, hC_eq⟩ := (mem_convexHull_sigmaSet_iff e Cmat).1 hC
  have hC_psd : Cmat.PosSemidef := posSemidef_of_mem_convexHull_sigmaSet e hC
  have hC_symm : Cmatᵀ = Cmat := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC_psd.isHermitian.eq
  have hC_unit : IsUnit Cmat.det := isUnit_iff_ne_zero.2 C.det_ne_zero
  have hC_mul_inv : Cmat * Cmat⁻¹ = 1 := Matrix.mul_nonsing_inv Cmat hC_unit
  have hC_inv_mul : Cmat⁻¹ * Cmat = 1 := Matrix.nonsing_inv_mul Cmat hC_unit
  have hC_inv_symm : (Cmat⁻¹)ᵀ = Cmat⁻¹ := inv_transpose_eq_of_symm hC_symm
  have hC_id : ∀ z : Fin n → ℝ,
      z = ∑ j : Fin m, lam j • ((y j ⬝ᵥ (Cmat⁻¹ *ᵥ z)) • y j) := by
    intro z
    calc z = Cmat *ᵥ (Cmat⁻¹ *ᵥ z) := by
          rw [Matrix.mulVec_mulVec, hC_mul_inv, Matrix.one_mulVec]
      _ = (∑ j : Fin m, lam j • Matrix.vecMulVec (y j) (y j)) *ᵥ (Cmat⁻¹ *ᵥ z) := by rw [hC_eq]
      _ = ∑ j : Fin m, lam j • ((y j ⬝ᵥ (Cmat⁻¹ *ᵥ z)) • y j) := by
          rw [Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.smul_mulVec, vecMulVec_mulVec]
  -- Step 3: Define `P`, `Q = √P`, and `M = S * Q` (Eq. (13)), and verify `M * Mᵀ = A`.
  let P : Matrix (Fin n) (Fin n) ℝ := 1 + t • (S⁻¹ * Cmat * (Sᵀ)⁻¹)
  have hSCS_psd : (S⁻¹ * Cmat * (Sᵀ)⁻¹).PosSemidef := by
    rw [(Matrix.transpose_nonsing_inv S).symm]
    exact posSemidef_mul_mul_transpose hC_psd S⁻¹
  have hP_pd : P.PosDef := Matrix.PosDef.one.add_posSemidef (hSCS_psd.smul ht)
  let Q : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P
  have hQ_eq_inv : Q = (hP_pd.invSqrt)⁻¹ :=
    (Matrix.inv_eq_right_inv hP_pd.invSqrt_mul_sqrt).symm
  have hQ_pd : Q.PosDef := by
    rw [hQ_eq_inv]
    exact hP_pd.posDef_invSqrt.inv
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ_pd.isHermitian.eq
  have hQ_sq : Q * Q = P := by
    have h := hP_pd.posSemidef.sqrt_mul_transpose_sqrt
    simpa [Q, hQ_symm] using h
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ_pd.det_pos.ne'
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  let M : Matrix (Fin n) (Fin n) ℝ := S * Q
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hS_det hQ_pd.det_pos.ne'
  let Mgl : Matrix.GeneralLinearGroup (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM_det
  have hMM : M * Mᵀ = A := by
    calc M * Mᵀ = S * Q * (Qᵀ * Sᵀ) := by rw [Matrix.transpose_mul]
      _ = S * (Q * Q) * Sᵀ := by rw [hQ_symm]; simp [Matrix.mul_assoc]
      _ = S * (1 + t • (S⁻¹ * Cmat * (Sᵀ)⁻¹)) * Sᵀ := by rw [hQ_sq]
      _ = S * Sᵀ + t • ((S * S⁻¹) * Cmat * ((Sᵀ)⁻¹ * Sᵀ)) := by
            simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = S * Sᵀ + t • Cmat := by rw [hS_mul_inv, hST_inv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = A := by rw [hSS]
  have hM_op : opNormToL2 e ((Mgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = invSqrtOpNorm e hA := by
    rw [opNormToL2_inv_eq_invSqrtOpNorm e Mgl (posDef_mul_transpose_of_gl Mgl)]
    congr 1
  -- Step 4: Algebraic identity for `C⁻¹ * (M - S)` and Eq. (15).
  have h1Q_unit : IsUnit (1 + Q).det :=
    isUnit_iff_ne_zero.2 (Matrix.PosDef.one.add hQ_pd).det_pos.ne'
  have h1Q_mul_inv : (1 + Q) * (1 + Q)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + Q) h1Q_unit
  have h1Q_inv_symm : ((1 + Q)⁻¹)ᵀ = (1 + Q)⁻¹ :=
    inv_transpose_eq_of_symm (by rw [Matrix.transpose_add, Matrix.transpose_one, hQ_symm])
  have hrel : S⁻¹ * (M - S) * (1 + Q) = t • (S⁻¹ * Cmat * (Sᵀ)⁻¹) := by
    have h1 : S⁻¹ * (M - S) = Q - 1 := by
      dsimp [M]; rw [Matrix.mul_sub, ← Matrix.mul_assoc, hS_inv_mul, Matrix.one_mul]
    rw [h1, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, hQ_sq]
    dsimp [P]; abel
  have hCinv_MS : Cmat⁻¹ * (M - S) = t • ((Sᵀ)⁻¹ * (1 + Q)⁻¹) := by
    calc Cmat⁻¹ * (M - S)
        = Cmat⁻¹ * ((S * S⁻¹) * (M - S) * ((1 + Q) * (1 + Q)⁻¹)) := by
            rw [hS_mul_inv, h1Q_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = Cmat⁻¹ * S * (S⁻¹ * (M - S) * (1 + Q)) * (1 + Q)⁻¹ := by simp [Matrix.mul_assoc]
      _ = Cmat⁻¹ * S * (t • (S⁻¹ * Cmat * (Sᵀ)⁻¹)) * (1 + Q)⁻¹ := by rw [hrel]
      _ = t • ((Cmat⁻¹ * ((S * S⁻¹) * Cmat)) * (Sᵀ)⁻¹ * (1 + Q)⁻¹) := by
            simp [Matrix.mul_assoc]
      _ = t • ((Sᵀ)⁻¹ * (1 + Q)⁻¹) := by
            rw [hS_mul_inv, Matrix.one_mul, hC_inv_mul, Matrix.one_mul]
  have hMS_T_Cinv : (M - S)ᵀ * Cmat⁻¹ = t • ((1 + Q)⁻¹ * S⁻¹) := by
    have htr := congr_arg Matrix.transpose hCinv_MS
    rw [Matrix.transpose_mul, hC_inv_symm, Matrix.transpose_smul, Matrix.transpose_mul,
      h1Q_inv_symm, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose] at htr
    exact htr
  have hAinv_eq : A⁻¹ = (Sᵀ)⁻¹ * (Q⁻¹ * Q⁻¹) * S⁻¹ := by
    have hmul : A * ((Sᵀ)⁻¹ * (Q⁻¹ * Q⁻¹) * S⁻¹) = 1 := by
      rw [← hMM]
      calc (M * Mᵀ) * ((Sᵀ)⁻¹ * (Q⁻¹ * Q⁻¹) * S⁻¹)
          = S * Q * Q * ((Sᵀ * (Sᵀ)⁻¹) * (Q⁻¹ * Q⁻¹) * S⁻¹) := by
              dsimp [M]; rw [Matrix.transpose_mul, hQ_symm]; simp [Matrix.mul_assoc]
        _ = S * Q * ((Q * Q⁻¹) * Q⁻¹ * S⁻¹) := by
              rw [hST_mul_inv, Matrix.one_mul]; simp [Matrix.mul_assoc]
        _ = S * Q * (Q⁻¹ * S⁻¹) := by rw [hQ_mul_inv, Matrix.one_mul]
        _ = S * (Q * Q⁻¹) * S⁻¹ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hQ_mul_inv, Matrix.mul_one, hS_mul_inv]
    exact Matrix.inv_eq_right_inv hmul
  have hQ_inv_symm : (Q⁻¹)ᵀ = Q⁻¹ := inv_transpose_eq_of_symm hQ_symm
  have hPSD_bound : ∀ z : Fin n → ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M - S)ᵀ * Cmat⁻¹) (WithLp.toLp 2 z)‖ ≤
        t * invSqrtOpNorm e hA * ‖e (WithLp.toLp 2 z)‖ := by
    intro z
    let w : Fin n → ℝ := S⁻¹ *ᵥ z
    have hLHS : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M - S)ᵀ * Cmat⁻¹) (WithLp.toLp 2 z)‖ ^ 2 =
        t ^ 2 * (((1 + Q)⁻¹ *ᵥ w) ⬝ᵥ ((1 + Q)⁻¹ *ᵥ w)) := by
      rw [norm_sq_toEuclideanCLM_eq_dotProduct, hMS_T_Cinv, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, smul_dotProduct, dotProduct_smul]
      dsimp [w]; ring
    have hRHS : z ⬝ᵥ A⁻¹ *ᵥ z = (Q⁻¹ *ᵥ w) ⬝ᵥ (Q⁻¹ *ᵥ w) := by
      rw [hAinv_eq]
      have hST_tr : ((Sᵀ)⁻¹)ᵀ = S⁻¹ := by
        rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
      have h1 : z ⬝ᵥ ((Sᵀ)⁻¹ * (Q⁻¹ * Q⁻¹) * S⁻¹) *ᵥ z = w ⬝ᵥ (Q⁻¹ * Q⁻¹) *ᵥ w := by
        dsimp [w]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hST_tr, Matrix.mulVec_mulVec]
      rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hQ_inv_symm]
    have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M - S)ᵀ * Cmat⁻¹) (WithLp.toLp 2 z)‖ ^ 2 ≤
        (t * invSqrtOpNorm e hA * ‖e (WithLp.toLp 2 z)‖) ^ 2 := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M - S)ᵀ * Cmat⁻¹) (WithLp.toLp 2 z)‖ ^ 2
          = t ^ 2 * (((1 + Q)⁻¹ *ᵥ w) ⬝ᵥ ((1 + Q)⁻¹ *ᵥ w)) := hLHS
        _ ≤ t ^ 2 * ((Q⁻¹ *ᵥ w) ⬝ᵥ (Q⁻¹ *ᵥ w)) :=
            mul_le_mul_of_nonneg_left (dotProduct_one_add_inv_sq_le_inv_sq hQ_pd w) (sq_nonneg t)
        _ = t ^ 2 * (z ⬝ᵥ A⁻¹ *ᵥ z) := by rw [hRHS]
        _ ≤ t ^ 2 * (invSqrtOpNorm e hA ^ 2 * ‖e (WithLp.toLp 2 z)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (dotProduct_inv_le_invSqrtOpNorm_sq_mul e hA z) (sq_nonneg t)
        _ = (t * invSqrtOpNorm e hA * ‖e (WithLp.toLp 2 z)‖) ^ 2 := by ring
    have hrhs_nn : 0 ≤ t * invSqrtOpNorm e hA * ‖e (WithLp.toLp 2 z)‖ :=
      mul_nonneg (mul_nonneg ht (invSqrtOpNorm_nonneg e hA)) (norm_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  -- Step 5: Deduce Eq. (14) from Eq. (12) and Eq. (15).
  have hMS_col_bound :
      Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 ((M - S).col i))‖ ^ 2) ≤
        t * invSqrtOpNorm e hA := by
    let D : Matrix (Fin n) (Fin n) ℝ := M - S
    let coeff : Fin m → Fin n → ℝ := fun j i ↦ ((Dᵀ * Cmat⁻¹) *ᵥ y j) i
    have hcoeff_eq : ∀ (j : Fin m) (i : Fin n), y j ⬝ᵥ (Cmat⁻¹ *ᵥ D.col i) = coeff j i := by
      intro j i
      rw [dotProduct_mulVec_comm_of_isSymm hC_inv_symm]
      dsimp [coeff]
      rw [← Matrix.mulVec_mulVec]
      rfl
    have hcol_pt : ∀ i : Fin n,
        ‖e (WithLp.toLp 2 (D.col i))‖ ≤
          ∑ j : Fin m, lam j * ‖e (WithLp.toLp 2 (y j))‖ * |coeff j i| := by
      intro i
      have hvec : WithLp.toLp 2 (D.col i) =
          ∑ j : Fin m, (lam j * coeff j i) • WithLp.toLp 2 (y j) := by
        ext a
        have h1 := congr_fun (hC_id (D.col i)) a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff_eq] at h1
        simpa [PiLp.toLp_apply, Finset.sum_apply, mul_assoc] using h1
      rw [hvec, map_sum]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hlam j)]; ring
    have htri := sqrt_sum_sq_le_sum_of_pointwise
      (a := fun i ↦ ‖e (WithLp.toLp 2 (D.col i))‖)
      (b := fun j i ↦ lam j * ‖e (WithLp.toLp 2 (y j))‖ * |coeff j i|)
      (fun _ ↦ norm_nonneg _)
      (fun j _ ↦ mul_nonneg (mul_nonneg (hlam j).le (norm_nonneg _)) (abs_nonneg _))
      hcol_pt
    have hterm : ∀ j : Fin m,
        Real.sqrt (∑ i : Fin n, (lam j * ‖e (WithLp.toLp 2 (y j))‖ * |coeff j i|) ^ 2) =
          lam j * ‖e (WithLp.toLp 2 (y j))‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Dᵀ * Cmat⁻¹) (WithLp.toLp 2 (y j))‖ := by
      intro j
      have hfactor : ∑ i : Fin n, (lam j * ‖e (WithLp.toLp 2 (y j))‖ * |coeff j i|) ^ 2 =
          (lam j * ‖e (WithLp.toLp 2 (y j))‖) ^ 2 * ∑ i : Fin n, coeff j i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sq_abs]
      rw [hfactor, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (hlam j).le (norm_nonneg _)), EuclideanSpace.norm_eq]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs]; rfl
    calc Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 (D.col i))‖ ^ 2)
        ≤ ∑ j : Fin m, lam j * ‖e (WithLp.toLp 2 (y j))‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Dᵀ * Cmat⁻¹) (WithLp.toLp 2 (y j))‖ := by
            simpa only [hterm] using htri
      _ ≤ ∑ j : Fin m, lam j * ‖e (WithLp.toLp 2 (y j))‖ *
            (t * invSqrtOpNorm e hA * ‖e (WithLp.toLp 2 (y j))‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hPSD_bound (y j))
              (mul_nonneg (hlam j).le (norm_nonneg _))
      _ ≤ ∑ j : Fin m, t * invSqrtOpNorm e hA * lam j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hyj : ‖e (WithLp.toLp 2 (y j))‖ ≤ 1 := (mem_coordUnitBall_iff e (y j)).1 (hy j)
            have hyj2 : ‖e (WithLp.toLp 2 (y j))‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg (e (WithLp.toLp 2 (y j)))]
            have hc_nn : 0 ≤ t * invSqrtOpNorm e hA * lam j :=
              mul_nonneg (mul_nonneg ht (invSqrtOpNorm_nonneg e hA)) (hlam j).le
            nlinarith [sq (‖e (WithLp.toLp 2 (y j))‖)]
      _ = t * invSqrtOpNorm e hA := by rw [← Finset.mul_sum, hlam_sum, mul_one]
  -- Step 6: Combine with `∑ ‖S e_i‖_X^2 ≤ 1` to obtain Eq. (10) and Eq. (9).
  have hM_col_bound :
      Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 ((Mgl : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) ≤
        1 + t * invSqrtOpNorm e hA := by
    have hpt : ∀ i : Fin n,
        ‖e (WithLp.toLp 2 (M.col i))‖ ≤
          ‖e (WithLp.toLp 2 (S.col i))‖ + ‖e (WithLp.toLp 2 ((M - S).col i))‖ := fun i ↦ by
      have hcol : WithLp.toLp 2 (M.col i) =
          WithLp.toLp 2 (S.col i) + WithLp.toLp 2 ((M - S).col i) := by
        ext a; simp [Matrix.col_apply]
      rw [hcol, map_add]; exact norm_add_le _ _
    have htri := sqrt_sum_sq_le_add_of_pointwise
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hpt
    have hS_sqrt : Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 (S.col i))‖ ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt hS_col_sum).trans_eq Real.sqrt_one
    exact htri.trans (add_le_add hS_sqrt hMS_col_bound)
  calc ogParam e * Real.sqrt (n : ℝ)
      ≤ Real.sqrt (∑ i : Fin n,
            ‖e (WithLp.toLp 2 ((Mgl : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
          opNormToL2 e ((Mgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) := ogParam_mul_sqrt_le hn e Mgl
    _ ≤ (1 + t * invSqrtOpNorm e hA) * invSqrtOpNorm e hA := by
          rw [hM_op]
          exact mul_le_mul_of_nonneg_right hM_col_bound (invSqrtOpNorm_nonneg e hA)
    _ = invSqrtOpNorm e hA + t * invSqrtOpNorm e hA ^ 2 := by ring

/-- Perturbation extension to any positive definite matrix
$A \in \Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$ (without assuming the
summands $B \in \Lambda_{\mathbf{X}}$ and $C \in \mathrm{conv}\,\Sigma_{\mathbf{X}}$ are
individually invertible). -/
theorem ogParam_mul_sqrt_le_of_mem_feasibleSet (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 ≤ t) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hmem : A ∈ feasibleSet e t) :
    ogParam e * Real.sqrt (n : ℝ) ≤ invSqrtOpNorm e hA + t * invSqrtOpNorm e hA ^ 2 := by
  obtain ⟨B, hB, C, hC, rfl⟩ := (mem_feasibleSet_iff e t A).1 hmem
  obtain ⟨T₀, hT₀T₀, hT₀_col_sum⟩ := exists_factor_of_mem_lambdaSet e hB
  obtain ⟨δ₀, hδ₀_pos, hδ₀_det⟩ := exists_pos_forall_det_add_smul_one_ne_zero T₀
  obtain ⟨c, hc_pos, _, hc_hull⟩ := exists_pos_smul_one_mem_lambdaSet_and_convexHull hn e
  let δ₁ : ℝ := min δ₀ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos zero_lt_one
  let δ : ℕ → ℝ := fun k ↦ δ₁ / ((k : ℝ) + 2)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ div_pos hδ₁_pos (by positivity)
  have hδ_lt_δ₁ : ∀ k : ℕ, δ k < δ₁ := fun k ↦ by
    dsimp [δ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δ, div_eq_mul_inv] using h1.const_mul δ₁
  let U : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ T₀ + δ k • (1 : Matrix (Fin n) (Fin n) ℝ)
  let α : ℕ → ℝ := fun k ↦ max 1 (Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 ((U k).col i))‖ ^ 2))
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Tseq : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (α k)⁻¹ • U k
  let Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ (1 - δ k) • C + δ k • (c • (1 : Matrix (Fin n) (Fin n) ℝ))
  let Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ Tseq k * (Tseq k)ᵀ + t • Cseq k
  have hTseq_det : ∀ k : ℕ, (Tseq k).det ≠ 0 := fun k ↦ by
    dsimp [Tseq]; rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (inv_ne_zero (hα_pos k).ne'))
      (hδ₀_det (δ k) ⟨hδ_pos k, (hδ_lt_δ₁ k).trans_le (min_le_left _ _)⟩)
  have hTseq_tau : ∀ k : ℕ, tauParam e (Tseq k) ≤ 1 := fun k ↦ by
    let Ssum : ℝ := ∑ i : Fin n, ‖e (WithLp.toLp 2 ((U k).col i))‖ ^ 2
    have hcol : ∀ i : Fin n,
        ‖e (WithLp.toLp 2 ((Tseq k).col i))‖ ^ 2 =
          (α k)⁻¹ ^ 2 * ‖e (WithLp.toLp 2 ((U k).col i))‖ ^ 2 := fun i ↦ by
      have hc : WithLp.toLp 2 ((Tseq k).col i) = (α k)⁻¹ • WithLp.toLp 2 ((U k).col i) := by
        ext a; simp [Tseq, Matrix.col_apply]
      rw [hc, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hα_pos k)), mul_pow]
    have hsq : Ssum ≤ (α k) ^ 2 := by
      have h1 : Real.sqrt Ssum ≤ α k := le_max_right _ _
      have hnn : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc Ssum = (Real.sqrt Ssum) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ (α k) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg Ssum, hα_pos k]) h1
    have hsum_le : ∑ i : Fin n, ‖e (WithLp.toLp 2 ((Tseq k).col i))‖ ^ 2 ≤ 1 := by
      simp_rw [hcol, ← Finset.mul_sum]
      calc (α k)⁻¹ ^ 2 * Ssum ≤ (α k)⁻¹ ^ 2 * (α k) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hα_pos k).ne')]
    exact (tauParam_le_sqrt_sum_col_sq e (Tseq k)).trans
      ((Real.sqrt_le_sqrt hsum_le).trans_eq Real.sqrt_one)
  have hCseq_hull : ∀ k : ℕ, Cseq k ∈ convexHull ℝ (sigmaSet e) := fun k ↦
    convex_convexHull ℝ (sigmaSet e) hC hc_hull
      (sub_nonneg.2 ((hδ_lt_δ₁ k).trans_le (min_le_right _ _)).le) (hδ_pos k).le
      (sub_add_cancel 1 (δ k))
  have hCseq_pd : ∀ k : ℕ, (Cseq k).PosDef := fun k ↦ by
    have h1 : ((1 - δ k) • C).PosSemidef :=
      (posSemidef_of_mem_convexHull_sigmaSet e hC).smul
        (sub_nonneg.2 ((hδ_lt_δ₁ k).trans_le (min_le_right _ _)).le)
    have h2 : (δ k • (c • (1 : Matrix (Fin n) (Fin n) ℝ))).PosDef := by
      rw [smul_smul]; exact Matrix.PosDef.one.smul (mul_pos (hδ_pos k) hc_pos)
    simpa [Cseq, add_comm] using h2.add_posSemidef h1
  have hAseq_pd : ∀ k : ℕ, (Aseq k).PosDef := fun k ↦
    (posDef_mul_transpose_of_gl
      (Matrix.GeneralLinearGroup.mkOfDetNeZero (Tseq k) (hTseq_det k))).add_posSemidef
      ((hCseq_pd k).posSemidef.smul ht)
  have hbound : ∀ k : ℕ,
      ogParam e * Real.sqrt (n : ℝ) ≤
        invSqrtOpNorm e (hAseq_pd k) + t * invSqrtOpNorm e (hAseq_pd k) ^ 2 := fun k ↦
    ogParam_mul_sqrt_le_of_gl hn e ht
      (Matrix.GeneralLinearGroup.mkOfDetNeZero (Tseq k) (hTseq_det k))
      (Matrix.GeneralLinearGroup.mkOfDetNeZero (Cseq k) (hCseq_pd k).det_pos.ne')
      (hTseq_tau k) (hCseq_hull k) (hAseq_pd k)
  -- Pass to the limit as `k → ∞`.
  have hU_lim : Tendsto U atTop (𝓝 T₀) := by
    simpa [U] using (tendsto_const_nhds.add (hδ_lim.smul tendsto_const_nhds) :
      Tendsto (fun k ↦ T₀ + δ k • (1 : Matrix (Fin n) (Fin n) ℝ)) atTop
        (𝓝 (T₀ + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))))
  have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin n, ‖e (WithLp.toLp 2 ((U k).col i))‖ ^ 2) atTop
      (𝓝 (∑ i : Fin n, ‖e (WithLp.toLp 2 (T₀.col i))‖ ^ 2)) := by
    have hfin : ∀ (s : Finset (Fin n)),
        Tendsto (fun k ↦ ∑ i ∈ s, ‖e (WithLp.toLp 2 ((U k).col i))‖ ^ 2) atTop
          (𝓝 (∑ i ∈ s, ‖e (WithLp.toLp 2 (T₀.col i))‖ ^ 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hcol_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ WithLp.toLp 2 (M.col a)) :=
          (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
            (continuous_pi fun j ↦ (continuous_apply a).comp (continuous_apply j))
        exact (((((e.continuous.comp hcol_cont).norm).pow 2).tendsto T₀).comp hU_lim).add ih
    exact hfin Finset.univ
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    have hmax_eq : max 1 (Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 (T₀.col i))‖ ^ 2)) = 1 :=
      max_eq_left ((Real.sqrt_le_sqrt hT₀_col_sum).trans_eq Real.sqrt_one)
    simpa [α, hmax_eq] using
      ((tendsto_const_nhds (x := (1 : ℝ))).max ((Real.continuous_sqrt.tendsto _).comp hsum_lim))
  have hTseq_lim : Tendsto Tseq atTop (𝓝 T₀) := by
    simpa [Tseq] using (hα_lim.inv₀ one_ne_zero).smul hU_lim
  have hTT_lim : Tendsto (fun k ↦ Tseq k * (Tseq k)ᵀ) atTop (𝓝 B) := by
    have htr_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Mᵀ) :=
      continuous_pi fun a ↦ continuous_pi fun b ↦ (continuous_apply a).comp (continuous_apply b)
    simpa [hT₀T₀] using hTseq_lim.mul ((htr_cont.tendsto T₀).comp hTseq_lim)
  have hCseq_lim : Tendsto Cseq atTop (𝓝 C) := by
    simpa [Cseq] using
      (((tendsto_const_nhds.sub hδ_lim).smul tendsto_const_nhds).add
        (hδ_lim.smul tendsto_const_nhds) :
        Tendsto (fun k ↦ (1 - δ k) • C + δ k • (c • (1 : Matrix (Fin n) (Fin n) ℝ))) atTop
          (𝓝 ((1 - (0 : ℝ)) • C + (0 : ℝ) • (c • (1 : Matrix (Fin n) (Fin n) ℝ)))))
  have hop_lim : Tendsto (fun k ↦ invSqrtOpNorm e (hAseq_pd k)) atTop (𝓝 (invSqrtOpNorm e hA)) :=
    tendsto_invSqrtOpNorm_of_tendsto e hAseq_pd hA (hTT_lim.add (tendsto_const_nhds.smul hCseq_lim))
  exact ge_of_tendsto' (hop_lim.add (tendsto_const_nhds.mul (hop_lim.pow 2))) hbound

/-- Key inequality of Lemma 2: for every $t \ge 0$,
$$\gamma_{\mathbf{X}} \sqrt{n} \le \kappa_{\mathbf{X}}(t) + t \kappa_{\mathbf{X}}(t)^2.$$ -/
theorem ogParam_mul_sqrt_le_kappaParam (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 ≤ t) :
    ogParam e * Real.sqrt (n : ℝ) ≤ kappaParam e t + t * kappaParam e t ^ 2 := by
  by_contra hlt
  push Not at hlt
  let f : ℝ → ℝ := fun r ↦ r + t * r ^ 2
  have hf_cont : Continuous f := continuous_id.add (continuous_const.mul (continuous_pow 2))
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.eventually_nhds_iff.1 (hf_cont.continuousAt.eventually (Iio_mem_nhds hlt))
  let S : Set ℝ := {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef),
    A ∈ feasibleSet e t ∧ r = invSqrtOpNorm e hA}
  obtain ⟨A₀, hA₀, hA₀_mem⟩ := exists_posDef_mem_feasibleSet hn e ht
  have hS_ne : S.Nonempty := ⟨_, A₀, hA₀, hA₀_mem, rfl⟩
  have hlt_inf : sInf S < kappaParam e t + ε := by rw [← kappaParam_def]; linarith
  obtain ⟨r, ⟨A, hA, hmem, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_inf
  have hr_ge : kappaParam e t ≤ invSqrtOpNorm e hA := kappaParam_le e hA hmem
  have hdist : dist (invSqrtOpNorm e hA) (kappaParam e t) < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr_ge)]; linarith
  have hsmall := hε hdist
  have hbig := ogParam_mul_sqrt_le_of_mem_feasibleSet hn e ht hA hmem
  linarith

/-- Lemma 2 of the paper (minimum attainment form): $\gamma_{\mathbf{X}} \sqrt{n}$ is the least
element of $\{\kappa_{\mathbf{X}}(t) + t \kappa_{\mathbf{X}}(t)^2 : t \ge 0\}$, attained at
$t = 0$. -/
theorem isLeast_relate_optimizations (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    IsLeast {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = kappaParam e t + t * kappaParam e t ^ 2}
      (ogParam e * Real.sqrt (n : ℝ)) := by
  refine ⟨⟨0, le_rfl, ?_⟩, ?_⟩
  · simp [ogParam_mul_sqrt_eq_kappaParam_zero hn e]
  · rintro r ⟨t, ht, rfl⟩
    exact ogParam_mul_sqrt_le_kappaParam hn e ht

/-- Lemma 2 of the paper:
$$\gamma_{\mathbf{X}} \sqrt{n} = \min\big\{\kappa_{\mathbf{X}}(t) + t \kappa_{\mathbf{X}}(t)^2 :
  t \ge 0\big\}.$$ -/
theorem lemma_relate_optimizations (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    ogParam e * Real.sqrt (n : ℝ) =
      sInf {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = kappaParam e t + t * kappaParam e t ^ 2} :=
  (isLeast_relate_optimizations hn e).csInf_eq.symm

end RelateOptimizations

end Papers.arxiv_2608_21112
