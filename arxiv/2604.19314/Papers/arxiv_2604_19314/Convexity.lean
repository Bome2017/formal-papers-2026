module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Zhang, Reza Parvaz, Rui Yang,
   "Framelet-Based Blind Image Restoration with Minimax Concave Regularization",
   arXiv:2604.19314 (v1), https://arxiv.org/abs/2604.19314. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2604_19314.Basic

/-!
# Convexity and Strong Convexity of the Hybrid MCP-TV Deblurring Objective

This module formalizes Theorem 3.1 (`\label{th1}`, `rezatext.tex:375–435`) of
`arXiv:2604.19314v1`:

- Exact quadratic-plus-saddle decomposition of the latent-image objective $\Phi_\alpha(\mathbf{x})$
  (`hybridDeblurObj_eq_quad_add_saddle_at_prox`, `quad_add_saddle_le_hybridDeblurObj`) via the
  Hessian matrix $H = K^\top K + (\gamma - \tfrac{\lambda\sigma\alpha}{2})I$
  (`deblurHessianMatrix`) and tight-frame norm preservation $W^\top W = I$.
- Spectral lower bound $\lambda_{\min}(K^\top K)\|\mathbf{x}\|_2^2 \le \langle \mathbf{x},
  K^\top K \mathbf{x}\rangle$ (`minEigenvalueTransposeMulSelf_mul_norm_sq_le`) via the
  orthonormal eigenbasis of the real symmetric matrix $K^\top K$.
- Theorem 3.1:
  - Convexity of $\Phi_\alpha$ (`convexOn_hybridDeblurObj`) whenever $\gamma \ge
    \tfrac{\lambda\sigma\alpha}{2} - \lambda_{\min}(K^\top K)$.
  - Strong convexity of $\Phi_\alpha$ (`strongConvexOn_hybridDeblurObj`) with modulus
    $m = 2\big(\gamma + \lambda_{\min}(K^\top K) - \tfrac{\lambda\sigma\alpha}{2}\big) > 0$
    whenever $\gamma > \tfrac{\lambda\sigma\alpha}{2} - \lambda_{\min}(K^\top K)$.
  - Practical parameter selection corollary (`strongConvexOn_hybridDeblurObj_of_alpha_lt`):
    when $\alpha < \tfrac{2\gamma}{\lambda\sigma}$, $\Phi_\alpha$ is strictly strongly convex
    regardless of the conditioning of $K$.

## Main declarations

- `Papers.arxiv_2604_19314.deblurHessianMatrix`
- `Papers.arxiv_2604_19314.saddleAuxTerm`
- `Papers.arxiv_2604_19314.minEigenvalueTransposeMulSelf`
- `Papers.arxiv_2604_19314.minEigenvalueTransposeMulSelf_nonneg`
- `Papers.arxiv_2604_19314.minEigenvalueTransposeMulSelf_mul_norm_sq_le`
- `Papers.arxiv_2604_19314.hybridDeblurObj_eq_quad_add_saddle_at_prox`
- `Papers.arxiv_2604_19314.convexOn_hybridDeblurObj`
- `Papers.arxiv_2604_19314.strongConvexOn_hybridDeblurObj`
- `Papers.arxiv_2604_19314.strongConvexOn_hybridDeblurObj_of_alpha_lt`

## Source correspondence

- Theorem 3.1 and proof (`\label{th1}`, `rezatext.tex:375–419`)
- Practical parameter bound $\alpha \le \frac{2\gamma}{\sigma\lambda}$ (`rezatext.tex:422–435`)

## Formalization Notes

- Theorem 3.1 (`rezatext.tex:375–390`) relies on the standing tight-frame condition $W^\top W = I$
  (`rezatext.tex:220`) and weight nonnegativity $\omega_i \ge 0$ (`rezatext.tex:358`), which are
  stated explicitly as hypotheses `IsTightFrameMatrix W` and `∀ i, 0 ≤ ω i` here.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_19314

section SaddleDecomposition

variable {r m n k : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype k]

/-- The quadratic Hessian matrix
$$H := K^\top K + \left(\gamma - \frac{\lambda \sigma \alpha}{2}\right) I$$
appearing in the saddle-point decomposition of the latent-image objective. -/
@[expose] noncomputable def deblurHessianMatrix [DecidableEq n] (γ lam σ α : ℝ)
    (K : Matrix r n ℝ) : Matrix n n ℝ :=
  Kᵀ * K + (γ - lam * σ * α / 2) • (1 : Matrix n n ℝ)

omit [Fintype n] in
/-- Definitional unfolding lemma for `deblurHessianMatrix`. -/
lemma deblurHessianMatrix_def [DecidableEq n] (γ lam σ α : ℝ) (K : Matrix r n ℝ) :
    deblurHessianMatrix γ lam σ α K =
      Kᵀ * K + (γ - lam * σ * α / 2) • (1 : Matrix n n ℝ) := rfl

/-- The affine-in-$\mathbf{x}$ saddle-point auxiliary functional
$$g(\mathbf{x}, \mathbf{v}) := \big(-2\mathbf{y}^\top K + \lambda\sigma\alpha
\mathbf{v}^\top W\big)\mathbf{x} - \lambda\sigma\left(\|\mathbf{v}\|_1 +
\frac{\alpha}{2}\|\mathbf{v}\|_2^2\right).$$ -/
@[expose] noncomputable def saddleAuxTerm (α lam σ : ℝ)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (W : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) : ℝ :=
  ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ v.ofLp)), x⟫ -
    lam * σ * (l1Norm v + (α / 2) * ‖v‖ ^ 2)

/-- Definitional unfolding lemma for `saddleAuxTerm`. -/
lemma saddleAuxTerm_def (α lam σ : ℝ)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (W : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    saddleAuxTerm α lam σ K y W x v =
      ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ v.ofLp)), x⟫ -
        lam * σ * (l1Norm v + (α / 2) * ‖v‖ ^ 2) := rfl

private lemma inner_toLp_mulVec_self (A : Matrix r n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ =
      ⟪x, WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    dotProduct_comm]

private lemma inner_toLp_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) (u : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ q) :
    ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), u⟫ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp), x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma data_fidelity_expand (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (K *ᵥ x.ofLp) - y‖ ^ 2 =
      ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ +
        ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp)), x⟫ + ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, inner_toLp_mulVec_self,
    inner_toLp_mulVec_left K y x]
  have hsmul :
      ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp)), x⟫ =
        -2 * ⟪WithLp.toLp 2 (Kᵀ *ᵥ y.ofLp), x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Pi.smul_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma quad_hessian_expand [DecidableEq n] (γ lam σ α : ℝ)
    (K : Matrix r n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, WithLp.toLp 2 (deblurHessianMatrix γ lam σ α K *ᵥ x.ofLp)⟫ =
      ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ +
        (γ - lam * σ * α / 2) * ‖x‖ ^ 2 := by
  rw [deblurHessianMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, smul_eq_mul, add_dotProduct, smul_dotProduct]

private lemma mcp_saddle_step [DecidableEq n] {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W)
    (α lam σ : ℝ) (x : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    -lam * σ * (l1Norm v + (α / 2) * ‖WithLp.toLp 2 (W *ᵥ x.ofLp) - v‖ ^ 2) =
      -(lam * σ * α / 2) * ‖x‖ ^ 2 +
        ⟪WithLp.toLp 2 ((lam * σ * α) • (Wᵀ *ᵥ v.ofLp)), x⟫ -
        lam * σ * (l1Norm v + (α / 2) * ‖v‖ ^ 2) := by
  have hnormW : ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := hW.norm_mulVec_sq x
  rw [norm_sub_sq_real, hnormW, inner_toLp_mulVec_left W v x]
  have hsmul :
      ⟪WithLp.toLp 2 ((lam * σ * α) • (Wᵀ *ᵥ v.ofLp)), x⟫ =
        (lam * σ * α) * ⟪WithLp.toLp 2 (Wᵀ *ᵥ v.ofLp), x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Lower bound in the saddle-point decomposition of $\Phi_\alpha(\mathbf{x})$: for every
$\mathbf{v} \in \mathbb{R}^m$,
$$\langle \mathbf{x}, H\mathbf{x}\rangle + \lambda\sigma\|W\mathbf{x}\|_1 +
\lambda\sum_{i} \omega_i |(D\mathbf{x})_i| + \|\mathbf{y}\|_2^2 + g(\mathbf{x}, \mathbf{v})
\le \Phi_\alpha(\mathbf{x}).$$ -/
theorem quad_add_saddle_le_hybridDeblurObj [DecidableEq n]
    {α : ℝ} (γ : ℝ) {lam σ : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ)
    {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (D : Matrix k n ℝ) (ω : k → ℝ)
    (x : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    ⟪x, WithLp.toLp 2 (deblurHessianMatrix γ lam σ α K *ᵥ x.ofLp)⟫ +
        lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ x.ofLp)) +
        lam * (∑ i : k, ω i * |(D *ᵥ x.ofLp) i|) +
        ‖y‖ ^ 2 + saddleAuxTerm α lam σ K y W x v ≤
      hybridDeblurObj α γ lam σ K y W D ω x := by
  have hmoreau := scaledL1Moreau_le hα (WithLp.toLp 2 (W *ᵥ x.ofLp)) v
  have hls : 0 ≤ lam * σ := mul_nonneg hlam hσ
  have hm1 : -(lam * σ) * (l1Norm v + (α / 2) * ‖WithLp.toLp 2 (W *ᵥ x.ofLp) - v‖ ^ 2) ≤
      -(lam * σ) * scaledL1Moreau α (WithLp.toLp 2 (W *ᵥ x.ofLp)) := by nlinarith
  rw [hybridDeblurObj_def, hybridPrior_def, mcpPenalty_def, data_fidelity_expand,
    quad_hessian_expand, saddleAuxTerm_def]
  have hlin :
      ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ v.ofLp)), x⟫ =
        ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp)), x⟫ +
          ⟪WithLp.toLp 2 ((lam * σ * α) • (Wᵀ *ᵥ v.ofLp)), x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_add]
  have hsaddle := mcp_saddle_step hW α lam σ x v
  linarith

/-- Exact attainment of the saddle-point supremum at
$\mathbf{v}^* = \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(W\mathbf{x})$ for $\alpha > 0$:
$$\Phi_\alpha(\mathbf{x}) = \langle \mathbf{x}, H\mathbf{x}\rangle +
\lambda\sigma\|W\mathbf{x}\|_1 + \lambda\sum_i \omega_i |(D\mathbf{x})_i| +
\|\mathbf{y}\|_2^2 + g(\mathbf{x}, \mathbf{v}^*).$$ -/
theorem hybridDeblurObj_eq_quad_add_saddle_at_prox [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (γ lam σ : ℝ)
    {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (D : Matrix k n ℝ) (ω : k → ℝ)
    (x : EuclideanSpace ℝ n) :
    hybridDeblurObj α γ lam σ K y W D ω x =
      ⟪x, WithLp.toLp 2 (deblurHessianMatrix γ lam σ α K *ᵥ x.ofLp)⟫ +
        lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ x.ofLp)) +
        lam * (∑ i : k, ω i * |(D *ᵥ x.ofLp) i|) +
        ‖y‖ ^ 2 +
        saddleAuxTerm α lam σ K y W x
          (proximalL1 α (WithLp.toLp 2 (W *ᵥ x.ofLp))) := by
  rw [hybridDeblurObj_def, hybridPrior_def, mcpPenalty_def,
    scaledL1Moreau_pos_eq_prox hα, data_fidelity_expand,
    quad_hessian_expand, saddleAuxTerm_def]
  have hlin :
      ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) +
          (lam * σ * α) • (Wᵀ *ᵥ (proximalL1 α (WithLp.toLp 2 (W *ᵥ x.ofLp))).ofLp)), x⟫ =
        ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp)), x⟫ +
          ⟪WithLp.toLp 2 ((lam * σ * α) •
            (Wᵀ *ᵥ (proximalL1 α (WithLp.toLp 2 (W *ᵥ x.ofLp))).ofLp)), x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_add]
  have hsaddle := mcp_saddle_step hW α lam σ x (proximalL1 α (WithLp.toLp 2 (W *ᵥ x.ofLp)))
  linarith

end SaddleDecomposition

/-! ### Spectral Lower Bound for $K^\top K$ and Theorem 3.1 -/

section SpectralAndConvexity

variable {r m n k : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype k]

omit [Fintype n] in
private lemma isHermitian_transpose_mul_self (K : Matrix r n ℝ) :
    (Kᵀ * K).IsHermitian := by
  simp [Matrix.IsHermitian]

/-- The smallest eigenvalue $\lambda_{\min}(K^\top K)$ of the real symmetric matrix $K^\top K$
(`rezatext.tex:384`). -/
noncomputable def minEigenvalueTransposeMulSelf [DecidableEq n] [Nonempty n]
    (K : Matrix r n ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (isHermitian_transpose_mul_self K).eigenvalues

private lemma minEigenvalueTransposeMulSelf_le [DecidableEq n] [Nonempty n]
    (K : Matrix r n ℝ) (j : n) :
    minEigenvalueTransposeMulSelf K ≤ (isHermitian_transpose_mul_self K).eigenvalues j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- The smallest eigenvalue $\lambda_{\min}(K^\top K)$ of the Gram matrix $K^\top K$ is
nonnegative. -/
theorem minEigenvalueTransposeMulSelf_nonneg [DecidableEq n] [Nonempty n]
    (K : Matrix r n ℝ) :
    0 ≤ minEigenvalueTransposeMulSelf K := by
  rw [minEigenvalueTransposeMulSelf, Finset.le_inf'_iff]
  intro j _
  have hKK := isHermitian_transpose_mul_self K
  rw [hKK.eigenvalues_eq j]
  simp only [RCLike.re_to_real, star_trivial]
  set v : n → ℝ := ⇑(hKK.eigenvectorBasis j)
  have hquad : v ⬝ᵥ ((Kᵀ * K) *ᵥ v) = (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Rayleigh-quotient spectral lower bound: for every $\mathbf{x} \in \mathbb{R}^n$,
$$\lambda_{\min}(K^\top K)\|\mathbf{x}\|_2^2 \le
\langle \mathbf{x}, K^\top K \mathbf{x}\rangle.$$ -/
theorem minEigenvalueTransposeMulSelf_mul_norm_sq_le [DecidableEq n] [Nonempty n]
    (K : Matrix r n ℝ) (x : EuclideanSpace ℝ n) :
    minEigenvalueTransposeMulSelf K * ‖x‖ ^ 2 ≤
      ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ := by
  let hKK := isHermitian_transpose_mul_self K
  let b := hKK.eigenvectorBasis
  have hnorm_eq : ‖x‖ ^ 2 = ∑ j : n, (b.repr x j) ^ 2 := by
    have hb := b.repr.norm_map x
    rw [← hb, norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [RCLike.re_to_real, star_trivial, dotProduct, sq]
  have hsum_repr : x = ∑ j : n, b.repr x j • b j := (b.sum_repr x).symm
  have hmulVec_sum :
      (Kᵀ * K) *ᵥ x.ofLp =
        ∑ j : n, (b.repr x j * hKK.eigenvalues j) • (b j).ofLp := by
    calc
      (Kᵀ * K) *ᵥ x.ofLp
        = (Kᵀ * K) *ᵥ (∑ j : n, b.repr x j • b j).ofLp := by rw [← hsum_repr]
      _ = ∑ j : n, b.repr x j • ((Kᵀ * K) *ᵥ (b j).ofLp) := by
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      _ = ∑ j : n, b.repr x j • (hKK.eigenvalues j • (b j).ofLp) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hKK.mulVec_eigenvectorBasis j]
      _ = ∑ j : n, (b.repr x j * hKK.eigenvalues j) • (b j).ofLp := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hinner_eq :
      ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ =
        ∑ j : n, hKK.eigenvalues j * (b.repr x j) ^ 2 := by
    have htoLp :
        WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp) =
          ∑ j : n, (b.repr x j * hKK.eigenvalues j) • b j := by
      ext i
      have hi := congrFun hmulVec_sum i
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      exact hi
    rw [htoLp, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, show ⟪x, b j⟫ = ⟪b j, x⟫ from real_inner_comm _ _,
      ← b.repr_apply_apply x j]
    ring
  rw [hnorm_eq, hinner_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minEigenvalueTransposeMulSelf_le K j) (sq_nonneg _)

omit [Fintype n] in
private lemma convexOn_nonneg_quadForm {q : EuclideanSpace ℝ n → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_parallelogram : ∀ (a b : ℝ) (x y : EuclideanSpace ℝ n),
      a + b = 1 →
        q (a • x + b • y) + (a * b) * q (x - y) = a * q x + b * q y) :
    ConvexOn ℝ Set.univ q := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpar := hq_parallelogram a b x y hab
  have hab_nonneg : 0 ≤ (a * b) * q (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (hq_nonneg (x - y))
  simp only [smul_eq_mul]
  linarith

private lemma shifted_gram_quad_parallelogram [DecidableEq n] [Nonempty n]
    (K : Matrix r n ℝ) (a b : ℝ) (x y : EuclideanSpace ℝ n) (hab : a + b = 1) :
    let q : EuclideanSpace ℝ n → ℝ := fun z ↦
      ⟪z, WithLp.toLp 2 ((Kᵀ * K) *ᵥ z.ofLp)⟫ -
        minEigenvalueTransposeMulSelf K * ‖z‖ ^ 2
    q (a • x + b • y) + (a * b) * q (x - y) = a * q x + b * q y := by
  intro q
  have hsym : ∀ u w : EuclideanSpace ℝ n,
      ⟪u, WithLp.toLp 2 ((Kᵀ * K) *ᵥ w.ofLp)⟫ =
        ⟪w, WithLp.toLp 2 ((Kᵀ * K) *ᵥ u.ofLp)⟫ := by
    intro u w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm ((Kᵀ * K) *ᵥ w.ofLp), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hlin : ∀ (c d : ℝ) (u w : EuclideanSpace ℝ n),
      ⟪c • u + d • w, WithLp.toLp 2 ((Kᵀ * K) *ᵥ (c • u + d • w).ofLp)⟫ =
        c ^ 2 * ⟪u, WithLp.toLp 2 ((Kᵀ * K) *ᵥ u.ofLp)⟫ +
          2 * c * d * ⟪u, WithLp.toLp 2 ((Kᵀ * K) *ᵥ w.ofLp)⟫ +
          d ^ 2 * ⟪w, WithLp.toLp 2 ((Kᵀ * K) *ᵥ w.ofLp)⟫ := by
    intro c d u w
    have hmul :
        WithLp.toLp 2 ((Kᵀ * K) *ᵥ (c • u + d • w).ofLp) =
          c • WithLp.toLp 2 ((Kᵀ * K) *ᵥ u.ofLp) +
            d • WithLp.toLp 2 ((Kᵀ * K) *ᵥ w.ofLp) := by
      ext i
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hsym w u]
    ring
  have hnorm_lin : ∀ (c d : ℝ) (u w : EuclideanSpace ℝ n),
      ‖c • u + d • w‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 + 2 * c * d * ⟪u, w⟫ + d ^ 2 * ‖w‖ ^ 2 := by
    intro c d u w
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hK1 := hlin a b x y
  have hK2 := hlin 1 (-1) x y
  have hN1 := hnorm_lin a b x y
  have hN2 := hnorm_lin 1 (-1) x y
  have hsub : (1 : ℝ) • x + (-1 : ℝ) • y = x - y := by module
  rw [hsub] at hK2 hN2
  dsimp only [q]
  rw [hK1, hK2, hN1, hN2]
  have ha2 : a ^ 2 + a * b = a := by
    calc a ^ 2 + a * b = a * (a + b) := by ring
    _ = a := by rw [hab, mul_one]
  have hb2 : b ^ 2 + a * b = b := by
    calc b ^ 2 + a * b = b * (a + b) := by ring
    _ = b := by rw [hab, mul_one]
  calc
    (a ^ 2 * ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ +
        2 * a * b * ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ y.ofLp)⟫ +
        b ^ 2 * ⟪y, WithLp.toLp 2 ((Kᵀ * K) *ᵥ y.ofLp)⟫ -
        minEigenvalueTransposeMulSelf K *
          (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2)) +
      a * b *
        (1 ^ 2 * ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ +
          2 * 1 * -1 * ⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ y.ofLp)⟫ +
          (-1) ^ 2 * ⟪y, WithLp.toLp 2 ((Kᵀ * K) *ᵥ y.ofLp)⟫ -
          minEigenvalueTransposeMulSelf K *
            (1 ^ 2 * ‖x‖ ^ 2 + 2 * 1 * -1 * ⟪x, y⟫ + (-1) ^ 2 * ‖y‖ ^ 2))
      = (a ^ 2 + a * b) *
          (⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ -
            minEigenvalueTransposeMulSelf K * ‖x‖ ^ 2) +
        (b ^ 2 + a * b) *
          (⟪y, WithLp.toLp 2 ((Kᵀ * K) *ᵥ y.ofLp)⟫ -
            minEigenvalueTransposeMulSelf K * ‖y‖ ^ 2) := by
          ring
    _ = a * (⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ -
          minEigenvalueTransposeMulSelf K * ‖x‖ ^ 2) +
        b * (⟪y, WithLp.toLp 2 ((Kᵀ * K) *ᵥ y.ofLp)⟫ -
          minEigenvalueTransposeMulSelf K * ‖y‖ ^ 2) := by
          rw [ha2, hb2]

private lemma convexOn_hybridDeblurObj_sub_quad [DecidableEq n] [Nonempty n]
    {α γ lam σ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (D : Matrix k n ℝ)
    {ω : k → ℝ} (hω : ∀ i : k, 0 ≤ ω i) :
    let mMod : ℝ := 2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2)
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ n ↦
      hybridDeblurObj α γ lam σ K y W D ω x - (mMod / 2) * ‖x‖ ^ 2) := by
  intro mMod
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  set u := a • x + b • z
  set vStar := proximalL1 α (WithLp.toLp 2 (W *ᵥ u.ofLp))
  have hu_eq := hybridDeblurObj_eq_quad_add_saddle_at_prox hα γ lam σ hW K y D ω u
  have hx_ge := quad_add_saddle_le_hybridDeblurObj γ hα.le hlam.le hσ.le hW K y D ω x vStar
  have hz_ge := quad_add_saddle_le_hybridDeblurObj γ hα.le hlam.le hσ.le hW K y D ω z vStar
  have hq_conv := convexOn_nonneg_quadForm
    (fun w ↦ sub_nonneg.mpr (minEigenvalueTransposeMulSelf_mul_norm_sq_le K w))
    (shifted_gram_quad_parallelogram K)
  have hq_ineq := hq_conv.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
  have hW_ineq :
      l1Norm (WithLp.toLp 2 (W *ᵥ u.ofLp)) ≤
        a * l1Norm (WithLp.toLp 2 (W *ᵥ x.ofLp)) +
          b * l1Norm (WithLp.toLp 2 (W *ᵥ z.ofLp)) := by
    have hlinW :
        WithLp.toLp 2 (W *ᵥ u.ofLp) =
          a • WithLp.toLp 2 (W *ᵥ x.ofLp) + b • WithLp.toLp 2 (W *ᵥ z.ofLp) := by
      ext i
      simp [u, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hlinW]
    simpa [smul_eq_mul] using
      convexOn_l1Norm.2 (Set.mem_univ (WithLp.toLp 2 (W *ᵥ x.ofLp)))
        (Set.mem_univ (WithLp.toLp 2 (W *ᵥ z.ofLp))) ha hb hab
  have hD_ineq :
      (∑ i : k, ω i * |(D *ᵥ u.ofLp) i|) ≤
        a * (∑ i : k, ω i * |(D *ᵥ x.ofLp) i|) +
          b * (∑ i : k, ω i * |(D *ᵥ z.ofLp) i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : (D *ᵥ u.ofLp) i = a * (D *ᵥ x.ofLp) i + b * (D *ᵥ z.ofLp) i := by
      simp [u, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have habs : |(D *ᵥ u.ofLp) i| ≤ a * |(D *ᵥ x.ofLp) i| + b * |(D *ᵥ z.ofLp) i| := by
      rw [hrow]
      calc
        |a * (D *ᵥ x.ofLp) i + b * (D *ᵥ z.ofLp) i|
          ≤ |a * (D *ᵥ x.ofLp) i| + |b * (D *ᵥ z.ofLp) i| := abs_add_le _ _
        _ = a * |(D *ᵥ x.ofLp) i| + b * |(D *ᵥ z.ofLp) i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmul := mul_le_mul_of_nonneg_left habs (hω i)
    linarith
  have hsaddle_aff :
      saddleAuxTerm α lam σ K y W u vStar =
        a * saddleAuxTerm α lam σ K y W x vStar +
          b * saddleAuxTerm α lam σ K y W z vStar := by
    rw [saddleAuxTerm_def, saddleAuxTerm_def, saddleAuxTerm_def]
    have hlin :
        ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), u⟫ =
          a * ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), x⟫ +
            b * ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) +
              (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), z⟫ := by
      dsimp only [u]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hlin]
    calc
      a * ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), x⟫ +
          b * ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), z⟫ -
          lam * σ * (l1Norm vStar + α / 2 * ‖vStar‖ ^ 2)
        = a * ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), x⟫ +
            b * ⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), z⟫ -
            (a + b) * (lam * σ * (l1Norm vStar + α / 2 * ‖vStar‖ ^ 2)) := by
            rw [hab, one_mul]
      _ = a * (⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), x⟫ -
            lam * σ * (l1Norm vStar + α / 2 * ‖vStar‖ ^ 2)) +
          b * (⟪WithLp.toLp 2 (-2 • (Kᵀ *ᵥ y.ofLp) + (lam * σ * α) • (Wᵀ *ᵥ vStar.ofLp)), z⟫ -
            lam * σ * (l1Norm vStar + α / 2 * ‖vStar‖ ^ 2)) := by ring
  have hhess_id : ∀ w : EuclideanSpace ℝ n,
      ⟪w, WithLp.toLp 2 (deblurHessianMatrix γ lam σ α K *ᵥ w.ofLp)⟫ - (mMod / 2) * ‖w‖ ^ 2 =
        ⟪w, WithLp.toLp 2 ((Kᵀ * K) *ᵥ w.ofLp)⟫ -
          minEigenvalueTransposeMulSelf K * ‖w‖ ^ 2 := by
    intro w
    rw [quad_hessian_expand]
    dsimp only [mMod]
    ring
  have hls_pos : 0 < lam * σ := mul_pos hlam hσ
  have h1 : lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ u.ofLp)) ≤
      a * (lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ x.ofLp))) +
        b * (lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ z.ofLp))) := by nlinarith
  have h2 : lam * (∑ i : k, ω i * |(D *ᵥ u.ofLp) i|) ≤
      a * (lam * (∑ i : k, ω i * |(D *ᵥ x.ofLp) i|)) +
        b * (lam * (∑ i : k, ω i * |(D *ᵥ z.ofLp) i|)) := by nlinarith
  have hy_id : ‖y‖ ^ 2 = a * ‖y‖ ^ 2 + b * ‖y‖ ^ 2 := by
    calc ‖y‖ ^ 2 = (a + b) * ‖y‖ ^ 2 := by rw [hab, one_mul]
    _ = a * ‖y‖ ^ 2 + b * ‖y‖ ^ 2 := by ring
  simp only [smul_eq_mul] at hq_ineq ⊢
  have hu_sub :
      hybridDeblurObj α γ lam σ K y W D ω u - mMod / 2 * ‖u‖ ^ 2 =
        (⟪u, WithLp.toLp 2 ((Kᵀ * K) *ᵥ u.ofLp)⟫ -
          minEigenvalueTransposeMulSelf K * ‖u‖ ^ 2) +
        lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ u.ofLp)) +
        lam * (∑ i : k, ω i * |(D *ᵥ u.ofLp) i|) +
        ‖y‖ ^ 2 + saddleAuxTerm α lam σ K y W u vStar := by
    rw [hu_eq]
    have hh := hhess_id u
    linarith
  have hx_sub :
      (⟪x, WithLp.toLp 2 ((Kᵀ * K) *ᵥ x.ofLp)⟫ -
          minEigenvalueTransposeMulSelf K * ‖x‖ ^ 2) +
        lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ x.ofLp)) +
        lam * (∑ i : k, ω i * |(D *ᵥ x.ofLp) i|) +
        ‖y‖ ^ 2 + saddleAuxTerm α lam σ K y W x vStar ≤
      hybridDeblurObj α γ lam σ K y W D ω x - mMod / 2 * ‖x‖ ^ 2 := by
    have hh := hhess_id x
    linarith
  have hz_sub :
      (⟪z, WithLp.toLp 2 ((Kᵀ * K) *ᵥ z.ofLp)⟫ -
          minEigenvalueTransposeMulSelf K * ‖z‖ ^ 2) +
        lam * σ * l1Norm (WithLp.toLp 2 (W *ᵥ z.ofLp)) +
        lam * (∑ i : k, ω i * |(D *ᵥ z.ofLp) i|) +
        ‖y‖ ^ 2 + saddleAuxTerm α lam σ K y W z vStar ≤
      hybridDeblurObj α γ lam σ K y W D ω z - mMod / 2 * ‖z‖ ^ 2 := by
    have hh := hhess_id z
    linarith
  have ha_sub := mul_le_mul_of_nonneg_left hx_sub ha
  have hb_sub := mul_le_mul_of_nonneg_left hz_sub hb
  linarith

/-- Global convexity of the hybrid MCP-TV deblurring objective $\Phi_\alpha$ on
$\mathbb{R}^n$: if $\sigma > 0$, $\lambda > 0$, $\alpha > 0$, $W^\top W = I$, $\omega_i \ge 0$,
and $\gamma \ge \frac{\lambda \sigma \alpha}{2} - \lambda_{\min}(K^\top K)$, then $\Phi_\alpha$
is convex on $\mathbb{R}^n$. -/
theorem convexOn_hybridDeblurObj [DecidableEq n] [Nonempty n]
    {α γ lam σ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α)
    {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (D : Matrix k n ℝ)
    {ω : k → ℝ} (hω : ∀ i : k, 0 ≤ ω i)
    (hγ : lam * σ * α / 2 - minEigenvalueTransposeMulSelf K ≤ γ) :
    ConvexOn ℝ Set.univ (hybridDeblurObj α γ lam σ K y W D ω) := by
  let mMod : ℝ := 2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2)
  have hm_nonneg : 0 ≤ mMod := by
    dsimp only [mMod]
    linarith
  have hstrong : StrongConvexOn Set.univ mMod (hybridDeblurObj α γ lam σ K y W D ω) :=
    strongConvexOn_iff_convex.mpr (convexOn_hybridDeblurObj_sub_quad hα hlam hσ hW K y D hω)
  exact hstrong.convexOn (fun r ↦ by positivity)

/-- Global strong convexity of the hybrid MCP-TV deblurring objective $\Phi_\alpha$ on
$\mathbb{R}^n$: if $\gamma > \frac{\lambda \sigma \alpha}{2} - \lambda_{\min}(K^\top K)$, then
$\Phi_\alpha$ is strongly convex on $\mathbb{R}^n$ with strong-convexity modulus
$m = 2\big(\gamma + \lambda_{\min}(K^\top K) - \frac{\lambda\sigma\alpha}{2}\big) > 0$. -/
theorem strongConvexOn_hybridDeblurObj [DecidableEq n] [Nonempty n]
    {α γ lam σ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α)
    {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (D : Matrix k n ℝ)
    {ω : k → ℝ} (hω : ∀ i : k, 0 ≤ ω i)
    (hγ : lam * σ * α / 2 - minEigenvalueTransposeMulSelf K < γ) :
    0 < 2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2) ∧
      StrongConvexOn Set.univ
        (2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2))
        (hybridDeblurObj α γ lam σ K y W D ω) := by
  refine ⟨by linarith, ?_⟩
  exact strongConvexOn_iff_convex.mpr (convexOn_hybridDeblurObj_sub_quad hα hlam hσ hW K y D hω)

/-- Practical parameter-selection corollary: whenever $\alpha < \frac{2\gamma}{\lambda\sigma}$
(for instance $\alpha = \frac{2\gamma}{\lambda\sigma} - \epsilon$ with $\epsilon > 0$), the
condition $\gamma > \frac{\lambda\sigma\alpha}{2} - \lambda_{\min}(K^\top K)$ is automatically
satisfied, so $\Phi_\alpha$ is strictly strongly convex. -/
theorem strongConvexOn_hybridDeblurObj_of_alpha_lt [DecidableEq n] [Nonempty n]
    {α γ lam σ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α)
    {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r) (D : Matrix k n ℝ)
    {ω : k → ℝ} (hω : ∀ i : k, 0 ≤ ω i)
    (hα_lt : α < 2 * γ / (lam * σ)) :
    0 < 2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2) ∧
      StrongConvexOn Set.univ
        (2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2))
        (hybridDeblurObj α γ lam σ K y W D ω) := by
  have hls : 0 < lam * σ := mul_pos hlam hσ
  have h1 : α * (lam * σ) < 2 * γ := (lt_div_iff₀ hls).mp hα_lt
  have h2 : 0 ≤ minEigenvalueTransposeMulSelf K := minEigenvalueTransposeMulSelf_nonneg K
  exact strongConvexOn_hybridDeblurObj hσ hlam hα hW K y D hω (by linarith)

/-- Periodic forward finite-difference matrix $D \in \mathbb{R}^{N \times N}$ on `ZMod N`,
$(D\mathbf{x})_i = x_{i+1} - x_i$. -/
def periodicDiffMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else if j = i then -1 else 0

/-- Concrete instantiation of strong convexity on the 3-band periodic B-spline tight framelet
matrix `bsplineFrameletMatrix N` and periodic discrete gradient `periodicDiffMatrix N`: whenever
$\sigma > 0$, $\lambda > 0$, $0 < \alpha < \frac{2\gamma}{\lambda\sigma}$, and $\omega_i \ge 0$,
the hybrid MCP-TV objective is strictly strongly convex on $\mathbb{R}^{\mathbb{Z}/N\mathbb{Z}}$. -/
theorem strongConvexOn_hybridDeblurObj_bsplineFramelet (N : ℕ) [NeZero N]
    {α γ lam σ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α)
    (K : Matrix r (ZMod N) ℝ) (y : EuclideanSpace ℝ r)
    {ω : ZMod N → ℝ} (hω : ∀ i : ZMod N, 0 ≤ ω i)
    (hα_lt : α < 2 * γ / (lam * σ)) :
    0 < 2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2) ∧
      StrongConvexOn Set.univ
        (2 * (γ + minEigenvalueTransposeMulSelf K - lam * σ * α / 2))
        (hybridDeblurObj α γ lam σ K y (bsplineFrameletMatrix N) (periodicDiffMatrix N) ω) :=
  strongConvexOn_hybridDeblurObj_of_alpha_lt hσ hlam hα
    (isTightFrameMatrix_bsplineFrameletMatrix N) K y (periodicDiffMatrix N) hω hα_lt

end SpectralAndConvexity

end Papers.arxiv_2604_19314
