module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bethan Evans, Benjamin Etheridge, Stephen Roberts, and Jared Tanner, "Model Merging by
Output-Space Projection", arXiv:2605.29101 (v1), https://arxiv.org/abs/2605.29101. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2605_29101.ProjectionError

/-!
# General-Basis QP, Single-Direction Solution, SVD Weights, and Fisher Merging

Formalizes the general-basis QP, single-direction analysis, SVD-basis merging weights, and
Fisher-weighted merging comparison of Evans, Etheridge, Roberts, and Tanner (*Model Merging by
Output-Space Projection*, `arXiv:2605.29101v1`):

1. **General-basis residual parameterization and downstream Gram matrix (`projActivation`,
   `projResidual`, `generalBasisResidual`, `generalBasisMergedEval`, `downstreamGram`)**:
   for an orthonormal basis $\{q_p\}_{p=0}^{P-1} \subset \mathbb{R}^r$, projected activations
   $\alpha_{k, p}^{(j)} = \langle q_p, \delta_N^{(k)} Z x_j \rangle$, projected residuals
   $\beta_p^{(j)} = \langle L q_p, b_j \rangle$, merged residual
   $\sum_{k, p} d_{k, p} q_p q_p^\top \delta_N^{(k)}$, merged output identity (Equation (9)),
   downstream Gram matrix $G_{p, p'} = \langle L q_p, L q_{p'} \rangle = q_p^\top L^\top L q_{p'}$
   (Equation (10)), symmetry and positive semidefiniteness of $G$, decoupling $G = I_P$ under
   downstream isometry $L^\top L = I_r$, and recovery of diagonal masking in the standard basis.
2. **General-basis QP (Appendix E, Proposition E.1)**:
   exact Hessian $H_{(k, p), (k', p')} = 2 \sum_j \alpha_{k, p}^{(j)} \alpha_{k', p'}^{(j)}
   G_{p, p'}$ and gradient $f_{(k, p)} = 2 \sum_j \alpha_{k, p}^{(j)} \beta_p^{(j)}$,
   quadratic expansion, spectral Moore–Penrose pseudoinverse $H^+$, unconditional range
   membership $\mathbf{f} \in \mathrm{Range}(H)$, Case (1) unique global minimizer
   $\mathbf{d}^* = -H^{-1}\mathbf{f}$ when $H \succ 0$, and Case (2) affine minimizer subspace
   $\{-H^+\mathbf{f} + \mathbf{w} : \mathbf{w} \in \ker(H)\}$ and unique minimum-norm minimizer
   $-H^+\mathbf{f}$ when $H \succeq 0$ is singular.
3. **Single-direction general-basis case (Appendix C, Proposition C.1)**:
   1-D objective $\mathcal{J}(\mathbf{d}) = (\mathbf{d}^\top \mathbf{m} + \beta)^2$ (reduction
   from $P = 1, n = 1, G = I_1$), closed-form unique minimum-norm minimizer
   $\mathbf{d}^* = -\frac{\beta}{\|\mathbf{m}\|^2} \mathbf{m}$ attaining loss $0$ when
   $\mathbf{m} \neq 0$, and constant objective $\beta^2$ when $\mathbf{m} = 0$.
4. **SVD-basis signal-to-total-power weights (Appendix A.1, Assumptions A.1–A.2, Theorem A.3,
   Corollary A.4)**:
   under a shared singular pair $(u, v)$ on a model subset $T$ and downstream isometry
   $L^\top L = I$, derivation of $m_k = \sigma^{(k)} \langle v, Z x \rangle$,
    $\beta = -\sigma^{(j)} \langle v, Z x \rangle$, optimal signal-to-total-power weights
    $d_k^* = \frac{\sigma^{(j)} \sigma^{(k)}}{\sum_{\ell \in T} (\sigma^{(\ell)})^2}$, and
    recovery of model averaging ($1 / |T|$ for equal singular values) and
    direct addition ($1$ for singleton $|T| = 1$).
5. **Fisher-weighted merging (Appendix E.1)**:
   parameter-space quadratic objective $\sum_k (\theta - \theta_k)^\top F_k (\theta - \theta_k)$
   and unique minimizer $\theta^* = (\sum_k F_k)^{-1} \sum_k F_k \theta_k$ when
   $\sum_k F_k \succ 0$.

## Main declarations

- `Papers.arxiv_2605_29101.ModelMerging.projActivation`,
  `Papers.arxiv_2605_29101.ModelMerging.projResidual`,
  `Papers.arxiv_2605_29101.ModelMerging.generalBasisResidual`,
  `Papers.arxiv_2605_29101.ModelMerging.generalBasisMergedEval`,
  `Papers.arxiv_2605_29101.ModelMerging.generalBasisSampleMatrix`,
  `Papers.arxiv_2605_29101.ModelMerging.downstreamGram`,
  `Papers.arxiv_2605_29101.ModelMerging.generalBasisHessian`,
  `Papers.arxiv_2605_29101.ModelMerging.generalBasisGrad`,
  `Papers.arxiv_2605_29101.ModelMerging.symmPinv`.
- `Papers.arxiv_2605_29101.ModelMerging.generalBasisMergedEval_sub_eq`,
  `Papers.arxiv_2605_29101.ModelMerging.downstreamGram_eq_one_of_isometry`,
  `Papers.arxiv_2605_29101.ModelMerging.generalQP_unique_minimizer_of_posDef`,
  `Papers.arxiv_2605_29101.ModelMerging.generalQP_minimizers_eq_affineSubspace`.
- `Papers.arxiv_2605_29101.ModelMerging.oneDimLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.oneDimOptMask`,
  `Papers.arxiv_2605_29101.ModelMerging.oneDimLoss_oneDimOptMask_eq_zero`,
  `Papers.arxiv_2605_29101.ModelMerging.oneDimOptMask_unique_min_norm`,
  `Papers.arxiv_2605_29101.ModelMerging.oneDimLoss_eq_sq_of_eq_zero`.
- `Papers.arxiv_2605_29101.ModelMerging.signalToTotalPowerWeight`,
  `Papers.arxiv_2605_29101.ModelMerging.svdWeights_eq_signalToTotalPower`,
  `Papers.arxiv_2605_29101.ModelMerging.svdWeights_attains_zero_unconditional`,
  `Papers.arxiv_2605_29101.ModelMerging.signalToTotalPowerWeight_equal_singular_values`,
  `Papers.arxiv_2605_29101.ModelMerging.signalToTotalPowerWeight_singleton`.
- `Papers.arxiv_2605_29101.ModelMerging.fisherLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.fisherOptWeights`,
  `Papers.arxiv_2605_29101.ModelMerging.unique_isMinOn_fisherLoss`.

## Source correspondence

- `proofs.tex`:
  - Lines 318–432 (Appendix E, Equations (22)–(26), Proposition E.1, and Appendix E.1).
  - Lines 47–78 (Appendix C, Proposition C.1, Equations (18)–(21)).
- `related.tex`:
  - Lines 82–157 (Appendix A.1, Assumptions A.1–A.2, Equations (12)–(15), Theorem A.3, and
    Corollary A.4). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2605_29101.ModelMerging

private lemma toEuclideanLin_one (α : Type*) [Fintype α] [DecidableEq α] :
    (1 : Matrix α α ℝ).toEuclideanLin = LinearMap.id := by
  ext1 x
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin]

private lemma mul_toEuclideanLin {α β γ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  classical
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]



section GeneralBasisSetup

variable {K P r rIn c d₀ n : ℕ}

/-- Projected activation `α_{k, p}^{(x)} = ⟪q_p, δ_N^{(k)} Z x⟫` (Equation (8)). -/
noncomputable def projActivation (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (Z : Matrix (Fin rIn) (Fin d₀) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) (k : Fin K) (p : Fin P) : ℝ :=
  ⟪q p, (δ k).toEuclideanLin (Z.toEuclideanLin x)⟫_ℝ

theorem projActivation_def (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (Z : Matrix (Fin rIn) (Fin d₀) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) (k : Fin K) (p : Fin P) :
    projActivation q δ Z x k p = ⟪q p, (δ k).toEuclideanLin (Z.toEuclideanLin x)⟫_ℝ := rfl

/-- Projected residual `β_p = ⟪L q_p, b⟫` onto downstream direction `L q_p`. -/
noncomputable def projResidual (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin c)) (p : Fin P) : ℝ :=
  ⟪L.toEuclideanLin (q p), b⟫_ℝ

theorem projResidual_def (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin c)) (p : Fin P) :
    projResidual L q b p = ⟪L.toEuclideanLin (q p), b⟫_ℝ := rfl

/-- General-basis merged layer-`N` residual `∑ k, ∑ p, d_{k, p} (q_p q_pᵀ) δ_N^{(k)}`. -/
def generalBasisResidual (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin P)) : Matrix (Fin r) (Fin rIn) ℝ :=
  ∑ k : Fin K, ∑ p : Fin P,
    d.ofLp (k, p) • (Matrix.vecMulVec (q p).ofLp (q p).ofLp * δ k)

theorem generalBasisResidual_def (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin P)) :
    generalBasisResidual q δ d = ∑ k : Fin K, ∑ p : Fin P,
      d.ofLp (k, p) • (Matrix.vecMulVec (q p).ofLp (q p).ofLp * δ k) := rfl

/-- In the standard coordinate basis `q_p = e_p`, `generalBasisResidual` recovers
`diagMaskResidual`. -/
theorem generalBasisResidual_stdBasis (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin r)) :
    generalBasisResidual (fun p : Fin r ↦ EuclideanSpace.single p (1 : ℝ)) δ d =
      diagMaskResidual δ d := by
  rw [generalBasisResidual_def, diagMaskResidual_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    PiLp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hip : i = p
  · subst hip
    simp
  · simp [hip]

/-- General-basis merged network evaluation `h(x; θ + d · δ)` at layer `N`. -/
noncomputable def generalBasisMergedEval {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (q : Fin P → EuclideanSpace ℝ (Fin (dims (N.val + 1))))
    (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin P))
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    EuclideanSpace ℝ (Fin (dims M)) :=
  perturbedEval W N (generalBasisResidual q δ d) x

theorem generalBasisMergedEval_def {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (q : Fin P → EuclideanSpace ℝ (Fin (dims (N.val + 1))))
    (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin P))
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    generalBasisMergedEval W N q δ d x = perturbedEval W N (generalBasisResidual q δ d) x := rfl

private lemma rankOne_mul_toEuclideanLin {r rIn : ℕ}
    (q : EuclideanSpace ℝ (Fin r)) (M : Matrix (Fin r) (Fin rIn) ℝ)
    (z : EuclideanSpace ℝ (Fin rIn)) :
    (Matrix.vecMulVec q.ofLp q.ofLp * M).toEuclideanLin z =
      ⟪q, M.toEuclideanLin z⟫_ℝ • q := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- General-basis merged output identity (Equation (9)):
`h(x; θ + d · δ) - y = ∑ k, ∑ p, (d_{k, p} * α_{k, p}^{(x)}) • (L q_p) + (h(x; θ) - y)`. -/
theorem generalBasisMergedEval_sub_eq {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (q : Fin P → EuclideanSpace ℝ (Fin (dims (N.val + 1))))
    (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin P))
    (x : EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin (dims M))) :
    generalBasisMergedEval W N q δ d x - y =
      (∑ k : Fin K, ∑ p : Fin P,
        (d.ofLp (k, p) * projActivation q δ (lowerComp W N) x k p) •
          (upperComp W N).toEuclideanLin (q p)) +
        (baseEval W x - y) := by
  rw [generalBasisMergedEval_def, perturbedEval_eq_baseEval_add, generalBasisResidual_def]
  have hlin : (∑ k : Fin K, ∑ p : Fin P,
      d.ofLp (k, p) • (Matrix.vecMulVec (q p).ofLp (q p).ofLp * δ k)).toEuclideanLin
      ((lowerComp W N).toEuclideanLin x) =
      ∑ k : Fin K, ∑ p : Fin P,
        (d.ofLp (k, p) * projActivation q δ (lowerComp W N) x k p) • q p := by
    simp only [Matrix.toEuclideanLin, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    change d.ofLp (k, p) •
        (Matrix.vecMulVec (q p).ofLp (q p).ofLp * δ k).toEuclideanLin
          ((lowerComp W N).toEuclideanLin x) = _
    rw [rankOne_mul_toEuclideanLin, smul_smul, projActivation_def]
  rw [hlin]
  simp only [map_sum, map_smul]
  abel

/-- Per-sample general-basis design matrix `A_x^{basis} ∈ ℝ^{c × (K × P)}` with columns
`α_{k, p}^{(x)} • (L q_p)`. -/
noncomputable def generalBasisSampleMatrix (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (x : EuclideanSpace ℝ (Fin d₀)) :
    Matrix (Fin c) (Fin K × Fin P) ℝ :=
  Matrix.of fun row kp ↦
    projActivation q δ Z x kp.1 kp.2 * (L.toEuclideanLin (q kp.2)).ofLp row

@[simp, grind =]
theorem generalBasisSampleMatrix_apply (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (x : EuclideanSpace ℝ (Fin d₀))
    (row : Fin c) (kp : Fin K × Fin P) :
    generalBasisSampleMatrix L Z q δ x row kp =
      projActivation q δ Z x kp.1 kp.2 * (L.toEuclideanLin (q kp.2)).ofLp row := rfl

/-- Matrix-vector action of `generalBasisSampleMatrix L Z q δ x` on `d`. -/
theorem generalBasisSampleMatrix_toEuclideanLin_eq (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (x : EuclideanSpace ℝ (Fin d₀))
    (d : EuclideanSpace ℝ (Fin K × Fin P)) :
    (generalBasisSampleMatrix L Z q δ x).toEuclideanLin d =
      ∑ k : Fin K, ∑ p : Fin P,
        (d.ofLp (k, p) * projActivation q δ Z x k p) • L.toEuclideanLin (q p) := by
  apply WithLp.ofLp_injective 2
  ext row
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, generalBasisSampleMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Affine representation `h_merge(x; d) - y = A_x^{basis} d + (h(x; θ) - y)` for general-basis
merging. -/
theorem generalBasisMergedEval_sub_eq_sampleMatrix {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (q : Fin P → EuclideanSpace ℝ (Fin (dims (N.val + 1))))
    (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin P))
    (x : EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin (dims M))) :
    generalBasisMergedEval W N q δ d x - y =
      (generalBasisSampleMatrix (upperComp W N) (lowerComp W N) q δ x).toEuclideanLin d +
        (baseEval W x - y) := by
  rw [generalBasisMergedEval_sub_eq, generalBasisSampleMatrix_toEuclideanLin_eq]

/-- Downstream coupling Gram matrix `G_{p, p'} = ⟪L q_p, L q_{p'}⟫ = q_pᵀ Lᵀ L q_{p'}`
(Equation (10)). -/
noncomputable def downstreamGram (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun p p' ↦ ⟪L.toEuclideanLin (q p), L.toEuclideanLin (q p')⟫_ℝ

@[simp, grind =]
theorem downstreamGram_apply (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) (p p' : Fin P) :
    downstreamGram L q p p' = ⟪L.toEuclideanLin (q p), L.toEuclideanLin (q p')⟫_ℝ := rfl

/-- Adjoint identity `downstreamGram L q p p' = ⟪q p, (Lᵀ * L) q p'⟫`. -/
theorem downstreamGram_eq_inner_transpose_mul (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) (p p' : Fin P) :
    downstreamGram L q p p' = ⟪q p, (Lᵀ * L).toEuclideanLin (q p')⟫_ℝ := by
  rw [downstreamGram_apply, mul_toEuclideanLin Lᵀ L (q p'),
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Symmetry of the downstream coupling Gram matrix `Gᵀ = G`. -/
theorem isSymm_downstreamGram (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) :
    (downstreamGram L q).IsSymm := by
  ext p p'
  simp [real_inner_comm]

/-- Positive semidefiniteness of the downstream coupling Gram matrix `G succeq 0`. -/
theorem posSemidef_downstreamGram (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) :
    (downstreamGram L q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_downstreamGram L q, fun x ↦ ?_⟩
  have hnorm : 0 ≤ ‖∑ p : Fin P, x p • L.toEuclideanLin (q p)‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hnorm
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_comm (x _) ⟪_, _⟫_ℝ] at hnorm
  simpa only [star_trivial, dotProduct, Matrix.mulVec, downstreamGram_apply, Finset.mul_sum]
    using hnorm

/-- Under downstream isometry `Lᵀ L = 1` and orthonormal basis `{q_p}`, the coupling matrix
decouples to the identity `G = 1`. -/
theorem downstreamGram_eq_one_of_isometry (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin P → EuclideanSpace ℝ (Fin r)) (hiso : Lᵀ * L = 1) (hq : Orthonormal ℝ q) :
    downstreamGram L q = 1 := by
  ext p p'
  rw [downstreamGram_eq_inner_transpose_mul, hiso, toEuclideanLin_one, LinearMap.id_apply,
    orthonormal_iff_ite.mp hq p p', Matrix.one_apply]

/-- Conversely, for a full orthonormal basis `q` of `ℝ^r`, `downstreamGram L q = 1` implies
`Lᵀ * L = 1`. -/
theorem transpose_mul_self_eq_one_of_downstreamGram_eq_one (L : Matrix (Fin c) (Fin r) ℝ)
    (q : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)))
    (hG : downstreamGram L q = 1) :
    Lᵀ * L = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_one]
  refine q.toBasis.ext fun p' ↦ ?_
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [← q.sum_repr u]
  simp only [sum_inner, real_inner_smul_left, OrthonormalBasis.coe_toBasis]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  have hp := congrFun (congrFun hG p) p'
  rw [downstreamGram_eq_inner_transpose_mul, Matrix.one_apply] at hp
  rw [LinearMap.id_apply, hp, orthonormal_iff_ite.mp q.orthonormal p p']

end GeneralBasisSetup

section GeneralBasisQPFormulas

variable {K P r rIn c d₀ n : ℕ}

/-- General-basis QP Hessian
`H_{(k, p), (k', p')} = 2 ∑ j, α_{k, p}^{(j)} α_{k', p'}^{(j)} G_{p, p'}` (Equation (11)). -/
def generalBasisHessian (α : Fin n → Fin K → Fin P → ℝ)
    (G : Matrix (Fin P) (Fin P) ℝ) : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ :=
  Matrix.of fun kp kp' ↦
    2 * ∑ j : Fin n, α j kp.1 kp.2 * α j kp'.1 kp'.2 * G kp.2 kp'.2

@[simp, grind =]
theorem generalBasisHessian_apply (α : Fin n → Fin K → Fin P → ℝ)
    (G : Matrix (Fin P) (Fin P) ℝ) (kp kp' : Fin K × Fin P) :
    generalBasisHessian α G kp kp' =
      2 * ∑ j : Fin n, α j kp.1 kp.2 * α j kp'.1 kp'.2 * G kp.2 kp'.2 := rfl

/-- General-basis QP gradient `f_{(k, p)} = 2 ∑ j, α_{k, p}^{(j)} β_p^{(j)}` (Equation (11)). -/
def generalBasisGrad (α : Fin n → Fin K → Fin P → ℝ)
    (β : Fin n → Fin P → ℝ) : EuclideanSpace ℝ (Fin K × Fin P) :=
  WithLp.toLp 2 fun kp ↦ 2 * ∑ j : Fin n, α j kp.1 kp.2 * β j kp.2

@[simp, grind =]
theorem generalBasisGrad_apply (α : Fin n → Fin K → Fin P → ℝ)
    (β : Fin n → Fin P → ℝ) (kp : Fin K × Fin P) :
    (generalBasisGrad α β).ofLp kp = 2 * ∑ j : Fin n, α j kp.1 kp.2 * β j kp.2 := rfl

/-- Identification of `diagHessian` for stacked general-basis sample matrices with
`generalBasisHessian`. -/
theorem diagHessian_generalBasisSampleMatrix_eq (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d₀)) :
    diagHessian (fun j ↦ generalBasisSampleMatrix L Z q δ (x j)) =
      generalBasisHessian (fun j k p ↦ projActivation q δ Z (x j) k p)
        (downstreamGram L q) := by
  ext kp kp'
  simp only [diagHessian_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, generalBasisSampleMatrix_apply,
    generalBasisHessian_apply, downstreamGram_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  ring

/-- Identification of `diagGrad` for stacked general-basis sample matrices with
`generalBasisGrad`. -/
theorem diagGrad_generalBasisSampleMatrix_eq (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (q : Fin P → EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d₀))
    (b : Fin n → EuclideanSpace ℝ (Fin c)) :
    diagGrad (fun j ↦ generalBasisSampleMatrix L Z q δ (x j)) b =
      generalBasisGrad (fun j k p ↦ projActivation q δ Z (x j) k p)
        (fun j p ↦ projResidual L q (b j) p) := by
  apply WithLp.ofLp_injective 2
  ext kp
  simp only [diagGrad_def, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, generalBasisSampleMatrix_apply, generalBasisGrad_apply,
    projResidual_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  funext j
  congr 1
  funext row
  congr 1
  funext u
  ring

/-- Proposition E.1 quadratic objective identity:
`∑ j, ‖h_merge(x_j; d) - y_j‖² = (1 / 2) ⟪d, H d⟫ + ⟪f, d⟫ + ∑ j, ‖b_j‖²`. -/
theorem sum_norm_sq_generalBasisMergedEval_eq_quadratic {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (q : Fin P → EuclideanSpace ℝ (Fin (dims (N.val + 1))))
    (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M)))
    (d : EuclideanSpace ℝ (Fin K × Fin P)) :
    let L := upperComp W N
    let Z := lowerComp W N
    let b := fun j ↦ baseEval W (x j) - y j
    let H := generalBasisHessian (fun j k p ↦ projActivation q δ Z (x j) k p)
      (downstreamGram L q)
    let f := generalBasisGrad (fun j k p ↦ projActivation q δ Z (x j) k p)
      (fun j p ↦ projResidual L q (b j) p)
    ∑ j : Fin n, ‖generalBasisMergedEval W N q δ d (x j) - y j‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪d, H.toEuclideanLin d⟫_ℝ + ⟪f, d⟫_ℝ + ∑ j : Fin n, ‖b j‖ ^ 2 := by
  intro L Z b H f
  have hloss : (∑ j : Fin n, ‖generalBasisMergedEval W N q δ d (x j) - y j‖ ^ 2) =
      diagLoss (fun j ↦ generalBasisSampleMatrix L Z q δ (x j)) b d := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [generalBasisMergedEval_sub_eq_sampleMatrix]
  rw [hloss, diagLoss_eq_quadratic, diagHessian_generalBasisSampleMatrix_eq,
    diagGrad_generalBasisSampleMatrix_eq]

end GeneralBasisQPFormulas

section SpectralPseudoinverseAndQP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral Moore–Penrose pseudoinverse `H⁺ = U * diag(λ_i⁻¹) * Uᵀ` of a real symmetric
matrix `H : Matrix ι ι ℝ`. -/
noncomputable def symmPinv {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : Matrix ι ι ℝ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
    star (hH.eigenvectorUnitary : Matrix ι ι ℝ)

theorem symmPinv_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    symmPinv hH = (hH.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℝ) := rfl

private lemma symm_eq_eigenvectorUnitary_mul {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal hH.eigenvalues *
      star (hH.eigenvectorUnitary : Matrix ι ι ℝ) := by
  simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem

/-- Symmetry of the Moore–Penrose pseudoinverse: `(H⁺)ᵀ = H⁺`. -/
theorem isSymm_symmPinv {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (symmPinv hH).IsSymm := by
  rw [symmPinv_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]

private lemma eigenvectorUnitary_diagonal_mul {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (f g : ι → ℝ) :
    ((hH.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal f *
      star (hH.eigenvectorUnitary : Matrix ι ι ℝ)) *
    ((hH.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal g *
      star (hH.eigenvectorUnitary : Matrix ι ι ℝ)) =
    (hH.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ f i * g i) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℝ) := by
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  calc (U * Matrix.diagonal f * star U) * (U * Matrix.diagonal g * star U)
      = U * (Matrix.diagonal f * (star U * U) * Matrix.diagonal g) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * star U := by
          rw [hUU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i ↦ f i * g i) * star U := by
          rw [Matrix.diagonal_mul_diagonal]

/-- First Moore–Penrose identity: `H * H⁺ * H = H`. -/
theorem mul_symmPinv_mul {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    H * symmPinv hH * H = H := by
  conv_lhs =>
    arg 1; arg 1; rw [symm_eq_eigenvectorUnitary_mul hH]
  conv_lhs =>
    arg 1; arg 2; rw [symmPinv_def]
  conv_lhs =>
    arg 2; rw [symm_eq_eigenvectorUnitary_mul hH]
  rw [eigenvectorUnitary_diagonal_mul, eigenvectorUnitary_diagonal_mul]
  have hdiag : (fun i ↦ hH.eigenvalues i * (hH.eigenvalues i)⁻¹ * hH.eigenvalues i) =
      hH.eigenvalues := by
    ext i
    by_cases hi : hH.eigenvalues i = 0 <;> simp [hi]
  rw [hdiag, ← symm_eq_eigenvectorUnitary_mul hH]

/-- Second Moore–Penrose identity: `H⁺ * H * H⁺ = H⁺`. -/
theorem symmPinv_mul_symmPinv {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    symmPinv hH * H * symmPinv hH = symmPinv hH := by
  conv_lhs =>
    arg 1; arg 1; rw [symmPinv_def]
  conv_lhs =>
    arg 1; arg 2; rw [symm_eq_eigenvectorUnitary_mul hH]
  conv_lhs =>
    arg 2; rw [symmPinv_def]
  rw [eigenvectorUnitary_diagonal_mul, eigenvectorUnitary_diagonal_mul]
  have hdiag :
      (fun i ↦ (hH.eigenvalues i)⁻¹ * hH.eigenvalues i * (hH.eigenvalues i)⁻¹) =
        fun i ↦ (hH.eigenvalues i)⁻¹ := by
    ext i
    by_cases hi : hH.eigenvalues i = 0 <;> simp [hi]
  rw [hdiag, ← symmPinv_def]

/-- Third and fourth Moore–Penrose identities: `H⁺ * H` is symmetric (and equals `H * H⁺`). -/
theorem symmPinv_mul_eq_mul_symmPinv {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    symmPinv hH * H = H * symmPinv hH := by
  conv_lhs =>
    arg 1; rw [symmPinv_def]
  conv_lhs =>
    arg 2; rw [symm_eq_eigenvectorUnitary_mul hH]
  conv_rhs =>
    arg 1; rw [symm_eq_eigenvectorUnitary_mul hH]
  conv_rhs =>
    arg 2; rw [symmPinv_def]
  rw [eigenvectorUnitary_diagonal_mul, eigenvectorUnitary_diagonal_mul]
  simp_rw [mul_comm]

/-- Symmetry of `H⁺ * H` (third Moore–Penrose identity). -/
theorem isSymm_symmPinv_mul {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (symmPinv hH * H).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    hH.eq, (isSymm_symmPinv hH).eq, symmPinv_mul_eq_mul_symmPinv hH]

/-- Symmetry of `H * H⁺` (fourth Moore–Penrose identity). -/
theorem isSymm_mul_symmPinv {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (H * symmPinv hH).IsSymm := by
  rw [← symmPinv_mul_eq_mul_symmPinv hH]
  exact isSymm_symmPinv_mul hH

private lemma posDef_mul_inv {H : Matrix ι ι ℝ} (hpos : H.PosDef) : H * H⁻¹ = 1 :=
  Matrix.mul_nonsing_inv H (ne_of_gt hpos.det_pos).isUnit

private lemma posDef_inv_mul {H : Matrix ι ι ℝ} (hpos : H.PosDef) : H⁻¹ * H = 1 :=
  Matrix.nonsing_inv_mul H (ne_of_gt hpos.det_pos).isUnit

/-- When `H` is positive definite, `symmPinv hpos.isHermitian = H⁻¹`. -/
theorem symmPinv_eq_inv_of_posDef {H : Matrix ι ι ℝ} (hpos : H.PosDef) :
    symmPinv hpos.isHermitian = H⁻¹ := by
  have h1 : H * symmPinv hpos.isHermitian * H = H := mul_symmPinv_mul hpos.isHermitian
  calc symmPinv hpos.isHermitian
      = H⁻¹ * (H * symmPinv hpos.isHermitian * H) * H⁻¹ := by
          simp only [Matrix.mul_assoc, posDef_mul_inv hpos, Matrix.mul_one]
          simp only [← Matrix.mul_assoc, posDef_inv_mul hpos, Matrix.one_mul]
    _ = H⁻¹ * H * H⁻¹ := by rw [h1]
    _ = H⁻¹ := by rw [posDef_inv_mul hpos, Matrix.one_mul]

private lemma inner_toEuclideanLin_diagHessian_local {n m : ℕ}
    (A : Fin n → Matrix (Fin m) ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (diagHessian A).toEuclideanLin v⟫_ℝ =
      2 * ∑ j : Fin n, ⟪(A j).toEuclideanLin u, (A j).toEuclideanLin v⟫_ℝ := by
  rw [diagHessian_def, Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply,
    real_inner_smul_right]
  congr 1
  have hsum : (Matrix.toLpLin 2 2 (∑ j : Fin n, (A j)ᵀ * A j)) v =
      ∑ j : Fin n, (A j)ᵀ.toEuclideanLin ((A j).toEuclideanLin v) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.sum_mulVec, Matrix.mulVec_mulVec, WithLp.ofLp_sum,
      Finset.sum_apply]
  rw [hsum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_diagGrad_local {n m : ℕ}
    (A : Fin n → Matrix (Fin m) ι ℝ) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ ι) :
    ⟪diagGrad A b, d⟫_ℝ = 2 * ∑ j : Fin n, ⟪b j, (A j).toEuclideanLin d⟫_ℝ := by
  rw [diagGrad_def, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Unconditional range property for least-squares QPs: for any `A` and `b`,
`diagGrad A b ∈ LinearMap.range (diagHessian A).toEuclideanLin`. -/
theorem diagGrad_mem_range_diagHessian {n m : ℕ} (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    diagGrad A b ∈ LinearMap.range (diagHessian A).toEuclideanLin := by
  let T := (diagHessian A).toEuclideanLin
  change diagGrad A b ∈ LinearMap.range T
  rw [← (LinearMap.range T).orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro v hv
  have hv_self : T v ∈ LinearMap.range T := LinearMap.mem_range_self T v
  have hquad : ⟪v, T v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hv (T v) hv_self
  change ⟪v, (diagHessian A).toEuclideanLin v⟫_ℝ = 0 at hquad
  rw [inner_toEuclideanLin_diagHessian_local] at hquad
  have hsum0 : ∑ j : Fin n, ⟪(A j).toEuclideanLin v, (A j).toEuclideanLin v⟫_ℝ = 0 := by
    linarith
  have hAj : ∀ j : Fin n, (A j).toEuclideanLin v = 0 := by
    intro j
    have hnonneg : ∀ i ∈ Finset.univ,
        (0 : ℝ) ≤ ⟪(A i).toEuclideanLin v, (A i).toEuclideanLin v⟫_ℝ := fun i _ ↦ by
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j (Finset.mem_univ j)
    exact inner_self_eq_zero.mp hj0
  rw [real_inner_comm, inner_diagGrad_local]
  simp [hAj]

/-- **Proposition E.1, Case (1)**: when `H = diagHessian A ≻ 0`,
`d* = -H⁻¹ f` is the unique global minimizer of `diagLoss A b` over `ℝ^ι`. -/
theorem generalQP_unique_minimizer_of_posDef {n m : ℕ} (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (hpos : (diagHessian A).PosDef) :
    let H := diagHessian A
    let f := diagGrad A b
    let dStar := -(H⁻¹).toEuclideanLin f
    H.toEuclideanLin dStar + f = 0 ∧
      IsMinOn (diagLoss A b) Set.univ dStar ∧
      ∀ d : EuclideanSpace ℝ ι, IsMinOn (diagLoss A b) Set.univ d ↔ d = dStar := by
  intro H f dStar
  have hstation : H.toEuclideanLin dStar + f = 0 := by
    dsimp only [dStar]
    rw [map_neg, ← mul_toEuclideanLin H H⁻¹ f, posDef_mul_inv hpos,
      toEuclideanLin_one ι, LinearMap.id_apply, neg_add_cancel]
  have hmin : IsMinOn (diagLoss A b) Set.univ dStar := by
    rw [isMinOn_diagLoss_iff_variational A b convex_univ (Set.mem_univ dStar)]
    intro d _
    rw [hstation, inner_zero_left]
  refine ⟨hstation, hmin, fun d ↦ ⟨fun hd ↦ ?_, fun h ↦ h ▸ hmin⟩⟩
  exact unique_isMinOn_diagLoss_of_posDef A b hpos convex_univ
    (Set.mem_univ d) (Set.mem_univ dStar) hd hmin

/-- **Proposition E.1, Case (2)**: for `H = diagHessian A succeq 0` and
`f = diagGrad A b`, let `dPlus = -(H⁺) f` where
`HPlus = symmPinv (posSemidef_diagHessian A).isHermitian`. Then:
1. `H dPlus + f = 0`,
2. `dPlus` is a global minimizer of `diagLoss A b` over `ℝ^ι`,
3. the set of global minimizers is the affine subspace `{dPlus + w : w ∈ ker(H)}`, and
4. `dPlus` is the unique minimum-norm global minimizer. -/
theorem generalQP_minimizers_eq_affineSubspace {n m : ℕ} (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    let H := diagHessian A
    let f := diagGrad A b
    let HPlus := symmPinv (posSemidef_diagHessian A).isHermitian
    let dPlus := -HPlus.toEuclideanLin f
    H.toEuclideanLin dPlus + f = 0 ∧
      IsMinOn (diagLoss A b) Set.univ dPlus ∧
      (∀ d : EuclideanSpace ℝ ι,
        IsMinOn (diagLoss A b) Set.univ d ↔ d - dPlus ∈ LinearMap.ker H.toEuclideanLin) ∧
      (∀ d : EuclideanSpace ℝ ι,
        IsMinOn (diagLoss A b) Set.univ d → ‖dPlus‖ ≤ ‖d‖ ∧ (‖d‖ = ‖dPlus‖ → d = dPlus)) := by
  intro H f HPlus dPlus
  obtain ⟨u, hu⟩ := diagGrad_mem_range_diagHessian A b
  change H.toEuclideanLin u = f at hu
  have hstation : H.toEuclideanLin dPlus + f = 0 := by
    dsimp only [dPlus]
    rw [← hu, map_neg, ← mul_toEuclideanLin HPlus H u, ← mul_toEuclideanLin H (HPlus * H) u,
      ← Matrix.mul_assoc, mul_symmPinv_mul (posSemidef_diagHessian A).isHermitian]
    dsimp only [H]
    exact neg_add_cancel _
  have hmin : IsMinOn (diagLoss A b) Set.univ dPlus := by
    rw [isMinOn_diagLoss_iff_variational A b convex_univ (Set.mem_univ dPlus)]
    intro d _
    rw [hstation, inner_zero_left]
  have hiff : ∀ d : EuclideanSpace ℝ ι,
      IsMinOn (diagLoss A b) Set.univ d ↔ d - dPlus ∈ LinearMap.ker H.toEuclideanLin := by
    intro d
    constructor
    · intro hd
      have hle1 : diagLoss A b d ≤ diagLoss A b dPlus := hd (Set.mem_univ dPlus)
      have hle2 : diagLoss A b dPlus ≤ diagLoss A b d := hmin (Set.mem_univ d)
      have hdiff := diagLoss_sub_eq A b d dPlus
      change diagLoss A b d - diagLoss A b dPlus =
        ⟪H.toEuclideanLin dPlus + f, d - dPlus⟫_ℝ +
          (1 / 2 : ℝ) * ⟪d - dPlus, H.toEuclideanLin (d - dPlus)⟫_ℝ at hdiff
      rw [hstation, inner_zero_left, zero_add] at hdiff
      have hquad0 : ⟪d - dPlus, H.toEuclideanLin (d - dPlus)⟫_ℝ = 0 := by linarith
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        Matrix.toLpLin_apply] at hquad0
      have hmul0 : H *ᵥ (d - dPlus).ofLp = 0 :=
        (posSemidef_diagHessian A).dotProduct_mulVec_zero_iff.mp hquad0
      rw [LinearMap.mem_ker]
      apply WithLp.ofLp_injective 2
      exact hmul0
    · intro hker
      rw [isMinOn_diagLoss_iff_variational A b convex_univ (Set.mem_univ d)]
      intro d' _
      have hd_eq : H.toEuclideanLin d = H.toEuclideanLin dPlus :=
        sub_eq_zero.mp (map_sub H.toEuclideanLin d dPlus ▸ hker)
      change 0 ≤ ⟪H.toEuclideanLin d + f, d' - d⟫_ℝ
      rw [hd_eq, hstation, inner_zero_left]
  refine ⟨hstation, hmin, hiff, fun d hd ↦ ?_⟩
  have hker : d - dPlus ∈ LinearMap.ker H.toEuclideanLin := (hiff d).mp hd
  have horth : ⟪dPlus, d - dPlus⟫_ℝ = 0 := by
    have hPinvH_sym : (HPlus * H).IsSymm :=
      isSymm_symmPinv_mul (posSemidef_diagHessian A).isHermitian
    have hPinvH_adj : (HPlus * H).toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_of_isSymm hPinvH_sym
    have hdPlus_eq : dPlus = -(HPlus * H).toEuclideanLin u := by
      dsimp only [dPlus]
      rw [← hu, ← mul_toEuclideanLin HPlus H u]
    have hkill : (HPlus * H).toEuclideanLin (d - dPlus) = 0 := by
      rw [mul_toEuclideanLin HPlus H (d - dPlus), LinearMap.mem_ker.mp hker, map_zero]
    have h1 : ⟪dPlus, d - dPlus⟫_ℝ = ⟪-(HPlus * H).toEuclideanLin u, d - dPlus⟫_ℝ := by
      rw [hdPlus_eq]
    rw [h1, inner_neg_left, hPinvH_adj u (d - dPlus), hkill, inner_zero_right, neg_zero]
  have hpyth : ‖d‖ ^ 2 = ‖dPlus‖ ^ 2 + ‖d - dPlus‖ ^ 2 := by
    have hsplit : d = dPlus + (d - dPlus) := by abel
    conv_lhs => rw [hsplit]
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero dPlus (d - dPlus) horth]
  have hle : ‖dPlus‖ ≤ ‖d‖ := by
    have hsq : ‖dPlus‖ ^ 2 ≤ ‖d‖ ^ 2 := by linarith [sq_nonneg ‖d - dPlus‖]
    nlinarith [norm_nonneg dPlus, norm_nonneg d]
  refine ⟨hle, fun heq ↦ ?_⟩
  have hdiff0 : ‖d - dPlus‖ = 0 := by
    have hsq0 : ‖d - dPlus‖ ^ 2 = 0 := by
      rw [heq] at hpyth
      linarith
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)

end SpectralPseudoinverseAndQP

section SingleDirectionCase

variable {K r rIn c d₀ : ℕ}

/-- Single-direction squared-output objective `J(d) = (⟪d, m⟫ + β)²` (Equation (4) of
Appendix A.2). -/
noncomputable def oneDimLoss (m : EuclideanSpace ℝ (Fin K)) (β : ℝ)
    (d : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (⟪d, m⟫_ℝ + β) ^ 2

theorem oneDimLoss_def (m : EuclideanSpace ℝ (Fin K)) (β : ℝ)
    (d : EuclideanSpace ℝ (Fin K)) :
    oneDimLoss m β d = (⟪d, m⟫_ℝ + β) ^ 2 := rfl

/-- Reduction of the general-basis objective to the 1-D objective when `P = 1`, `n = 1`, and
`‖L q_0‖ = 1` (`G_{0, 0} = 1`). -/
theorem generalBasisLoss_one_dir_eq_oneDimLoss (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (q : EuclideanSpace ℝ (Fin r))
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (x : EuclideanSpace ℝ (Fin d₀))
    (b : EuclideanSpace ℝ (Fin c)) (hq : ‖L.toEuclideanLin q‖ = 1)
    (d : EuclideanSpace ℝ (Fin K)) :
    let m : EuclideanSpace ℝ (Fin K) :=
      WithLp.toLp 2 fun k ↦ projActivation (fun _ : Fin 1 ↦ q) δ Z x k 0
    let β : ℝ := projResidual L (fun _ : Fin 1 ↦ q) b 0
    let dProd : EuclideanSpace ℝ (Fin K × Fin 1) := WithLp.toLp 2 fun kp ↦ d.ofLp kp.1
    ‖(∑ k : Fin K, ∑ p : Fin 1,
        (dProd.ofLp (k, p) * projActivation (fun _ : Fin 1 ↦ q) δ Z x k p) •
          L.toEuclideanLin q) + b‖ ^ 2 =
      oneDimLoss m β d + (‖b‖ ^ 2 - β ^ 2) := by
  intro m β dProd
  set u := L.toEuclideanLin q
  have hsum : (∑ k : Fin K, ∑ p : Fin 1,
      (dProd.ofLp (k, p) * projActivation (fun _ : Fin 1 ↦ q) δ Z x k p) • u) =
      ⟪d, m⟫_ℝ • u := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Finset.sum_smul]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [dProd, m, mul_comm]
  rw [hsum, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hq, mul_one,
    real_inner_smul_left]
  have hβ : ⟪u, b⟫_ℝ = β := rfl
  rw [hβ, oneDimLoss_def]
  rw [sq_abs]
  ring

/-- Closed-form 1-D optimal mask `d* = -(β / ‖m‖²) • m` (Equation (5) of Appendix A.2). -/
noncomputable def oneDimOptMask (m : EuclideanSpace ℝ (Fin K)) (β : ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  (-(β / ‖m‖ ^ 2)) • m

theorem oneDimOptMask_def (m : EuclideanSpace ℝ (Fin K)) (β : ℝ) :
    oneDimOptMask m β = (-(β / ‖m‖ ^ 2)) • m := rfl

/-- **Proposition C.1 (attainment)**: when `m ≠ 0`, `oneDimOptMask m β` achieves
zero 1-D loss and is a global minimizer. -/
theorem oneDimLoss_oneDimOptMask_eq_zero {m : EuclideanSpace ℝ (Fin K)} (hm : m ≠ 0) (β : ℝ) :
    oneDimLoss m β (oneDimOptMask m β) = 0 := by
  have hm2 : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  rw [oneDimLoss_def, oneDimOptMask_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hinner : -(β / ‖m‖ ^ 2) * ‖m‖ ^ 2 + β = 0 := by
    field_simp [hm2]
    ring
  rw [hinner, sq, mul_zero]

/-- Global optimality of `oneDimOptMask m β` over `ℝ^K` when `m ≠ 0`. -/
theorem isMinOn_oneDimOptMask {m : EuclideanSpace ℝ (Fin K)} (hm : m ≠ 0) (β : ℝ) :
    IsMinOn (oneDimLoss m β) Set.univ (oneDimOptMask m β) := by
  intro d _
  change oneDimLoss m β (oneDimOptMask m β) ≤ oneDimLoss m β d
  rw [oneDimLoss_oneDimOptMask_eq_zero hm β, oneDimLoss_def]
  exact sq_nonneg _

/-- **Proposition C.1 (unique minimum-norm minimizer)**: when `m ≠ 0`,
`oneDimOptMask m β` has minimal Euclidean norm among all minimizers of `oneDimLoss m β` and is the
unique minimizer achieving that minimal norm. -/
theorem oneDimOptMask_unique_min_norm {m : EuclideanSpace ℝ (Fin K)} (hm : m ≠ 0) (β : ℝ)
    {d : EuclideanSpace ℝ (Fin K)} (hd : IsMinOn (oneDimLoss m β) Set.univ d) :
    ‖oneDimOptMask m β‖ ≤ ‖d‖ ∧ (‖d‖ = ‖oneDimOptMask m β‖ → d = oneDimOptMask m β) := by
  have hzero : oneDimLoss m β d = 0 := by
    have h1 := hd (Set.mem_univ (oneDimOptMask m β))
    change oneDimLoss m β d ≤ oneDimLoss m β (oneDimOptMask m β) at h1
    rw [oneDimLoss_oneDimOptMask_eq_zero hm β] at h1
    exact le_antisymm h1 (sq_nonneg _)
  have hdm : ⟪m, d⟫_ℝ = -β := by
    have hsq0 : ⟪d, m⟫_ℝ + β = 0 := sq_eq_zero_iff.mp hzero
    rw [real_inner_comm] at hsq0
    linarith
  have hdOptm : ⟪m, oneDimOptMask m β⟫_ℝ = -β := by
    have hsq0 : ⟪oneDimOptMask m β, m⟫_ℝ + β = 0 :=
      sq_eq_zero_iff.mp (oneDimLoss_oneDimOptMask_eq_zero hm β)
    rw [real_inner_comm] at hsq0
    linarith
  have horth : ⟪oneDimOptMask m β, d - oneDimOptMask m β⟫_ℝ = 0 := by
    have h1 : ⟪oneDimOptMask m β, d - oneDimOptMask m β⟫_ℝ =
        ⟪(-(β / ‖m‖ ^ 2)) • m, d - oneDimOptMask m β⟫_ℝ := rfl
    rw [h1, real_inner_smul_left, inner_sub_right, hdm, hdOptm, sub_self, mul_zero]
  have hpyth : ‖d‖ ^ 2 = ‖oneDimOptMask m β‖ ^ 2 + ‖d - oneDimOptMask m β‖ ^ 2 := by
    have hsplit : d = oneDimOptMask m β + (d - oneDimOptMask m β) := by abel
    conv_lhs => rw [hsplit]
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hle : ‖oneDimOptMask m β‖ ≤ ‖d‖ := by
    have hsq : ‖oneDimOptMask m β‖ ^ 2 ≤ ‖d‖ ^ 2 := by
      linarith [sq_nonneg ‖d - oneDimOptMask m β‖]
    nlinarith [norm_nonneg (oneDimOptMask m β), norm_nonneg d]
  refine ⟨hle, fun heq ↦ ?_⟩
  have hdiff0 : ‖d - oneDimOptMask m β‖ = 0 := by
    have hsq0 : ‖d - oneDimOptMask m β‖ ^ 2 = 0 := by
      rw [heq] at hpyth
      linarith
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)

/-- **Proposition C.1 (degenerate case `m = 0`)**: when `m = 0`, `oneDimLoss 0 β` is
constant and equal to `β²`, so every `d` is optimal. -/
theorem oneDimLoss_eq_sq_of_eq_zero (β : ℝ) (d : EuclideanSpace ℝ (Fin K)) :
    oneDimLoss (0 : EuclideanSpace ℝ (Fin K)) β d = β ^ 2 := by
  simp [oneDimLoss_def]

end SingleDirectionCase

section SVDBasisSignalToTotalPower

variable {K r rIn c d₀ : ℕ}

/-- Shared singular-direction structure (Assumption A.1 of Appendix A.1):
a subset `T : Finset (Fin K)` of models share unit left singular vector
`u : EuclideanSpace ℝ (Fin r)` and right singular vector `v : EuclideanSpace ℝ (Fin rIn)` with
scalar singular values `σ k`, while remainders `R k` are orthogonal to `u` (`uᵀ R_k = 0`). -/
structure SharedSingularDirection (K r rIn : ℕ) where
  /-- Active subset of fine-tuned models sharing singular direction `(u, v)`. -/
  T : Finset (Fin K)
  /-- Shared unit left singular vector `u ∈ ℝ^r`. -/
  u : EuclideanSpace ℝ (Fin r)
  /-- Shared right singular vector `v ∈ ℝ^{rIn}`. -/
  v : EuclideanSpace ℝ (Fin rIn)
  /-- Unit-norm condition `‖u‖ = 1`. -/
  hu : ‖u‖ = 1
  /-- Scalar singular values `σ_k` along `(u, v)` for each model `k`. -/
  σ : Fin K → ℝ
  /-- Orthogonal remainder matrices `R_k` satisfying `uᵀ R_k = 0`. -/
  R : Fin K → Matrix (Fin r) (Fin rIn) ℝ
  /-- Orthogonality of remainders `R_k` to left singular vector `u`. -/
  hR_orth : ∀ k : Fin K, ∀ w : EuclideanSpace ℝ (Fin rIn), ⟪u, (R k).toEuclideanLin w⟫_ℝ = 0
  /-- Layer-`N` task residual matrices `δ_N^{(k)}`. -/
  δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ
  /-- Rank-one plus orthogonal-remainder decomposition of each `δ_N^{(k)}`. -/
  hδ_eq : ∀ k : Fin K,
    δ k = (if k ∈ T then σ k • Matrix.vecMulVec u.ofLp v.ofLp else 0) + R k

/-- Scalar projection formula (Equation (13) of Appendix A.1): under Assumption A.1,
`m_k = ⟪u, δ_k Z x⟫ = if k ∈ T then σ_k * ⟪v, Z x⟫ else 0`. -/
theorem svdShared_scalarProj (S : SharedSingularDirection K r rIn)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (x : EuclideanSpace ℝ (Fin d₀)) (k : Fin K) :
    ⟪S.u, (S.δ k).toEuclideanLin (Z.toEuclideanLin x)⟫_ℝ =
      if k ∈ S.T then S.σ k * ⟪S.v, Z.toEuclideanLin x⟫_ℝ else 0 := by
  let z := Z.toEuclideanLin x
  rw [S.hδ_eq k]
  change ⟪S.u, ((if k ∈ S.T then S.σ k • Matrix.vecMulVec S.u.ofLp S.v.ofLp else 0) +
      S.R k).toEuclideanLin z⟫_ℝ = _
  rw [Matrix.toEuclideanLin, map_add, LinearMap.add_apply]
  change ⟪S.u,
      (if k ∈ S.T then S.σ k • Matrix.vecMulVec S.u.ofLp S.v.ofLp else 0).toEuclideanLin z +
        (S.R k).toEuclideanLin z⟫_ℝ = _
  rw [inner_add_right, S.hR_orth k z, add_zero]
  split_ifs with hk
  · rw [Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply, real_inner_smul_right]
    congr 1
    have hrank : ⟪S.u, (Matrix.vecMulVec S.u.ofLp S.v.ofLp).toEuclideanLin z⟫_ℝ =
        ⟪S.u, S.u⟫_ℝ * ⟪S.v, z⟫_ℝ := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext i₁
      congr 1
      funext i
      ring
    rw [hrank, real_inner_self_eq_norm_sq, S.hu, one_pow, one_mul]
  · simp

/-- Projected residual formula (Equation (14) of Appendix A.1): under Assumptions
A.1 and A.2 (`Lᵀ L = 1`), if target `y_j = L (W_N + δ_j) Z x` was
produced by model `j ∈ T`, then `β = ⟪L u, h(x; θ) - y_j⟫ = -σ_j * ⟪v, Z x⟫`. -/
theorem svdShared_projectedResidual (S : SharedSingularDirection K r rIn)
    (L : Matrix (Fin c) (Fin r) ℝ) (hiso : Lᵀ * L = 1)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (W_N : Matrix (Fin r) (Fin rIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) {j : Fin K} (hj : j ∈ S.T) :
    let baseOut := L.toEuclideanLin ((W_N * Z).toEuclideanLin x)
    let targetJ := L.toEuclideanLin (((W_N + S.δ j) * Z).toEuclideanLin x)
    ⟪L.toEuclideanLin S.u, baseOut - targetJ⟫_ℝ = -S.σ j * ⟪S.v, Z.toEuclideanLin x⟫_ℝ := by
  intro baseOut targetJ
  have hsub : baseOut - targetJ =
      -L.toEuclideanLin ((S.δ j).toEuclideanLin (Z.toEuclideanLin x)) := by
    dsimp only [baseOut, targetJ]
    rw [Matrix.add_mul, Matrix.toEuclideanLin, map_add, LinearMap.add_apply, map_add]
    change L.toEuclideanLin ((W_N * Z).toEuclideanLin x) -
        (L.toEuclideanLin ((W_N * Z).toEuclideanLin x) +
          L.toEuclideanLin ((S.δ j * Z).toEuclideanLin x)) = _
    rw [mul_toEuclideanLin (S.δ j) Z x]
    abel
  rw [hsub, inner_neg_right, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← mul_toEuclideanLin Lᵀ L ((S.δ j).toEuclideanLin (Z.toEuclideanLin x)), hiso,
    toEuclideanLin_one (Fin r), LinearMap.id_apply, svdShared_scalarProj S Z x j]
  split_ifs
  rw [neg_mul]

/-- Signal-to-total-power merge weight (Equation (15) of Appendix A.1):
`d_k* = (σ_j * σ_k) / ∑ ℓ ∈ T, σ_ℓ²` for `k ∈ T` and `0` for `k ∉ T`. -/
noncomputable def signalToTotalPowerWeight (σ : Fin K → ℝ) (T : Finset (Fin K))
    (j k : Fin K) : ℝ :=
  if k ∈ T then (σ j * σ k) / ∑ ℓ ∈ T, (σ ℓ) ^ 2 else 0

theorem signalToTotalPowerWeight_def (σ : Fin K → ℝ) (T : Finset (Fin K)) (j k : Fin K) :
    signalToTotalPowerWeight σ T j k =
      if k ∈ T then (σ j * σ k) / ∑ ℓ ∈ T, (σ ℓ) ^ 2 else 0 := rfl

/-- **Theorem A.3 (unconditional attainment)**: whenever
`∑ ℓ ∈ T, σ_ℓ² ≠ 0`, `signalToTotalPowerWeight σ T j` attains zero 1-D loss and is globally
optimal regardless of whether `s = ⟪v, Z x⟫` vanishes. -/
theorem svdWeights_attains_zero_unconditional (S : SharedSingularDirection K r rIn)
    (L : Matrix (Fin c) (Fin r) ℝ) (hiso : Lᵀ * L = 1)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (W_N : Matrix (Fin r) (Fin rIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) {j : Fin K} (hj : j ∈ S.T)
    (hpow : (∑ ℓ ∈ S.T, (S.σ ℓ) ^ 2) ≠ 0) :
    let m : EuclideanSpace ℝ (Fin K) :=
      WithLp.toLp 2 fun k ↦ ⟪S.u, (S.δ k).toEuclideanLin (Z.toEuclideanLin x)⟫_ℝ
    let β : ℝ := ⟪L.toEuclideanLin S.u,
      L.toEuclideanLin ((W_N * Z).toEuclideanLin x) -
        L.toEuclideanLin (((W_N + S.δ j) * Z).toEuclideanLin x)⟫_ℝ
    let dStar : EuclideanSpace ℝ (Fin K) :=
      WithLp.toLp 2 (signalToTotalPowerWeight S.σ S.T j)
    oneDimLoss m β dStar = 0 ∧ IsMinOn (oneDimLoss m β) Set.univ dStar := by
  intro m β dStar
  set s := ⟪S.v, Z.toEuclideanLin x⟫_ℝ
  have hm_eq : ∀ k : Fin K, m.ofLp k = if k ∈ S.T then S.σ k * s else 0 :=
    fun k ↦ svdShared_scalarProj S Z x k
  have hβ_eq : β = -S.σ j * s := svdShared_projectedResidual S L hiso Z W_N x hj
  have hinner : ⟪dStar, m⟫_ℝ + β = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hβ_eq]
    have hterm : ∀ k : Fin K, m.ofLp k * dStar.ofLp k =
        if k ∈ S.T then ((S.σ j * s) * (S.σ k) ^ 2) / ∑ ℓ ∈ S.T, (S.σ ℓ) ^ 2 else 0 := by
      intro k
      dsimp only [dStar]
      rw [signalToTotalPowerWeight_def, hm_eq k]
      split_ifs with hk
      · ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_div, ← Finset.mul_sum]
    have hdiv : (S.σ j * s * ∑ ℓ ∈ S.T, (S.σ ℓ) ^ 2) / (∑ ℓ ∈ S.T, (S.σ ℓ) ^ 2) = S.σ j * s :=
      mul_div_cancel_right₀ (S.σ j * s) hpow
    rw [hdiv]
    ring
  have hloss0 : oneDimLoss m β dStar = 0 := by
    rw [oneDimLoss_def, hinner, sq, mul_zero]
  refine ⟨hloss0, fun d _ ↦ ?_⟩
  change oneDimLoss m β dStar ≤ oneDimLoss m β d
  rw [hloss0, oneDimLoss_def]
  exact sq_nonneg _

/-- **Theorem A.3 (unique minimum-norm formula)**: when `s = ⟪v, Z x⟫ ≠ 0` and
`∑ ℓ ∈ T, σ_ℓ² ≠ 0`, `oneDimOptMask m β` coincides identically with
`signalToTotalPowerWeight σ T j`. -/
theorem svdWeights_eq_signalToTotalPower (S : SharedSingularDirection K r rIn)
    (L : Matrix (Fin c) (Fin r) ℝ) (hiso : Lᵀ * L = 1)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (W_N : Matrix (Fin r) (Fin rIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) {j : Fin K} (hj : j ∈ S.T)
    (hs : ⟪S.v, Z.toEuclideanLin x⟫_ℝ ≠ 0)
    (hpow : (∑ ℓ ∈ S.T, (S.σ ℓ) ^ 2) ≠ 0) :
    let m : EuclideanSpace ℝ (Fin K) :=
      WithLp.toLp 2 fun k ↦ ⟪S.u, (S.δ k).toEuclideanLin (Z.toEuclideanLin x)⟫_ℝ
    let β : ℝ := ⟪L.toEuclideanLin S.u,
      L.toEuclideanLin ((W_N * Z).toEuclideanLin x) -
        L.toEuclideanLin (((W_N + S.δ j) * Z).toEuclideanLin x)⟫_ℝ
    oneDimOptMask m β = WithLp.toLp 2 (signalToTotalPowerWeight S.σ S.T j) := by
  intro m β
  set s := ⟪S.v, Z.toEuclideanLin x⟫_ℝ
  have hnorm_m : ‖m‖ ^ 2 = (∑ ℓ ∈ S.T, (S.σ ℓ) ^ 2) * s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin K, ‖m.ofLp k‖ ^ 2 = if k ∈ S.T then (S.σ k) ^ 2 * s ^ 2 else 0 := by
      intro k
      dsimp only [m]
      rw [svdShared_scalarProj S Z x k]
      split_ifs
      · rw [Real.norm_eq_abs, sq_abs]
        ring
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul]
  have hβ_eq : β = -S.σ j * s := svdShared_projectedResidual S L hiso Z W_N x hj
  apply WithLp.ofLp_injective 2
  ext k
  rw [oneDimOptMask_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp only [signalToTotalPowerWeight_def]
  dsimp only [m]
  rw [svdShared_scalarProj S Z x k, hβ_eq, hnorm_m]
  split_ifs with hk
  · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    field_simp [hpow, hs2]
    dsimp only [s]
    ring
  · simp

/-- **Corollary A.4, part 1 (model averaging)**: when all models in `T` have
equal nonzero singular value `σ_k = σ₀`, `signalToTotalPowerWeight σ T j k = 1 / |T|`. -/
theorem signalToTotalPowerWeight_equal_singular_values (σ : Fin K → ℝ) (T : Finset (Fin K))
    (σ₀ : ℝ) (hσ₀ : σ₀ ≠ 0) (heq : ∀ ℓ ∈ T, σ ℓ = σ₀) {j k : Fin K} (hj : j ∈ T) (hk : k ∈ T) :
    signalToTotalPowerWeight σ T j k = 1 / (T.card : ℝ) := by
  rw [signalToTotalPowerWeight_def]
  split_ifs
  rw [heq j hj, heq k hk]
  have hsum : ∑ ℓ ∈ T, (σ ℓ) ^ 2 = (T.card : ℝ) * σ₀ ^ 2 := by
    calc ∑ ℓ ∈ T, (σ ℓ) ^ 2
        = ∑ _ℓ ∈ T, σ₀ ^ 2 := Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [heq ℓ hℓ]
      _ = (T.card : ℝ) * σ₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero ⟨j, hj⟩)
  have hσ2 : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀
  field_simp [hcard, hσ2]

/-- **Corollary A.4, part 2 (direct addition)**: when `T = {j}` is a singleton
with `σ_j ≠ 0`, `signalToTotalPowerWeight σ {j} j j = 1`. -/
theorem signalToTotalPowerWeight_singleton (σ : Fin K → ℝ) (j : Fin K) (hσ : σ j ≠ 0) :
    signalToTotalPowerWeight σ {j} j j = 1 := by
  rw [signalToTotalPowerWeight_def]
  split_ifs with hj
  · rw [Finset.sum_singleton]
    have hσ2 : (σ j) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2]
  · exact absurd (Finset.mem_singleton_self j) hj

end SVDBasisSignalToTotalPower

section FisherMerging

variable {K P : ℕ}

/-- Parameter-space Fisher-weighted merging objective
`J_Fisher(w) = ∑ k, ⟪w - θ_k, F_k (w - θ_k)⟫` (Appendix E.1). -/
noncomputable def fisherLoss (F : Fin K → Matrix (Fin P) (Fin P) ℝ)
    (θ : Fin K → EuclideanSpace ℝ (Fin P)) (w : EuclideanSpace ℝ (Fin P)) : ℝ :=
  ∑ k : Fin K, ⟪w - θ k, (F k).toEuclideanLin (w - θ k)⟫_ℝ

theorem fisherLoss_def (F : Fin K → Matrix (Fin P) (Fin P) ℝ)
    (θ : Fin K → EuclideanSpace ℝ (Fin P)) (w : EuclideanSpace ℝ (Fin P)) :
    fisherLoss F θ w = ∑ k : Fin K, ⟪w - θ k, (F k).toEuclideanLin (w - θ k)⟫_ℝ := rfl

/-- Closed-form Fisher-weighted merge solution `w* = (∑ k, F_k)⁻¹ ∑ k, F_k θ_k`. -/
noncomputable def fisherOptWeights (F : Fin K → Matrix (Fin P) (Fin P) ℝ)
    (θ : Fin K → EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  (∑ k : Fin K, F k)⁻¹.toEuclideanLin (∑ k : Fin K, (F k).toEuclideanLin (θ k))

theorem fisherOptWeights_def (F : Fin K → Matrix (Fin P) (Fin P) ℝ)
    (θ : Fin K → EuclideanSpace ℝ (Fin P)) :
    fisherOptWeights F θ =
      (∑ k : Fin K, F k)⁻¹.toEuclideanLin (∑ k : Fin K, (F k).toEuclideanLin (θ k)) := rfl

/-- When each `F_k` is symmetric and `F_sum = ∑ k, F_k ≻ 0`, `fisherOptWeights F θ` is the unique
global minimizer of `fisherLoss F θ` over `ℝ^P`. -/
theorem unique_isMinOn_fisherLoss (F : Fin K → Matrix (Fin P) (Fin P) ℝ)
    (θ : Fin K → EuclideanSpace ℝ (Fin P))
    (hsym : ∀ k : Fin K, (F k).IsSymm)
    (hpos : (∑ k : Fin K, F k).PosDef) :
    let wStar := fisherOptWeights F θ
    IsMinOn (fisherLoss F θ) Set.univ wStar ∧
      ∀ w : EuclideanSpace ℝ (Fin P), IsMinOn (fisherLoss F θ) Set.univ w → w = wStar := by
  intro wStar
  let Fsum : Matrix (Fin P) (Fin P) ℝ := ∑ k : Fin K, F k
  have hFsum_wStar : Fsum.toEuclideanLin wStar = ∑ k : Fin K, (F k).toEuclideanLin (θ k) := by
    dsimp only [wStar, fisherOptWeights_def, Fsum]
    rw [← mul_toEuclideanLin Fsum Fsum⁻¹ _, posDef_mul_inv hpos,
      toEuclideanLin_one (Fin P), LinearMap.id_apply]
  have hsym_lin : ∀ k : Fin K, ∀ u v : EuclideanSpace ℝ (Fin P),
      ⟪u, (F k).toEuclideanLin v⟫_ℝ = ⟪v, (F k).toEuclideanLin u⟫_ℝ := by
    intro k u v
    have hfk : (F k).toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_of_isSymm (hsym k)
    exact (hfk u v).symm.trans (real_inner_comm _ _)
  have hdiff : ∀ w : EuclideanSpace ℝ (Fin P),
      fisherLoss F θ w - fisherLoss F θ wStar =
        ⟪w - wStar, Fsum.toEuclideanLin (w - wStar)⟫_ℝ := by
    intro w
    have hterm : ∀ k : Fin K,
        ⟪w - θ k, (F k).toEuclideanLin (w - θ k)⟫_ℝ -
          ⟪wStar - θ k, (F k).toEuclideanLin (wStar - θ k)⟫_ℝ =
        ⟪w - wStar, (F k).toEuclideanLin (w - wStar)⟫_ℝ +
          2 * ⟪w - wStar, (F k).toEuclideanLin (wStar - θ k)⟫_ℝ := by
      intro k
      have hsplit : w - θ k = (w - wStar) + (wStar - θ k) := by abel
      rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
        hsym_lin k (wStar - θ k) (w - wStar)]
      ring
    rw [fisherLoss_def, fisherLoss_def, ← Finset.sum_sub_distrib]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_apply : ∀ z : EuclideanSpace ℝ (Fin P),
        (∑ k : Fin K, (F k).toEuclideanLin z) = Fsum.toEuclideanLin z := fun z ↦ by
      dsimp only [Fsum]
      rw [Matrix.toEuclideanLin, map_sum, LinearMap.sum_apply]
    have hcross : ∑ k : Fin K, ⟪w - wStar, (F k).toEuclideanLin (wStar - θ k)⟫_ℝ = 0 := by
      simp_rw [map_sub, inner_sub_right, Finset.sum_sub_distrib, ← inner_sum, hsum_apply,
        hFsum_wStar, sub_self]
    have hquad : ∑ k : Fin K, ⟪w - wStar, (F k).toEuclideanLin (w - wStar)⟫_ℝ =
        ⟪w - wStar, Fsum.toEuclideanLin (w - wStar)⟫_ℝ := by
      rw [← inner_sum, hsum_apply]
    rw [hcross, hquad, mul_zero, add_zero]
  have hmin : IsMinOn (fisherLoss F θ) Set.univ wStar := by
    intro w _
    change fisherLoss F θ wStar ≤ fisherLoss F θ w
    have hd := hdiff w
    have hnn : 0 ≤ ⟪w - wStar, Fsum.toEuclideanLin (w - wStar)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        Matrix.toLpLin_apply]
      exact hpos.posSemidef.dotProduct_mulVec_nonneg (w - wStar).ofLp
    linarith [hd, hnn]
  refine ⟨hmin, fun w hw ↦ ?_⟩
  by_contra hne
  have hle : fisherLoss F θ w ≤ fisherLoss F θ wStar := hw (Set.mem_univ wStar)
  have hd := hdiff w
  have hne' : (w - wStar).ofLp ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h))
  have hpos' : 0 < ⟪w - wStar, Fsum.toEuclideanLin (w - wStar)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.toLpLin_apply]
    exact hpos.dotProduct_mulVec_pos hne'
  linarith [hd, hpos', hle]

end FisherMerging

end Papers.arxiv_2605_29101.ModelMerging
