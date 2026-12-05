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

public import Papers.arxiv_2604_19314.Convexity
public import Papers.arxiv_2604_19314.McpSplitting
public import Papers.arxiv_2604_19314.Subproblems

/-!
# Counterexamples for Source Discrepancies and Sharpness of Standing Hypotheses

This module provides compiling Lean 4 counterexamples backing the five discrepancies documented in
`README.md#formalization-notes` as well as sharpness witnesses for the standing hypotheses of
Theorem 3.1:

1. **Errata counterexamples (backing `README.md#formalization-notes`)**:
   - **Proposition 2.6(iii) (`rezatext.tex:312`)**: The prose states *"If $\alpha > 0$, then
     $S_\beta$ is continuously differentiable and convex"*, writing $S_\beta$ with an unquantified
     symbol $\beta$ instead of $S_\alpha$. For $\beta = -1$, the quadratic infimum
     $\inf_{v \in \mathbb{R}} \{|v| + \frac{\beta}{2}(x - v)^2\}$ diverges to $-\infty$ at every
     $x \in \mathbb{R}$ (`unscaledQuadraticInf_unbounded_below_of_neg`).
   - **Section 2.2 (`rezatext.tex:333–347`)**: The scalar MCP penalty is defined with parameter
     $\alpha$ as $\phi_{\lambda,\alpha}(t) = \int_0^{|t|} (\lambda - |z|/\alpha)_+\,dz$, while the
     vector penalty for $\lambda = 1$ is written $\|\mathbf{x}\|_{\mathrm{MCP}} = \|\mathbf{x}\|_1
     - S_\alpha(\mathbf{x})$ (which equals $\sum_i \phi_{1,\alpha^{-1}}(x_i)$ rather than
     $\sum_i \phi_{1,\alpha}(x_i)$ when $\alpha \neq 1$; `scalarMcp_one_ne_mcpPenalty_at_two`).
   - **Eqs. `(3.1)` and `(3.15)`–`(3.18)` (`rezatext.tex:364, 743, 751, 759, 768`)**: The
     blur-kernel quadratic objective omits the exponent $^2$ on $\|\boldsymbol{k}\|_2$, whereas the
     FFT normal equations use $\nu\|\boldsymbol{k}\|_2^2$
     (`not_isMinOn_unsquared_kernelObj_at_fft_sol`).
   - **Eq. `(3.19)` (`\label{tt4}`, `rezatext.tex:790`)**: The blur-kernel gradient subproblem
     writes $\xi\|\boldsymbol{q} - \boldsymbol{k}\|_2^2$ omitting $\nabla$ on $\boldsymbol{k}$
     (`not_isMinOn_omitted_grad_kernelGradObj`).
   - **Proof of Proposition 3.2 (`rezatext.tex:601–602`)**: The saddle-point display for $f_1$
     omits $-\|\boldsymbol{v}\|_1$ inside the supremum and writes coefficient $-1$ instead of $-2$
     on the cross term (`mcpSubproblemSmooth_ne_paper_line601_formula`).
2. **Sharpness of standing hypotheses (excluded from `README.md#formalization-notes`)**:
   - **Theorem 3.1 (`\label{th1}`, `rezatext.tex:375–390`)**: Demonstrates necessity of the
     standing tight-frame condition $W^\top W = I$ (`rezatext.tex:220`) and weight nonnegativity
     $\omega_i \ge 0$ (`rezatext.tex:358`) (`not_convexOn_hybridDeblurObj_without_tightFrame`,
     `not_convexOn_hybridDeblurObj_without_nonneg_weights`).

## Main declarations

- `Papers.arxiv_2604_19314.unscaledQuadraticInf_unbounded_below_of_neg`
- `Papers.arxiv_2604_19314.scalarMcp_one_ne_mcpPenalty_at_two`
- `Papers.arxiv_2604_19314.not_convexOn_hybridDeblurObj_without_tightFrame`
- `Papers.arxiv_2604_19314.not_convexOn_hybridDeblurObj_without_nonneg_weights`
- `Papers.arxiv_2604_19314.not_isMinOn_unsquared_kernelObj_at_fft_sol`
- `Papers.arxiv_2604_19314.not_isMinOn_omitted_grad_kernelGradObj`
- `Papers.arxiv_2604_19314.mcpSubproblemSmooth_ne_paper_line601_formula`

## Source correspondence

- Proposition 2.6(iii) (`rezatext.tex:312`)
- Section 2.2 (`rezatext.tex:333–347`)
- Theorem 3.1 (`\label{th1}`, `rezatext.tex:375–390`)
- Proof of Proposition 3.2 (`rezatext.tex:601–602`)
- Eqs. `(3.18)`–`(3.19)` (`\label{tt5}`, `rezatext.tex:767–802`)

## Formalization Notes

- Backs the five formalization errata in `README.md#formalization-notes`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_19314

section Counterexamples

/-- For $\beta = -1 < 0$ and every $x \in \mathbb{R}$, the infimal-convolution objective
$v \mapsto |v| + \frac{\beta}{2}(x - v)^2$ is unbounded below on $\mathbb{R}$. -/
theorem unscaledQuadraticInf_unbounded_below_of_neg (x : ℝ) :
    ¬ BddBelow (Set.range fun v : ℝ ↦ |v| + (-1 / 2 : ℝ) * (x - v) ^ 2) := by
  rintro ⟨M, hM⟩
  let v : ℝ := x + |x| + |M| + 4
  have hv_mem : |v| + (-1 / 2 : ℝ) * (x - v) ^ 2 ∈
      Set.range (fun u : ℝ ↦ |u| + (-1 / 2 : ℝ) * (x - u) ^ 2) := ⟨v, rfl⟩
  have hle : M ≤ |v| + (-1 / 2 : ℝ) * (x - v) ^ 2 := hM hv_mem
  have hv_pos : 0 < v := by
    have hx : 0 ≤ x + |x| := by linarith [neg_abs_le x]
    dsimp only [v]
    linarith [abs_nonneg M]
  have hxv : v - x = |x| + |M| + 4 := by
    dsimp only [v]
    ring
  have hsq : (|x| + |M| + 4) ^ 2 = (x - v) ^ 2 := by
    have h1 : x - v = -(|x| + |M| + 4) := by linarith
    rw [h1]
    ring
  have hv_le : v ≤ 2 * |x| + |M| + 4 := by
    have hx : x ≤ |x| := le_abs_self x
    dsimp only [v]
    linarith
  have hM_le : -|M| ≤ M := neg_abs_le M
  rw [abs_of_pos hv_pos, ← hsq] at hle
  nlinarith [sq_nonneg |x|, sq_nonneg |M|, mul_nonneg (abs_nonneg x) (abs_nonneg M),
    abs_nonneg x, abs_nonneg M]

/-- For $\alpha = 2$ and $\mathbf{x} = (1) \in \mathbb{R}^1$, the uninverted scalar MCP
$\phi_{1,2}(1) = \frac{3}{4}$ differs from $\|(1)\|_{\mathrm{MCP}} = 1 - S_2(1) =
\frac{1}{4}$. -/
theorem scalarMcp_one_ne_mcpPenalty_at_two :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    scalarMcp 1 2 (x 0) ≠ mcpPenalty 2 x := by
  intro x
  have hleft : scalarMcp 1 2 (x 0) = 3 / 4 := by
    rw [scalarMcp_eq_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 2)]
    have hx0 : x 0 = 1 := rfl
    rw [hx0, abs_one]
    norm_num
  have hright : mcpPenalty 2 x = 1 / 4 := by
    rw [← sum_scalarMcp_one_inv_eq_mcpPenalty (by norm_num : (0 : ℝ) < 2) x,
      Fin.sum_univ_one, scalarMcp_eq_of_pos zero_lt_one (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    have hx0 : x 0 = 1 := rfl
    rw [hx0, abs_one]
    norm_num
  rw [hleft, hright]
  norm_num

/-- Sharpness of the tight-frame hypothesis $W^\top W = I$: on $\mathbb{R}^1$ with $K = 0$,
$D = 0$, $\omega = 0$, $\lambda = 1$, $\sigma = 1$, $\alpha = 1$, and
$\gamma = \frac{1}{2} = \frac{\lambda\sigma\alpha}{2} - \lambda_{\min}(K^\top K)$, choosing
$W = (2)$ yields a non-convex objective $\Phi_1$. -/
theorem not_convexOn_hybridDeblurObj_without_tightFrame :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (2 : ℝ))
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let ω : Fin 1 → ℝ := fun _ ↦ 0
    (1 : ℝ) * 1 * 1 / 2 - minEigenvalueTransposeMulSelf K ≤ 1 / 2 ∧
      ¬ ConvexOn ℝ Set.univ (hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω) := by
  intro K y W D ω
  have hK0 : minEigenvalueTransposeMulSelf K = 0 := by
    apply le_antisymm _ (minEigenvalueTransposeMulSelf_nonneg K)
    have hmul := minEigenvalueTransposeMulSelf_mul_norm_sq_le K
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    have hnorm1 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    have hKzero : (Kᵀ * K) *ᵥ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))).ofLp = 0 := by
      simp [K]
    rw [hnorm1, mul_one, hKzero] at hmul
    simpa using hmul
  refine ⟨by rw [hK0]; norm_num, fun hconv ↦ ?_⟩
  let xPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hst0 : EuclideanSpace.softThreshold 1 (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext i
    simp [Real.softThreshold_of_abs_le]
  have h0 : hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω 0 = 0 := by
    simp [hybridDeblurObj_def, hybridPrior_def, mcpPenalty_def, scaledL1Moreau_pos_eq_prox,
      proximalL1_def, l1Norm_def, hst0, y]
  have hpos_val : hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω xPos = 1 := by
    have hnorm : ‖xPos‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
      simp [xPos, dotProduct]
    have hWpos : WithLp.toLp 2 (W *ᵥ xPos.ofLp) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := by
      ext i
      fin_cases i
      simp [W, xPos, Matrix.mulVec, dotProduct]
    have hmcp : mcpPenalty 1 (WithLp.toLp 2 (W *ᵥ xPos.ofLp)) = 1 / 2 := by
      rw [hWpos, mcpPenalty_def, scaledL1Moreau_pos_eq_prox zero_lt_one, proximalL1_def,
        l1Norm_def, l1Norm_def, norm_sq_eq_re_inner (𝕜 := ℝ),
        EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [inv_one, EuclideanSpace.softThreshold_apply,
        RCLike.re_to_real, star_trivial, dotProduct, PiLp.sub_apply]
      rw [Real.softThreshold_of_ge zero_le_one (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    rw [hybridDeblurObj_def, hybridPrior_def, hnorm, hmcp]
    have hKzero : ‖WithLp.toLp 2 (K *ᵥ xPos.ofLp) - y‖ ^ 2 = 0 := by simp [K, y]
    rw [hKzero]
    simp [D, ω]
    norm_num
  have hhalf_pt : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • xPos =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    ext i
    simp [xPos]
  have hhalf_val : hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) = 5 / 8 := by
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))‖ ^ 2 = 1 / 4 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
      norm_num
    have hWhalf : WithLp.toLp 2 (W *ᵥ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))).ofLp) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i
      fin_cases i
      simp [W, Matrix.mulVec, dotProduct]
    have hmcp : mcpPenalty 1
        (WithLp.toLp 2 (W *ᵥ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))).ofLp)) = 1 / 2 := by
      rw [hWhalf, mcpPenalty_def, scaledL1Moreau_pos_eq_prox zero_lt_one, proximalL1_def,
        l1Norm_def, l1Norm_def, norm_sq_eq_re_inner (𝕜 := ℝ),
        EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [inv_one, EuclideanSpace.softThreshold_apply,
        RCLike.re_to_real, star_trivial, dotProduct, PiLp.sub_apply]
      rw [Real.softThreshold_of_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)]
      norm_num
    rw [hybridDeblurObj_def, hybridPrior_def, hnorm, hmcp]
    have hKzero :
        ‖WithLp.toLp 2 (K *ᵥ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))).ofLp) - y‖ ^ 2 =
          0 := by simp [K, y]
    rw [hKzero]
    simp [D, ω]
    norm_num
  have hineq := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1))) (Set.mem_univ xPos)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hhalf_pt, hhalf_val, h0, hpos_val] at hineq
  simp only [smul_eq_mul] at hineq
  norm_num at hineq

/-- Sharpness of nonnegative gradient weights $\omega_i \ge 0$: on $\mathbb{R}^1$ with
$K = 0$, $W = I_1$, $D = I_1$, $\lambda = 1$, $\sigma = 1$, $\alpha = 1$, and
$\gamma = \frac{1}{2}$, choosing $\omega_0 = -2$ gives $\Phi_1(\pm 1) = -1 < 0 = \Phi_1(0)$,
violating convexity. -/
theorem not_convexOn_hybridDeblurObj_without_nonneg_weights :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ω : Fin 1 → ℝ := fun _ ↦ -2
    IsTightFrameMatrix W ∧
      (1 : ℝ) * 1 * 1 / 2 - minEigenvalueTransposeMulSelf K ≤ 1 / 2 ∧
      ¬ ConvexOn ℝ Set.univ (hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω) := by
  intro K y W D ω
  have hW : IsTightFrameMatrix W := by simp [isTightFrameMatrix_iff, W]
  have hK0 : minEigenvalueTransposeMulSelf K = 0 := by
    apply le_antisymm _ (minEigenvalueTransposeMulSelf_nonneg K)
    have hmul := minEigenvalueTransposeMulSelf_mul_norm_sq_le K
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    have hnorm1 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    have hKzero : (Kᵀ * K) *ᵥ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))).ofLp = 0 := by
      simp [K]
    rw [hnorm1, mul_one, hKzero] at hmul
    simpa using hmul
  refine ⟨hW, by rw [hK0]; norm_num, fun hconv ↦ ?_⟩
  let xPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let xNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  have hmid : (1 / 2 : ℝ) • xPos + (1 / 2 : ℝ) • xNeg = 0 := by
    ext i
    simp [xPos, xNeg]
  have hst0 : EuclideanSpace.softThreshold 1 (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext i
    simp [Real.softThreshold_of_abs_le]
  have h0 : hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω 0 = 0 := by
    simp [hybridDeblurObj_def, hybridPrior_def, mcpPenalty_def, scaledL1Moreau_pos_eq_prox,
      proximalL1_def, l1Norm_def, hst0, y]
  have hpos_val : hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω xPos = -1 := by
    have hnorm : ‖xPos‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
      simp [xPos, dotProduct]
    have hWx : WithLp.toLp 2 (W *ᵥ xPos.ofLp) = xPos := by ext i; simp [W]
    have hmcp : mcpPenalty 1 (WithLp.toLp 2 (W *ᵥ xPos.ofLp)) = 1 / 2 := by
      rw [hWx, mcpPenalty_def, scaledL1Moreau_pos_eq_prox zero_lt_one, proximalL1_def,
        l1Norm_def, l1Norm_def, norm_sq_eq_re_inner (𝕜 := ℝ),
        EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [inv_one, EuclideanSpace.softThreshold_apply,
        RCLike.re_to_real, star_trivial, dotProduct, PiLp.sub_apply, xPos]
      rw [Real.softThreshold_of_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)]
      norm_num
    rw [hybridDeblurObj_def, hybridPrior_def, hnorm, hmcp]
    have hKzero : ‖WithLp.toLp 2 (K *ᵥ xPos.ofLp) - y‖ ^ 2 = 0 := by simp [K, y]
    rw [hKzero, Fin.sum_univ_one]
    simp [D, ω, xPos]
    norm_num
  have hneg_val : hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω xNeg = -1 := by
    have heven : hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω xNeg =
        hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω (-xPos) := by
      congr 1
    rw [heven]
    have hneg_eq :
        hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω (-xPos) =
          hybridDeblurObj 1 (1 / 2) 1 1 K y W D ω xPos := by
      rw [hybridDeblurObj_def, hybridDeblurObj_def, hybridPrior_def, hybridPrior_def,
        mcpPenalty_def, mcpPenalty_def, scaledL1Moreau_pos_eq_prox zero_lt_one,
        scaledL1Moreau_pos_eq_prox zero_lt_one, proximalL1_def, proximalL1_def]
      have hKneg : ‖WithLp.toLp 2 (K *ᵥ (-xPos).ofLp) - y‖ ^ 2 = 0 := by simp [K, y]
      have hKpos : ‖WithLp.toLp 2 (K *ᵥ xPos.ofLp) - y‖ ^ 2 = 0 := by simp [K, y]
      have hWneg : WithLp.toLp 2 (W *ᵥ (-xPos).ofLp) =
          -WithLp.toLp 2 (W *ᵥ xPos.ofLp) := by
        ext i
        simp [Matrix.mulVec_neg]
      rw [hKneg, hKpos, norm_neg, hWneg, l1Norm_neg, EuclideanSpace.softThreshold_neg,
        l1Norm_neg, neg_sub_neg, norm_sub_rev, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [D, Matrix.one_mulVec, xPos]
    rw [hneg_eq, hpos_val]
  have hineq := hconv.2 (Set.mem_univ xPos) (Set.mem_univ xNeg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, h0, hpos_val, hneg_val] at hineq
  simp only [smul_eq_mul] at hineq
  norm_num at hineq

/-- On $\mathbb{R}^1$ with $X = (1)$, $\nabla\mathbf{y} = (2)$, $\nu = 1$, and $\xi = 0$, the
normal-equation minimizer $k^* = 1$ of the squared objective
$\|X\mathbf{k} - \nabla\mathbf{y}\|_2^2 + \nu\|\mathbf{k}\|_2^2$ does not minimize the
unsquared objective $\|X\mathbf{k} - \nabla\mathbf{y}\|_2^2 + \nu\|\mathbf{k}\|_2$ (value $2$
at $k = 1$ versus $7/4$ at $k = 3/2$). -/
theorem not_isMinOn_unsquared_kernelObj_at_fft_sol :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let yGrad : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let kStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let unsquaredObj : EuclideanSpace ℝ (Fin 1) → ℝ := fun k ↦
      ‖WithLp.toLp 2 (X *ᵥ k.ofLp) - yGrad‖ ^ 2 + (1 : ℝ) * ‖k‖
    IsMinOn (kernelQuadSubproblemObj 1 0 X yGrad (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) Set.univ kStar ∧
      ¬ IsMinOn unsquaredObj Set.univ kStar := by
  intro X yGrad kStar unsquaredObj
  refine ⟨?_, ?_⟩
  · rw [isMinOn_kernelQuadSubproblemObj_iff_normalEq zero_le_one le_rfl]
    ext i
    fin_cases i
    simp [X, yGrad, kStar, Matrix.mulVec, dotProduct]
    norm_num
  · intro hmin
    let kBetter : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ))
    have hle := isMinOn_univ_iff.mp hmin kBetter
    have h1 : unsquaredObj kStar = 2 := by
      dsimp only [unsquaredObj]
      rw [EuclideanSpace.real_norm_sq_eq]
      have hnorm : ‖kStar‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [kStar]
      rw [hnorm]
      simp [X, yGrad, kStar]
      norm_num
    have h2 : unsquaredObj kBetter = 7 / 4 := by
      dsimp only [unsquaredObj]
      rw [EuclideanSpace.real_norm_sq_eq]
      have hnorm : ‖kBetter‖ = 3 / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp only [kBetter, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        exact Real.sqrt_sq (by norm_num)
      rw [hnorm]
      simp [X, yGrad, kBetter]
      norm_num
    linarith

/-- On $\mathbb{R}^1$ with $\eta = 1$, $\varpi = 1$, $\xi = 1$, $k = (2)$, and $\nabla k = (0)$,
the soft-thresholding solution $q^* = \mathrm{softThreshold}(1/2, 0) = 0$ is not a global
minimizer of $\eta\sum_i \varpi_i |q_i| + \xi\|\mathbf{q} - \mathbf{k}\|_2^2$ (value $4$ at
$q = 0$ versus $7/4$ at $q = 3/2$). -/
theorem not_isMinOn_omitted_grad_kernelGradObj :
    let ϖ : Fin 1 → ℝ := fun _ ↦ 1
    let dk : EuclideanSpace ℝ (Fin 1) := 0
    let k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let qStar : EuclideanSpace ℝ (Fin 1) :=
      weightedSoftThreshold (fun i ↦ 1 * ϖ i / (2 * 1)) dk
    let omittedGradObj : EuclideanSpace ℝ (Fin 1) → ℝ := fun q ↦
      (1 : ℝ) * (∑ i : Fin 1, ϖ i * |q i|) + (1 : ℝ) * ‖q - k‖ ^ 2
    IsMinOn (kernelGradSubproblemObj 1 1 ϖ dk) Set.univ qStar ∧
      ¬ IsMinOn omittedGradObj Set.univ qStar := by
  intro ϖ dk k qStar omittedGradObj
  refine ⟨(isMinOn_kernelGradSubproblemObj_iff zero_le_one zero_lt_one
    (fun _ ↦ zero_le_one) dk qStar).mpr rfl, fun hmin ↦ ?_⟩
  let qBetter : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ))
  have hle := isMinOn_univ_iff.mp hmin qBetter
  have hq0 : qStar = 0 := by
    ext i
    fin_cases i
    simp only [qStar, weightedSoftThreshold_apply, dk, PiLp.zero_apply]
    exact Real.softThreshold_zero_right_of_nonneg (by simp [ϖ])
  have h1 : omittedGradObj qStar = 4 := by
    dsimp only [omittedGradObj]
    rw [hq0, EuclideanSpace.real_norm_sq_eq]
    simp [ϖ, k]
    norm_num
  have h2 : omittedGradObj qBetter = 7 / 4 := by
    dsimp only [omittedGradObj]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [ϖ, k, qBetter]
    norm_num
  linarith

/-- For $\beta = \lambda = \sigma = \alpha = 1$, $y_W = (1)$, and $u = (2)$, the exact smooth
objective $f_1(u) = \|u - y_W\|_2^2 - S_1(u) = -1/2$ differs from the truncated saddle-point
expression without $-\|v\|_1$ and without the factor $2$ on the cross term (which equals
$3/2$). -/
theorem mcpSubproblemSmooth_ne_paper_line601_formula :
    let yW : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let v : EuclideanSpace ℝ (Fin 1) := proximalL1 1 u
    mcpSubproblemSmooth 1 1 1 1 yW u ≠
      ((1 : ℝ) / (1 * 1) - 1 / 2) * ‖u‖ ^ 2 +
        ((-(1 / (1 * 1)) * ⟪yW, u⟫ + 1 * ⟪v, u⟫) - (1 / 2) * ‖v‖ ^ 2) := by
  intro yW u v
  have hv : v = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    ext i
    fin_cases i
    simp only [v, proximalL1_def, EuclideanSpace.softThreshold_apply, inv_one, u]
    rw [Real.softThreshold_of_ge zero_le_one (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num
  have hleft : mcpSubproblemSmooth 1 1 1 1 yW u = -1 / 2 := by
    have hv' : proximalL1 1 u = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := hv
    have hS : scaledL1Moreau 1 u = 3 / 2 := by
      rw [scaledL1Moreau_pos_eq_prox (by norm_num : (0 : ℝ) < 1), hv', l1Norm_def,
        EuclideanSpace.real_norm_sq_eq]
      simp [u]
      norm_num
    rw [mcpSubproblemSmooth_def, hS, EuclideanSpace.real_norm_sq_eq]
    simp [u, yW]
    norm_num
  have hright :
      ((1 : ℝ) / (1 * 1) - 1 / 2) * ‖u‖ ^ 2 +
        ((-(1 / (1 * 1)) * ⟪yW, u⟫ + 1 * ⟪v, u⟫) - (1 / 2) * ‖v‖ ^ 2) = 3 / 2 := by
    simp only [hv, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
      u, yW, dotProduct, Fin.sum_univ_one, star_trivial]
    norm_num
  rw [hleft, hright]
  norm_num

end Counterexamples

end Papers.arxiv_2604_19314
