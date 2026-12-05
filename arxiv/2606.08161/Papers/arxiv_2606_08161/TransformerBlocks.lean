module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Huang, Hector R. Rodriguez,
   Dingcheng Yang, Zuochang Ye, Yibo Lin, Wenjian Yu, "AttentionCap: Transformer Based
   Capacitance Matrix Learning Toward Full-Chip Extraction", arXiv:2606.08161 (v1),
   https://arxiv.org/abs/2606.08161v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.PermutationEquivariant
public import PaperLib.Analysis.Approximation.SiLUActivation
public import PaperLib.Analysis.Matrix.InducedOperatorNorm
public import PaperLib.Analysis.Matrix.SinkhornScaling.Taylor
public import Papers.arxiv_2606_08161.CapacitanceMatrix

/-!
# Modern Transformer Building Blocks: Multi-Head Attention, SwiGLU, and RMSNorm

This module formalizes the modern Transformer encoder building blocks (Section 2.3, Fig. 1
`\label{fig:arch}`, Eq. 2 `\label{eq:att}`, and Eqs. 3–4) of *AttentionCap: Transformer Based
Capacitance Matrix Learning Toward Full-Chip Extraction* (`arXiv:2606.08161v1`):

1. **Row-Wise Softmax and Multi-Head Self-Attention (Eq. 2)**:
   - Permutation conjugation equivariance (`rowSoftmax_submatrix`) of the canonical row-wise
     softmax operator `Matrix.rowSoftmax` from `PaperLib.Analysis.Matrix.SinkhornScaling.Taylor`.
   - Single-head scaled dot-product attention
     $\mathbf{O}_i = \mathsf{softmax}(\mathbf{Q}_i\mathbf{K}_i^\top / \sqrt{d_k})\mathbf{V}_i$
     (`AttentionHeadWeights`, `AttentionHeadWeights.headOutput`) and multi-head concatenation
     and projection $\mathsf{MHA}(\mathbf{h}) = [\mathbf{O}_1, \dots, \mathbf{O}_M]\mathbf{W}_O$
     (`MHAWeights`, `concatHeads`, `multiHeadAttention`), together with the exact bridge
     (`multiHeadAttention_eq_function_multiHeadAttention`) to the canonical
     `Function.multiHeadAttention` operator from
     `PaperLib.Analysis.Approximation.PermutationEquivariant`.
2. **SwiGLU Feed-Forward Network and RMSNorm (Eqs. 3–4)**:
   - Canonical SiLU activation `Real.silu` ($\sigma(z) = z / (1 + e^{-z})$ from
     `PaperLib.Analysis.Approximation.SiLUActivation`) and SwiGLU position-wise feed-forward
     network $\mathsf{FFN}(\mathbf{x}) =
       [(\mathbf{x}\mathbf{W}_{\text{up}}) \otimes \sigma(\mathbf{x}\mathbf{W}_{\text{gate}})]
       \mathbf{W}_{\text{down}}^\top$ (`SwiGLUWeights`, `swigluVec`, `swigluFFN`).
   - Root-mean-square layer normalization
     $\mathsf{RMSNorm}(\mathbf{x}) =
       \frac{\mathbf{x}}{\sqrt{\frac{1}{d}\sum_{i=1}^d x_i^2 + \epsilon}} \otimes \bm{\gamma}$
     (`RMSNormParams`, `rmsDenominator`, `rmsNormVec`, `rmsNorm`), exact bridge
     (`rmsDenominator_eq_sqrt_rmsVecNorm_sq`) to the canonical `Matrix.rmsVecNorm` norm from
     `PaperLib.Analysis.Matrix.InducedOperatorNorm`, denominator positivity, normalized $\ell^2$
     norm bound, and positive scalar scale invariance at $\epsilon = 0$.
3. **Pre-Norm Residual Transformer Encoder Layer and Stack (Fig. 1)**:
   - Pre-norm residual layer $\mathbf{h}^{(l-1)} \mapsto \mathbf{h}^{(l)}$ (`TransformerLayer`,
     `TransformerLayer.attnBlock`, `TransformerLayer.eval`) and $L$-layer stack
     (`transformerEncoder`), together with row-permutation equivariance of each layer and stack.

## Main declarations

- `Papers.arxiv_2606_08161.rowSoftmax_submatrix`,
  `Papers.arxiv_2606_08161.AttentionHeadWeights`, `Papers.arxiv_2606_08161.MHAWeights`,
  `Papers.arxiv_2606_08161.concatHeads`, `Papers.arxiv_2606_08161.multiHeadAttention`,
  `Papers.arxiv_2606_08161.multiHeadAttention_eq_function_multiHeadAttention`,
  `Papers.arxiv_2606_08161.isPermEquivariant_multiHeadAttention`
- `Papers.arxiv_2606_08161.SwiGLUWeights`,
  `Papers.arxiv_2606_08161.swigluVec`, `Papers.arxiv_2606_08161.swigluFFN`
- `Papers.arxiv_2606_08161.RMSNormParams`, `Papers.arxiv_2606_08161.rmsDenominator`,
  `Papers.arxiv_2606_08161.rmsDenominator_eq_sqrt_rmsVecNorm_sq`,
  `Papers.arxiv_2606_08161.rmsDenominator_zero_eq_rmsVecNorm`,
  `Papers.arxiv_2606_08161.rmsNormVec`, `Papers.arxiv_2606_08161.rmsNorm`
- `Papers.arxiv_2606_08161.TransformerLayer`, `Papers.arxiv_2606_08161.transformerEncoder`,
  `Papers.arxiv_2606_08161.transformerEncoder_submatrix`

## Source correspondence

- `\label{sec:prelim_att}`, `\label{eq:att}` (`dac26_acm_v2_camera.tex`,
  lines 180–213): `Matrix.rowSoftmax`, `rowSoftmax_submatrix`, `AttentionHeadWeights`,
  `MHAWeights`, `multiHeadAttention`, `multiHeadAttention_eq_function_multiHeadAttention`,
  `isPermEquivariant_multiHeadAttention`, `Real.silu`, `SwiGLUWeights`, `swigluFFN`,
  `RMSNormParams`, `rmsDenominator`, `rmsDenominator_eq_sqrt_rmsVecNorm_sq`,
  `rmsDenominator_zero_eq_rmsVecNorm`, `rmsNorm`, `TransformerLayer`, `transformerEncoder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08161

open Matrix
open scoped Matrix

/-! ### 1. Row-Wise Softmax and Multi-Head Self-Attention (Section 2.3, Eq. 2) -/

section Attention

variable {n m : Type*}

/-- Simultaneous row-and-column permutation of a square score matrix commutes with
`Matrix.rowSoftmax`. -/
theorem rowSoftmax_submatrix [Fintype n] (π : Equiv.Perm n) (S : Matrix n n ℝ) :
    Matrix.rowSoftmax (S.submatrix π π) = (Matrix.rowSoftmax S).submatrix π π := by
  ext i j
  simp only [Matrix.rowSoftmax_apply, submatrix_apply, Finset.softmax_apply]
  congr 1
  exact Equiv.sum_comp π fun b ↦ Real.exp (S (π i) b)

/-- Weight matrices $(\mathbf{W}_Q^{(i)}, \mathbf{W}_K^{(i)}, \mathbf{W}_V^{(i)})$ for a single
attention head with model dimension `d` and head key/value dimension `d_k`. -/
@[ext]
structure AttentionHeadWeights (d d_k : ℕ) where
  /-- Query projection matrix $\mathbf{W}_Q^{(i)} \in \mathbb{R}^{d \times d_k}$. -/
  wQ : Matrix (Fin d) (Fin d_k) ℝ
  /-- Key projection matrix $\mathbf{W}_K^{(i)} \in \mathbb{R}^{d \times d_k}$. -/
  wK : Matrix (Fin d) (Fin d_k) ℝ
  /-- Value projection matrix $\mathbf{W}_V^{(i)} \in \mathbb{R}^{d \times d_k}$. -/
  wV : Matrix (Fin d) (Fin d_k) ℝ

namespace AttentionHeadWeights

variable {d d_k : ℕ} (W : AttentionHeadWeights d d_k)

/-- Projected query matrix
$\mathbf{Q}_i = \mathbf{h}\mathbf{W}_Q^{(i)} \in \mathbb{R}^{n \times d_k}$. -/
def queryMatrix (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d_k) ℝ :=
  h * W.wQ

lemma queryMatrix_def (h : Matrix n (Fin d) ℝ) :
    W.queryMatrix h = h * W.wQ := by rfl

/-- Projected key matrix
$\mathbf{K}_i = \mathbf{h}\mathbf{W}_K^{(i)} \in \mathbb{R}^{n \times d_k}$. -/
def keyMatrix (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d_k) ℝ :=
  h * W.wK

lemma keyMatrix_def (h : Matrix n (Fin d) ℝ) :
    W.keyMatrix h = h * W.wK := by rfl

/-- Projected value matrix
$\mathbf{V}_i = \mathbf{h}\mathbf{W}_V^{(i)} \in \mathbb{R}^{n \times d_k}$. -/
def valueMatrix (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d_k) ℝ :=
  h * W.wV

lemma valueMatrix_def (h : Matrix n (Fin d) ℝ) :
    W.valueMatrix h = h * W.wV := by rfl

/-- Scaled dot-product score matrix $\frac{1}{\sqrt{d_k}}\mathbf{Q}_i \mathbf{K}_i^\top$. -/
noncomputable def scoreMatrix (h : Matrix n (Fin d) ℝ) : Matrix n n ℝ :=
  (1 / Real.sqrt (d_k : ℝ)) • (W.queryMatrix h * (W.keyMatrix h)ᵀ)

lemma scoreMatrix_def (h : Matrix n (Fin d) ℝ) :
    W.scoreMatrix h = (1 / Real.sqrt (d_k : ℝ)) • (W.queryMatrix h * (W.keyMatrix h)ᵀ) := by rfl

/-- Attention probability matrix
$\mathsf{softmax}(\mathbf{Q}_i \mathbf{K}_i^\top / \sqrt{d_k})$. -/
noncomputable def attentionMatrix [Fintype n] (h : Matrix n (Fin d) ℝ) : Matrix n n ℝ :=
  Matrix.rowSoftmax (W.scoreMatrix h)

lemma attentionMatrix_def [Fintype n] (h : Matrix n (Fin d) ℝ) :
    W.attentionMatrix h = Matrix.rowSoftmax (W.scoreMatrix h) := by rfl

/-- Single-head attention output
$\mathbf{O}_i = \mathsf{softmax}(\mathbf{Q}_i \mathbf{K}_i^\top / \sqrt{d_k})\mathbf{V}_i$
(Eq. 2). -/
noncomputable def headOutput [Fintype n] (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d_k) ℝ :=
  W.attentionMatrix h * W.valueMatrix h

lemma headOutput_def [Fintype n] (h : Matrix n (Fin d) ℝ) :
    W.headOutput h = W.attentionMatrix h * W.valueMatrix h := by rfl

lemma queryMatrix_submatrix (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    W.queryMatrix (h.submatrix π id) = (W.queryMatrix h).submatrix π id := by
  ext i r
  simp [queryMatrix_def, Matrix.mul_apply]

lemma keyMatrix_submatrix (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    W.keyMatrix (h.submatrix π id) = (W.keyMatrix h).submatrix π id := by
  ext i r
  simp [keyMatrix_def, Matrix.mul_apply]

lemma valueMatrix_submatrix (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    W.valueMatrix (h.submatrix π id) = (W.valueMatrix h).submatrix π id := by
  ext i r
  simp [valueMatrix_def, Matrix.mul_apply]

/-- Permuting rows of $\mathbf{h}$ permutes both rows and columns of the head score matrix. -/
theorem scoreMatrix_submatrix (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    W.scoreMatrix (h.submatrix π id) = (W.scoreMatrix h).submatrix π π := by
  ext i j
  simp only [scoreMatrix_def, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
    submatrix_apply, W.queryMatrix_submatrix, W.keyMatrix_submatrix, id_eq]

/-- Permuting rows of $\mathbf{h}$ permutes both rows and columns of the head attention matrix. -/
theorem attentionMatrix_submatrix [Fintype n] (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    W.attentionMatrix (h.submatrix π id) = (W.attentionMatrix h).submatrix π π := by
  rw [attentionMatrix_def, attentionMatrix_def, W.scoreMatrix_submatrix π h, rowSoftmax_submatrix]

/-- Single-head self-attention output $\mathbf{O}_i$ is permutation-equivariant in conductor
order. -/
theorem headOutput_submatrix [Fintype n] (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    W.headOutput (h.submatrix π id) = (W.headOutput h).submatrix π id := by
  ext i r
  simp only [headOutput_def, Matrix.mul_apply, submatrix_apply, id_eq,
    W.attentionMatrix_submatrix π h, W.valueMatrix_submatrix π h]
  exact Equiv.sum_comp π fun j ↦ W.attentionMatrix h (π i) j * W.valueMatrix h j r

end AttentionHeadWeights

/-- Multi-head self-attention parameter bundle with `M` heads of dimension `d_k` and output
projection matrix $\mathbf{W}_O \in \mathbb{R}^{(M d_k) \times d}$. -/
@[ext]
structure MHAWeights (M d d_k : ℕ) where
  /-- Per-head query, key, and value projection weights. -/
  heads : Fin M → AttentionHeadWeights d d_k
  /-- Output projection weight matrix $\mathbf{W}_O \in \mathbb{R}^{(M d_k) \times d}$. -/
  wO : Matrix (Fin (M * d_k)) (Fin d) ℝ

/-- Concatenate the `M` head outputs
$[\mathbf{O}_1, \dots, \mathbf{O}_M] \in \mathbb{R}^{n \times M d_k}$ via `finProdFinEquiv`. -/
noncomputable def concatHeads [Fintype n] {M d d_k : ℕ} (W : MHAWeights M d d_k)
    (h : Matrix n (Fin d) ℝ) : Matrix n (Fin (M * d_k)) ℝ :=
  Matrix.of fun i p ↦
    (W.heads (finProdFinEquiv.symm p).1).headOutput h i (finProdFinEquiv.symm p).2

lemma concatHeads_def [Fintype n] {M d d_k : ℕ} (W : MHAWeights M d d_k)
    (h : Matrix n (Fin d) ℝ) :
    concatHeads W h = Matrix.of fun i p ↦
      (W.heads (finProdFinEquiv.symm p).1).headOutput h i (finProdFinEquiv.symm p).2 := by rfl

/-- Multi-head self-attention output
$\mathsf{MHA}(\mathbf{h}) = [\mathbf{O}_1, \dots, \mathbf{O}_M]\mathbf{W}_O
\in \mathbb{R}^{n \times d}$ (Eq. 2). -/
noncomputable def multiHeadAttention [Fintype n] {M d d_k : ℕ} (W : MHAWeights M d d_k)
    (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d) ℝ :=
  concatHeads W h * W.wO

lemma multiHeadAttention_def [Fintype n] {M d d_k : ℕ} (W : MHAWeights M d d_k)
    (h : Matrix n (Fin d) ℝ) :
    multiHeadAttention W h = concatHeads W h * W.wO := by rfl

/-- `concatHeads` is permutation-equivariant in conductor order. -/
theorem concatHeads_submatrix [Fintype n] {M d d_k : ℕ} (W : MHAWeights M d d_k)
    (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    concatHeads W (h.submatrix π id) = (concatHeads W h).submatrix π id := by
  ext i p
  simp only [concatHeads_def, of_apply, submatrix_apply, id_eq,
    (W.heads (finProdFinEquiv.symm p).1).headOutput_submatrix π h]

/-- Multi-head self-attention $\mathsf{MHA}$ is permutation-equivariant in conductor order. -/
theorem multiHeadAttention_submatrix [Fintype n] {M d d_k : ℕ} (W : MHAWeights M d d_k)
    (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    multiHeadAttention W (h.submatrix π id) = (multiHeadAttention W h).submatrix π id := by
  ext i r
  simp only [multiHeadAttention_def, Matrix.mul_apply, submatrix_apply, id_eq,
    concatHeads_submatrix W π h]

private lemma headOutput_eq_selfAttention [Fintype n] {d d_k : ℕ}
    (W : AttentionHeadWeights d d_k) (h : Matrix n (Fin d) ℝ) (i : n) (k : Fin d_k) :
    W.headOutput h i k =
      Function.selfAttention W.wQ W.wK W.wV (1 / Real.sqrt (d_k : ℝ)) h i k := by
  rfl

/-- Exact identification of `multiHeadAttention` with the canonical multi-head self-attention
operator `Function.multiHeadAttention` from
`PaperLib.Analysis.Approximation.PermutationEquivariant`. -/
theorem multiHeadAttention_eq_function_multiHeadAttention [Fintype n] {M d d_k : ℕ}
    (W : MHAWeights M d d_k) (h : Matrix n (Fin d) ℝ) :
    multiHeadAttention W h =
      Function.multiHeadAttention
        (fun m ↦ (W.heads m).wQ)
        (fun m ↦ (W.heads m).wK)
        (fun m ↦ (W.heads m).wV)
        (fun m k r ↦ W.wO (finProdFinEquiv (m, k)) r)
        (fun _ ↦ 1 / Real.sqrt (d_k : ℝ))
        h := by
  ext i r
  rw [multiHeadAttention_def, Matrix.mul_apply]
  change ∑ p : Fin (M * d_k), concatHeads W h i p * W.wO p r =
    ∑ m : Fin M, ∑ k : Fin d_k,
      Function.selfAttention (W.heads m).wQ (W.heads m).wK (W.heads m).wV
        (1 / Real.sqrt (d_k : ℝ)) h i k * W.wO (finProdFinEquiv (m, k)) r
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [concatHeads_def, of_apply, Equiv.symm_apply_apply, headOutput_eq_selfAttention]

/-- Multi-head self-attention `multiHeadAttention` is permutation-equivariant in the sense of
`Function.IsPermEquivariant`. -/
theorem isPermEquivariant_multiHeadAttention [Fintype n] {M d d_k : ℕ}
    (W : MHAWeights M d d_k) :
    Function.IsPermEquivariant (multiHeadAttention (n := n) W) := by
  have heq : multiHeadAttention (n := n) W =
      Function.multiHeadAttention
        (fun m ↦ (W.heads m).wQ)
        (fun m ↦ (W.heads m).wK)
        (fun m ↦ (W.heads m).wV)
        (fun m k r ↦ W.wO (finProdFinEquiv (m, k)) r)
        (fun _ ↦ 1 / Real.sqrt (d_k : ℝ)) := by
    funext h
    exact multiHeadAttention_eq_function_multiHeadAttention W h
  rw [heq]
  exact Function.isPermEquivariant_multiHeadAttention _ _ _ _ _

end Attention

/-! ### 2. SwiGLU Feed-Forward Network and RMSNorm (Section 2.3, Eqs. 3–4) -/

section SwiGLUAndRMSNorm

variable {n : Type*}

/-- Weight matrices $(\mathbf{W}_{\text{up}}, \mathbf{W}_{\text{gate}}, \mathbf{W}_{\text{down}})$
of the SwiGLU position-wise feed-forward network (Eq. 3). -/
@[ext]
structure SwiGLUWeights (d d_ff : ℕ) where
  /-- Up-projection matrix $\mathbf{W}_{\text{up}} \in \mathbb{R}^{d \times d_{\text{ff}}}$. -/
  wUp : Matrix (Fin d) (Fin d_ff) ℝ
  /-- Gate-projection matrix $\mathbf{W}_{\text{gate}} \in \mathbb{R}^{d \times d_{\text{ff}}}$. -/
  wGate : Matrix (Fin d) (Fin d_ff) ℝ
  /-- Down-projection matrix $\mathbf{W}_{\text{down}} \in \mathbb{R}^{d \times d_{\text{ff}}}$. -/
  wDown : Matrix (Fin d) (Fin d_ff) ℝ

/-- Single-token SwiGLU feed-forward network evaluation on $\mathbf{x} \in \mathbb{R}^d$:
$$\mathsf{FFN}(\mathbf{x}) =
  \big[(\mathbf{x}\mathbf{W}_{\text{up}}) \otimes \sigma(\mathbf{x}\mathbf{W}_{\text{gate}})\big]
  \mathbf{W}_{\text{down}}^\top.$$ -/
noncomputable def swigluVec {d d_ff : ℕ} (W : SwiGLUWeights d d_ff) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun r ↦ ∑ k : Fin d_ff,
    ((x ᵥ* W.wUp) k * Real.silu ((x ᵥ* W.wGate) k)) * W.wDown r k

lemma swigluVec_def {d d_ff : ℕ} (W : SwiGLUWeights d d_ff) (x : Fin d → ℝ) :
    swigluVec W x = fun r ↦ ∑ k : Fin d_ff,
      ((x ᵥ* W.wUp) k * Real.silu ((x ᵥ* W.wGate) k)) * W.wDown r k := by rfl

/-- Position-wise SwiGLU feed-forward network applied row-by-row to
$\mathbf{h} \in \mathbb{R}^{n \times d}$ (Eq. 3). -/
noncomputable def swigluFFN {d d_ff : ℕ} (W : SwiGLUWeights d d_ff)
    (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d) ℝ :=
  Matrix.of fun i r ↦ swigluVec W (h i) r

lemma swigluFFN_def {d d_ff : ℕ} (W : SwiGLUWeights d d_ff) (h : Matrix n (Fin d) ℝ) :
    swigluFFN W h = Matrix.of fun i r ↦ swigluVec W (h i) r := by rfl

/-- SwiGLU FFN is permutation-equivariant in conductor order. -/
theorem swigluFFN_submatrix {d d_ff : ℕ} (W : SwiGLUWeights d d_ff)
    (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    swigluFFN W (h.submatrix π id) = (swigluFFN W h).submatrix π id := by
  ext i r
  simp [swigluFFN_def]
  rfl

/-- Learnable scale vector $\bm{\gamma} \in \mathbb{R}^d$ and stabilizer $\epsilon \in \mathbb{R}$
for Root-Mean-Square Normalization (Eq. 4). -/
@[ext]
structure RMSNormParams (d : ℕ) where
  /-- Coordinatewise gain parameter $\bm{\gamma} \in \mathbb{R}^d$. -/
  gamma : Fin d → ℝ
  /-- Numerical stability constant $\epsilon$. -/
  eps : ℝ

/-- Root-mean-square denominator $\sqrt{\frac{1}{d}\sum_{i=1}^d x_i^2 + \epsilon}$ in Eq. (4). -/
noncomputable def rmsDenominator {d : ℕ} (eps : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ) + eps)

lemma rmsDenominator_def {d : ℕ} (eps : ℝ) (x : Fin d → ℝ) :
    rmsDenominator eps x = Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ) + eps) := by rfl

/-- Exact identification of `rmsDenominator` with the canonical RMS vector norm
`Matrix.rmsVecNorm` from `PaperLib.Analysis.Matrix.InducedOperatorNorm`. -/
theorem rmsDenominator_eq_sqrt_rmsVecNorm_sq {d : ℕ} (eps : ℝ) (x : Fin d → ℝ) :
    rmsDenominator eps x = Real.sqrt (Matrix.rmsVecNorm x ^ 2 + eps) := by
  rw [rmsDenominator_def, Matrix.rmsVecNorm_sq, Fintype.card_fin]

/-- At $\epsilon = 0$, the RMSNorm denominator coincides with the canonical RMS vector norm
`Matrix.rmsVecNorm`. -/
theorem rmsDenominator_zero_eq_rmsVecNorm {d : ℕ} (x : Fin d → ℝ) :
    rmsDenominator 0 x = Matrix.rmsVecNorm x := by
  rw [rmsDenominator_eq_sqrt_rmsVecNorm_sq, add_zero, Real.sqrt_sq (Matrix.rmsVecNorm_nonneg x)]

/-- When $\epsilon > 0$, the RMSNorm denominator is strictly positive for every
$\mathbf{x} \in \mathbb{R}^d$. -/
theorem rmsDenominator_pos {d : ℕ} {eps : ℝ} (heps : 0 < eps) (x : Fin d → ℝ) :
    0 < rmsDenominator eps x := by
  rw [rmsDenominator_def]
  refine Real.sqrt_pos.mpr ?_
  have hsum : 0 ≤ (∑ i : Fin d, x i ^ 2) / (d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) (Nat.cast_nonneg d)
  linarith

/-- Single-vector RMSNorm evaluation (Eq. 4):
$$\mathsf{RMSNorm}(\mathbf{x})_j =
  \frac{x_j}{\sqrt{\frac{1}{d}\sum_{i=1}^d x_i^2 + \epsilon}} \cdot \gamma_j.$$ -/
noncomputable def rmsNormVec {d : ℕ} (P : RMSNormParams d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (x j / rmsDenominator P.eps x) * P.gamma j

lemma rmsNormVec_def {d : ℕ} (P : RMSNormParams d) (x : Fin d → ℝ) :
    rmsNormVec P x = fun j ↦ (x j / rmsDenominator P.eps x) * P.gamma j := by rfl

@[simp, grind =]
lemma rmsNormVec_apply {d : ℕ} (P : RMSNormParams d) (x : Fin d → ℝ) (j : Fin d) :
    rmsNormVec P x j = (x j / rmsDenominator P.eps x) * P.gamma j := by rfl

/-- For $\epsilon > 0$, the unscaled RMS-normalized vector has squared $\ell^2$ norm at most
$d$. -/
theorem sum_sq_div_rmsDenominator_le {d : ℕ} {eps : ℝ} (heps : 0 < eps) (x : Fin d → ℝ) :
    ∑ j : Fin d, (x j / rmsDenominator eps x) ^ 2 ≤ (d : ℝ) := by
  have hrad_pos : 0 < (∑ i : Fin d, x i ^ 2) / (d : ℝ) + eps := by
    have hsum : 0 ≤ (∑ i : Fin d, x i ^ 2) / (d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) (Nat.cast_nonneg d)
    linarith
  have hsq : ∀ j : Fin d, (x j / rmsDenominator eps x) ^ 2 =
      x j ^ 2 / ((∑ i : Fin d, x i ^ 2) / (d : ℝ) + eps) := fun j ↦ by
    rw [div_pow, rmsDenominator_def, Real.sq_sqrt hrad_pos.le]
  simp_rw [hsq, ← Finset.sum_div]
  rw [div_le_iff₀ hrad_pos]
  by_cases hd : d = 0
  · subst hd
    simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hmul : (d : ℝ) * ((∑ i : Fin d, x i ^ 2) / (d : ℝ)) = ∑ i : Fin d, x i ^ 2 :=
      mul_div_cancel₀ _ hd_pos.ne'
    have hle : ∑ i : Fin d, x i ^ 2 ≤ (d : ℝ) * ((∑ i : Fin d, x i ^ 2) / (d : ℝ) + eps) := by
      rw [mul_add, hmul]
      linarith [mul_pos hd_pos heps]
    linarith

/-- Positive scalar rescaling invariance of unregularized (`eps = 0`) RMSNorm: for any $c > 0$,
$\mathsf{RMSNorm}(\epsilon = 0)(c \mathbf{x}) = \mathsf{RMSNorm}(\epsilon = 0)(\mathbf{x})$. -/
theorem rmsNormVec_smul_zero_eps {d : ℕ} (gamma : Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (x : Fin d → ℝ) :
    rmsNormVec ⟨gamma, 0⟩ (c • x) = rmsNormVec ⟨gamma, 0⟩ x := by
  ext j
  simp only [rmsNormVec_apply, rmsDenominator_def, add_zero, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin d, (c * x i) ^ 2) / (d : ℝ) =
      c ^ 2 * ((∑ i : Fin d, x i ^ 2) / (d : ℝ)) := by
    have h1 : ∀ i : Fin d, (c * x i) ^ 2 = c ^ 2 * x i ^ 2 := fun i ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, mul_div_assoc]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- Row-wise RMSNorm applied to a hidden-state matrix $\mathbf{h} \in \mathbb{R}^{n \times d}$. -/
noncomputable def rmsNorm {d : ℕ} (P : RMSNormParams d) (h : Matrix n (Fin d) ℝ) :
    Matrix n (Fin d) ℝ :=
  Matrix.of fun i j ↦ rmsNormVec P (h i) j

lemma rmsNorm_def {d : ℕ} (P : RMSNormParams d) (h : Matrix n (Fin d) ℝ) :
    rmsNorm P h = Matrix.of fun i j ↦ rmsNormVec P (h i) j := by rfl

/-- Row-wise RMSNorm is permutation-equivariant in conductor order. -/
theorem rmsNorm_submatrix {d : ℕ} (P : RMSNormParams d)
    (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    rmsNorm P (h.submatrix π id) = (rmsNorm P h).submatrix π id := by
  ext i j
  simp only [rmsNorm_def, of_apply, submatrix_apply, id_eq]
  rfl

end SwiGLUAndRMSNorm

/-! ### 3. Pre-Norm Transformer Layer and Encoder Stack (Section 2.3, Fig. 1) -/

section TransformerEncoder

variable {n : Type*}

/-- Single pre-norm Transformer encoder layer (Fig. 1), consisting of an
RMSNorm + Multi-Head Self-Attention residual block followed by an RMSNorm + SwiGLU FFN residual
block. -/
@[ext]
structure TransformerLayer (M d d_k d_ff : ℕ) where
  /-- Pre-attention RMSNorm parameters. -/
  norm1 : RMSNormParams d
  /-- Multi-head self-attention parameters. -/
  mha : MHAWeights M d d_k
  /-- Pre-FFN RMSNorm parameters. -/
  norm2 : RMSNormParams d
  /-- SwiGLU feed-forward network parameters. -/
  ffn : SwiGLUWeights d d_ff

namespace TransformerLayer

variable {M d d_k d_ff : ℕ} (L : TransformerLayer M d d_k d_ff)

/-- First pre-norm residual sub-layer:
$\mathbf{u}^{(l)} =
  \mathbf{h}^{(l-1)} + \mathsf{MHA}(\mathsf{RMSNorm}_1(\mathbf{h}^{(l-1)}))$. -/
noncomputable def attnBlock [Fintype n] (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d) ℝ :=
  h + multiHeadAttention L.mha (rmsNorm L.norm1 h)

lemma attnBlock_def [Fintype n] (h : Matrix n (Fin d) ℝ) :
    L.attnBlock h = h + multiHeadAttention L.mha (rmsNorm L.norm1 h) := by rfl

/-- Full pre-norm Transformer layer evaluation $\mathbf{h}^{(l-1)} \mapsto \mathbf{h}^{(l)}$
(Fig. 1):
$$\mathbf{u}^{(l)} = \mathbf{h}^{(l-1)} + \mathsf{MHA}(\mathsf{RMSNorm}_1(\mathbf{h}^{(l-1)})),
  \quad
  \mathbf{h}^{(l)} = \mathbf{u}^{(l)} + \mathsf{FFN}(\mathsf{RMSNorm}_2(\mathbf{u}^{(l)})).$$ -/
noncomputable def eval [Fintype n] (h : Matrix n (Fin d) ℝ) : Matrix n (Fin d) ℝ :=
  let u := L.attnBlock h
  u + swigluFFN L.ffn (rmsNorm L.norm2 u)

lemma eval_def [Fintype n] (h : Matrix n (Fin d) ℝ) :
    L.eval h = L.attnBlock h + swigluFFN L.ffn (rmsNorm L.norm2 (L.attnBlock h)) := by rfl

/-- The attention residual block is permutation-equivariant in conductor order. -/
theorem attnBlock_submatrix [Fintype n] (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    L.attnBlock (h.submatrix π id) = (L.attnBlock h).submatrix π id := by
  rw [attnBlock_def, attnBlock_def, rmsNorm_submatrix, multiHeadAttention_submatrix]
  rfl

/-- Every pre-norm Transformer layer is permutation-equivariant in conductor order. -/
theorem eval_submatrix [Fintype n] (π : Equiv.Perm n) (h : Matrix n (Fin d) ℝ) :
    L.eval (h.submatrix π id) = (L.eval h).submatrix π id := by
  rw [eval_def, eval_def, L.attnBlock_submatrix π h, rmsNorm_submatrix, swigluFFN_submatrix]
  rfl

end TransformerLayer

/-- Evaluate an $L$-layer Transformer encoder stack sequentially from $\mathbf{h}^{(0)}$ to
$\mathbf{h}^{(L)}$. -/
noncomputable def transformerEncoder [Fintype n] {M d d_k d_ff : ℕ} :
    List (TransformerLayer M d d_k d_ff) → Matrix n (Fin d) ℝ → Matrix n (Fin d) ℝ
  | [], h => h
  | L :: rest, h => transformerEncoder rest (L.eval h)

@[simp, grind =]
lemma transformerEncoder_nil [Fintype n] {M d d_k d_ff : ℕ} (h : Matrix n (Fin d) ℝ) :
    transformerEncoder ([] : List (TransformerLayer M d d_k d_ff)) h = h := by rfl

@[simp, grind =]
lemma transformerEncoder_cons [Fintype n] {M d d_k d_ff : ℕ}
    (L : TransformerLayer M d d_k d_ff) (rest : List (TransformerLayer M d d_k d_ff))
    (h : Matrix n (Fin d) ℝ) :
    transformerEncoder (L :: rest) h = transformerEncoder rest (L.eval h) := by rfl

/-- The $L$-layer Transformer encoder stack without positional encoding is permutation-equivariant
in conductor order. -/
theorem transformerEncoder_submatrix [Fintype n] {M d d_k d_ff : ℕ}
    (layers : List (TransformerLayer M d d_k d_ff)) (π : Equiv.Perm n)
    (h : Matrix n (Fin d) ℝ) :
    transformerEncoder layers (h.submatrix π id) =
      (transformerEncoder layers h).submatrix π id := by
  induction layers generalizing h with
  | nil => rfl
  | cons L rest ih =>
    rw [transformerEncoder_cons, L.eval_submatrix π h, ih (L.eval h), transformerEncoder_cons]

end TransformerEncoder

end Papers.arxiv_2606_08161
