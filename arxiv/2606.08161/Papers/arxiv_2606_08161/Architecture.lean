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
public import Papers.arxiv_2606_08161.TransformerBlocks

/-!
# AttentionCap Model Architecture, Symmetric-Attention Output, and Permutation Equivariance

This module formalizes the physics-aligned AttentionCap capacitance-matrix learning architecture
(Section 3.1–3.4, Fig. 2 `\label{fig:overview}`, Eq. 8 `\label{eq:overall}`, Eq. 9
`\label{eq:input}`, Eq. 10, Eq. 11 `\label{eq:out}`, and Eq. 14) of *AttentionCap: Transformer
Based Capacitance Matrix Learning Toward Full-Chip Extraction* (`arXiv:2606.08161v1`):

1. **Input Coordinate and Multi-Process-Node Embeddings (Section 3.3–3.4, Eqs. 9 & 14)**:
   - Conductor coordinate embedding $\mathbf{h}^{(0)} = \bm{\mathcal{S}}\mathbf{W}_{\text{in}}$
     (`inputEmbed`, Eq. 9 `\label{eq:input}`) and multi-process-node embedding
     $\mathbf{h}^{(0)} = \bm{\mathcal{S}}\mathbf{W}_{\text{in}} + \mathsf{Embed}(\mathcal{T}_i)$
     (`multiNodeInputEmbed`, Eq. 14), injectivity in the node embedding vector and in any
     injective process-node embedding table (`multiNodeInputEmbed_injective`,
     `multiNodeInputEmbed_injective_of_table_injective`), and row-permutation equivariance.
2. **Symmetric-Attention Output Layer and Laplacian Enforcement (Section 3.3, Eq. 11)**:
   - Output Gram representation
     $\hat{\mathbf{G}} = \mathsf{RMSNorm}(\mathbf{h}^{(L)})\mathbf{W}_{\text{out}}$ (`outputGram`)
     and raw symmetric-attention capacitance prediction
     $\hat{\mathbf{C}} = \frac{1}{\sqrt{d}}\hat{\mathbf{G}}\hat{\mathbf{G}}^\top$
     (`rawCapFromGram`, Eq. 11 `\label{eq:out}`), equivalence to the score matrix of a symmetric
     attention head with tied weights $\mathbf{W}_Q = \mathbf{W}_K = \mathbf{W}_{\text{out}}$
     (`rawCapFromGram_outputGram_eq_scoreMatrix`), symmetry, and positive semi-definiteness.
   - Laplacian diagonal enforcement $\hat{C}_{ii} \leftarrow \sum_{j \ne i} \hat{C}_{ij}$
     (`enforceLaplacianDiag`, line 271), symmetry preservation, signless Laplacian structure, and
     positive semi-definiteness under non-negative off-diagonal couplings.
3. **End-to-End AttentionCap Model and Permutation Equivariance (Section 3.2–3.4, Eqs. 8 & 10)**:
   - Complete `AttentionCapModel` structure (`hiddenState`, `gramRepr`, `rawCapMatrix`,
     `predictCapMatrix`, `multiNodeGramRepr`, `multiNodePredictCapMatrix`).
   - Exact permutation equivariance
     $\mathcal{G}_{\mathcal{T}}(\pi \bm{\mathcal{S}}) =
       \pi \mathcal{G}_{\mathcal{T}}(\bm{\mathcal{S}})$
     (`AttentionCapModel.gramRepr_submatrix`, `AttentionCapModel.isPermEquivariant_gramRepr`,
     `AttentionCapModel.gramRepr_permMatrix_mul`,
     `AttentionCapModel.isPermEquivariant_multiNodeGramRepr`,
     `AttentionCapModel.multiNodeGramRepr_permMatrix_mul`) and induced 2D permutation conjugation
     equivariance
     $\hat{\mathbf{C}}(\mathbf{P}_\pi \bm{\mathcal{S}}) =
       \mathbf{P}_\pi \hat{\mathbf{C}}(\bm{\mathcal{S}}) \mathbf{P}_\pi^\top$
     (`AttentionCapModel.rawCapMatrix_permMatrix_mul`,
     `AttentionCapModel.predictCapMatrix_permMatrix_mul`,
     `AttentionCapModel.multiNodePredictCapMatrix_permMatrix_mul`).
4. **Intended-Domain Non-Vacuity Witnesses**:
   - Explicit non-degenerate 1-layer, 2-head `AttentionCapModel` evaluated on a 3-conductor
     layout whose Laplacian-enforced output is a strictly positive signless Laplacian capacitance
     matrix and positive semi-definite (`attentionCapModel_nonvacuity`), together with a
     multi-process-node non-vacuity witness (`sampleNodeEmbed`, `sampleNodeEmbedAlt`,
     `multiNodeAttentionCapModel_nonvacuity`).

## Main declarations

- `Papers.arxiv_2606_08161.inputEmbed`, `Papers.arxiv_2606_08161.multiNodeInputEmbed`,
  `Papers.arxiv_2606_08161.multiNodeInputEmbed_injective`,
  `Papers.arxiv_2606_08161.multiNodeInputEmbed_injective_of_table_injective`
- `Papers.arxiv_2606_08161.outputGram`, `Papers.arxiv_2606_08161.rawCapFromGram`,
  `Papers.arxiv_2606_08161.isSymm_rawCapFromGram`,
  `Papers.arxiv_2606_08161.posSemidef_rawCapFromGram`,
  `Papers.arxiv_2606_08161.rawCapFromGram_outputGram_eq_scoreMatrix`
- `Papers.arxiv_2606_08161.enforceLaplacianDiag`,
  `Papers.arxiv_2606_08161.isSymm_enforceLaplacianDiag`,
  `Papers.arxiv_2606_08161.isSignlessLaplacianMatrix_enforceLaplacianDiag`
- `Papers.arxiv_2606_08161.AttentionCapModel`,
  `Papers.arxiv_2606_08161.AttentionCapModel.gramRepr`,
  `Papers.arxiv_2606_08161.AttentionCapModel.rawCapMatrix`,
  `Papers.arxiv_2606_08161.AttentionCapModel.predictCapMatrix`,
  `Papers.arxiv_2606_08161.AttentionCapModel.gramRepr_submatrix`,
  `Papers.arxiv_2606_08161.AttentionCapModel.isPermEquivariant_gramRepr`,
  `Papers.arxiv_2606_08161.AttentionCapModel.gramRepr_permMatrix_mul`,
  `Papers.arxiv_2606_08161.AttentionCapModel.rawCapMatrix_permMatrix_mul`,
  `Papers.arxiv_2606_08161.AttentionCapModel.predictCapMatrix_permMatrix_mul`,
  `Papers.arxiv_2606_08161.AttentionCapModel.multiNodePredictCapMatrix_permMatrix_mul`,
  `Papers.arxiv_2606_08161.attentionCapModel_nonvacuity`,
  `Papers.arxiv_2606_08161.sampleNodeEmbed`,
  `Papers.arxiv_2606_08161.sampleNodeEmbedAlt`,
  `Papers.arxiv_2606_08161.multiNodeAttentionCapModel_nonvacuity`

## Source correspondence

- `\label{fig:overview}`, `\label{eq:out}`
  (`dac26_acm_v2_camera.tex`, lines 216–311): `inputEmbed`, `multiNodeInputEmbed`,
  `multiNodeInputEmbed_injective_of_table_injective`, `outputGram`, `rawCapFromGram`,
  `rawCapFromGram_outputGram_eq_scoreMatrix`, `enforceLaplacianDiag`, `AttentionCapModel`,
  `AttentionCapModel.gramRepr_submatrix`, `AttentionCapModel.gramRepr_permMatrix_mul`,
  `AttentionCapModel.predictCapMatrix_permMatrix_mul`,
  `AttentionCapModel.multiNodePredictCapMatrix_permMatrix_mul`,
  `multiNodeAttentionCapModel_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08161

open Matrix
open scoped Matrix

/-! ### 1. Permutation Matrix Conjugation Helper -/

section PermHelpers

variable {n m : Type*}

private lemma permMatrix_mul_eq_submatrix [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (X : Matrix n m ℝ) :
    π.permMatrix ℝ * X = X.submatrix π id := by
  ext i j
  rw [Matrix.mul_apply]
  exact congrFun (Matrix.permMatrix_mulVec (σ := π) (R := ℝ) (v := fun r ↦ X r j)) i

private lemma mul_permMatrix_transpose_eq_submatrix [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (A : Matrix m n ℝ) :
    A * (π.permMatrix ℝ)ᵀ = A.submatrix id π := by
  ext i j
  have htr : (A * (π.permMatrix ℝ)ᵀ) i j = ((π.permMatrix ℝ) * Aᵀ) j i := by
    rw [← transpose_apply (π.permMatrix ℝ * Aᵀ) i j, transpose_mul, transpose_transpose]
  rw [htr, permMatrix_mul_eq_submatrix]
  rfl

/-- Conjugation by a permutation matrix $\mathbf{P}_\pi \mathbf{A} \mathbf{P}_\pi^\top$ equals
simultaneous row-and-column reindexing `A.submatrix π π`. -/
lemma conj_permMatrix_eq_submatrix [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (A : Matrix n n ℝ) :
    π.permMatrix ℝ * A * (π.permMatrix ℝ)ᵀ = A.submatrix π π := by
  rw [permMatrix_mul_eq_submatrix, mul_permMatrix_transpose_eq_submatrix]
  rfl

end PermHelpers

/-! ### 2. AttentionCap Architecture, Output Layer, and Equivariance (Section 3.1–3.4) -/

section AttentionCap

variable {n : Type*}

/-- Position-wise linear input embedding $\mathbf{h}^{(0)} = \bm{\mathcal{S}}\mathbf{W}_{\text{in}}$
lifting 4D conductor coordinates $(x_i, y_i, w_i, h_i)$ to $\mathbb{R}^d$ (Eq. 9). -/
def inputEmbed {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ) (S : Matrix n (Fin 4) ℝ) :
    Matrix n (Fin d) ℝ :=
  S * wIn

lemma inputEmbed_def {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ) (S : Matrix n (Fin 4) ℝ) :
    inputEmbed wIn S = S * wIn := by rfl

/-- Multi-process-node input embedding
$\mathbf{h}^{(0)} = \bm{\mathcal{S}}\mathbf{W}_{\text{in}} + \mathsf{Embed}(\mathcal{T}_i)$
broadcasting a process-node embedding vector across all conductor rows (Eq. 14). -/
def multiNodeInputEmbed {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ) (nodeEmbed : Fin d → ℝ)
    (S : Matrix n (Fin 4) ℝ) : Matrix n (Fin d) ℝ :=
  Matrix.of fun i r ↦ (S * wIn) i r + nodeEmbed r

lemma multiNodeInputEmbed_def {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ) (nodeEmbed : Fin d → ℝ)
    (S : Matrix n (Fin 4) ℝ) :
    multiNodeInputEmbed wIn nodeEmbed S =
      Matrix.of fun i r ↦ (S * wIn) i r + nodeEmbed r := by rfl

@[simp]
lemma multiNodeInputEmbed_zero {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ)
    (S : Matrix n (Fin 4) ℝ) :
    multiNodeInputEmbed wIn 0 S = inputEmbed wIn S := by
  ext i r
  simp [multiNodeInputEmbed_def, inputEmbed_def]

/-- Distinct process-node embeddings
$\mathsf{Embed}(\mathcal{T}_1) \ne \mathsf{Embed}(\mathcal{T}_2)$ produce distinct initial hidden
states on every non-empty conductor layout $\bm{\mathcal{S}}$. -/
theorem multiNodeInputEmbed_injective [Nonempty n] {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ)
    (S : Matrix n (Fin 4) ℝ) :
    Function.Injective (fun nodeEmbed ↦ multiNodeInputEmbed wIn nodeEmbed S) := by
  intro e₁ e₂ h
  obtain ⟨i₀⟩ := ‹Nonempty n›
  ext r
  have hr := congrFun (congrFun h i₀) r
  simp only [multiNodeInputEmbed_def, of_apply] at hr
  linarith

/-- If a process-node embedding table $\mathcal{T} \mapsto \mathsf{Embed}(\mathcal{T})$ is
injective, then distinct process nodes induce distinct initial hidden states on every
non-empty conductor layout $\bm{\mathcal{S}}$ (Section 3.4, Eq. 14). -/
theorem multiNodeInputEmbed_injective_of_table_injective [Nonempty n] {d : ℕ} {τ : Type*}
    (wIn : Matrix (Fin 4) (Fin d) ℝ) (S : Matrix n (Fin 4) ℝ)
    {embed : τ → Fin d → ℝ} (hembed : Function.Injective embed) :
    Function.Injective (fun t : τ ↦ multiNodeInputEmbed wIn (embed t) S) :=
  (multiNodeInputEmbed_injective wIn S).comp hembed

theorem inputEmbed_submatrix {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ)
    (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    inputEmbed wIn (S.submatrix π id) = (inputEmbed wIn S).submatrix π id := by
  ext i r
  simp [inputEmbed_def, Matrix.mul_apply]

theorem multiNodeInputEmbed_submatrix {d : ℕ} (wIn : Matrix (Fin 4) (Fin d) ℝ)
    (nodeEmbed : Fin d → ℝ) (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    multiNodeInputEmbed wIn nodeEmbed (S.submatrix π id) =
      (multiNodeInputEmbed wIn nodeEmbed S).submatrix π id := by
  ext i r
  simp [multiNodeInputEmbed_def, Matrix.mul_apply]

/-- Output Gram representation layer
$\hat{\mathbf{G}} = \mathsf{RMSNorm}(\mathbf{h}^{(L)})\mathbf{W}_{\text{out}}$ (Eq. 11). -/
noncomputable def outputGram {d : ℕ} (outNorm : RMSNormParams d)
    (wOut : Matrix (Fin d) (Fin d) ℝ) (hL : Matrix n (Fin d) ℝ) : Matrix n (Fin d) ℝ :=
  rmsNorm outNorm hL * wOut

lemma outputGram_def {d : ℕ} (outNorm : RMSNormParams d)
    (wOut : Matrix (Fin d) (Fin d) ℝ) (hL : Matrix n (Fin d) ℝ) :
    outputGram outNorm wOut hL = rmsNorm outNorm hL * wOut := by rfl

theorem outputGram_submatrix {d : ℕ} (outNorm : RMSNormParams d)
    (wOut : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm n) (hL : Matrix n (Fin d) ℝ) :
    outputGram outNorm wOut (hL.submatrix π id) =
      (outputGram outNorm wOut hL).submatrix π id := by
  ext i r
  simp only [outputGram_def, rmsNorm_submatrix, Matrix.mul_apply, submatrix_apply, id_eq]

/-- Symmetric-attention raw capacitance prediction
$\hat{\mathbf{C}} = \frac{1}{\sqrt{d}}\hat{\mathbf{G}}\hat{\mathbf{G}}^\top$ from Gram matrix
$\hat{\mathbf{G}} \in \mathbb{R}^{n \times d}$ (Eq. 11). -/
noncomputable def rawCapFromGram {d : ℕ} (G : Matrix n (Fin d) ℝ) : Matrix n n ℝ :=
  (1 / Real.sqrt (d : ℝ)) • gramMatrix G

lemma rawCapFromGram_def {d : ℕ} (G : Matrix n (Fin d) ℝ) :
    rawCapFromGram G = (1 / Real.sqrt (d : ℝ)) • gramMatrix G := by rfl

@[simp, grind =]
lemma rawCapFromGram_apply {d : ℕ} (G : Matrix n (Fin d) ℝ) (i j : n) :
    rawCapFromGram G i j = (G i ⬝ᵥ G j) / Real.sqrt (d : ℝ) := by
  rw [rawCapFromGram_def, Matrix.smul_apply, gramMatrix_apply_eq_dotProduct, smul_eq_mul, one_div,
    inv_mul_eq_div]

/-- `rawCapFromGram G` is always symmetric. -/
theorem isSymm_rawCapFromGram {d : ℕ} (G : Matrix n (Fin d) ℝ) :
    (rawCapFromGram G).IsSymm := by
  ext i j
  simp [rawCapFromGram_apply, dotProduct_comm]

/-- `rawCapFromGram G` is always positive semi-definite. -/
theorem posSemidef_rawCapFromGram [Finite n] {d : ℕ} (G : Matrix n (Fin d) ℝ) :
    (rawCapFromGram G).PosSemidef := by
  cases nonempty_fintype n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_rawCapFromGram G)) fun x ↦ ?_
  rw [star_trivial, rawCapFromGram_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    (by simpa only [star_trivial] using (posSemidef_gramMatrix G).dotProduct_mulVec_nonneg x)

/-- Permuting rows of $\hat{\mathbf{G}}$ by $\pi$ permutes both rows and columns of
$\hat{\mathbf{C}} = \frac{1}{\sqrt{d}}\hat{\mathbf{G}}\hat{\mathbf{G}}^\top$ by $\pi$. -/
theorem rawCapFromGram_submatrix {d : ℕ} (π : Equiv.Perm n) (G : Matrix n (Fin d) ℝ) :
    rawCapFromGram (G.submatrix π id) = (rawCapFromGram G).submatrix π π := by
  ext i j
  simp only [rawCapFromGram_apply, submatrix_apply]
  rfl

/-- **Symmetric-Attention Equivalence** (Section 3.3, Eq. 11, line 270): the raw Gram output
$\hat{\mathbf{C}} = \frac{1}{\sqrt{d}}\hat{\mathbf{G}}\hat{\mathbf{G}}^\top$ with
$\hat{\mathbf{G}} = \mathsf{RMSNorm}(\mathbf{h}^{(L)})\mathbf{W}_{\text{out}}$ equals the
scaled dot-product score matrix of a symmetric attention head with tied query and key weights
$\mathbf{W}_Q = \mathbf{W}_K = \mathbf{W}_{\text{out}}$ applied to
$\mathsf{RMSNorm}(\mathbf{h}^{(L)})$. -/
theorem rawCapFromGram_outputGram_eq_scoreMatrix {d : ℕ} (outNorm : RMSNormParams d)
    (wOut wV : Matrix (Fin d) (Fin d) ℝ) (hL : Matrix n (Fin d) ℝ) :
    rawCapFromGram (outputGram outNorm wOut hL) =
      ({ wQ := wOut, wK := wOut, wV := wV } : AttentionHeadWeights d d).scoreMatrix
        (rmsNorm outNorm hL) := by
  ext i j
  simp only [rawCapFromGram_apply, outputGram_def, AttentionHeadWeights.scoreMatrix_def,
    AttentionHeadWeights.queryMatrix_def, AttentionHeadWeights.keyMatrix_def, Matrix.smul_apply,
    smul_eq_mul, one_div, inv_mul_eq_div, Matrix.mul_apply, transpose_apply, dotProduct]

/-- Laplacian diagonal enforcement (Section 3.3, line 271): replaces diagonal entries with the sum
of off-diagonal entries $\hat{C}_{ii} \leftarrow \sum_{j \ne i} \hat{C}_{ij}$ while preserving all
off-diagonal coupling predictions $\hat{C}_{ij}$ ($i \ne j$). -/
def enforceLaplacianDiag [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, C i k else C i j

lemma enforceLaplacianDiag_def [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) :
    enforceLaplacianDiag C =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, C i k else C i j := by rfl

@[simp, grind =]
lemma enforceLaplacianDiag_apply_diag [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) (i : n) :
    enforceLaplacianDiag C i i = ∑ k ∈ Finset.univ.erase i, C i k := by
  simp [enforceLaplacianDiag_def]

@[simp, grind =]
lemma enforceLaplacianDiag_apply_offDiag [Fintype n] [DecidableEq n] (C : Matrix n n ℝ)
    {i j : n} (hij : i ≠ j) :
    enforceLaplacianDiag C i j = C i j := by
  simp [enforceLaplacianDiag_def, hij]

/-- `enforceLaplacianDiag` preserves matrix symmetry. -/
theorem isSymm_enforceLaplacianDiag [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.IsSymm) : (enforceLaplacianDiag C).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    have hsymm : C j i = C i j := by
      simpa only [transpose_apply] using congrFun (congrFun hC i) j
    simp [enforceLaplacianDiag_def, hij, hji, hsymm]

/-- If $\mathbf{C}$ is symmetric and has non-negative off-diagonal entries, then
`enforceLaplacianDiag C` is a signless Laplacian capacitance matrix and hence positive
semi-definite. -/
theorem isSignlessLaplacianMatrix_enforceLaplacianDiag [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hSymm : C.IsSymm) (hOff : ∀ ⦃i j : n⦄, i ≠ j → 0 ≤ C i j) :
    IsSignlessLaplacianMatrix (enforceLaplacianDiag C) where
  offDiag_nonneg i j hij := by
    rw [enforceLaplacianDiag_apply_offDiag C hij]
    exact hOff hij
  isSymm := isSymm_enforceLaplacianDiag hSymm
  diag_eq_sum_offDiag i := by
    rw [enforceLaplacianDiag_apply_diag]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [enforceLaplacianDiag_apply_offDiag C (Finset.ne_of_mem_erase hj).symm]

/-- `enforceLaplacianDiag` commutes with simultaneous row-and-column permutations. -/
theorem enforceLaplacianDiag_submatrix [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (C : Matrix n n ℝ) :
    enforceLaplacianDiag (C.submatrix π π) = (enforceLaplacianDiag C).submatrix π π := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [enforceLaplacianDiag_def, of_apply, submatrix_apply, ↓reduceIte]
    have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ C (π i) (π k)) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ C (π i) k) (Finset.mem_univ (π i))
    have h3 : (∑ k : n, C (π i) (π k)) = ∑ k : n, C (π i) k :=
      Equiv.sum_comp π fun k ↦ C (π i) k
    linarith
  · have hπij : π i ≠ π j := fun h ↦ hij (π.injective h)
    simp [enforceLaplacianDiag_def, hij, hπij]

/-- Complete parameter specification of the AttentionCap model (Eq. 8 `\label{eq:overall}` and
Fig. 2 `\label{fig:overview}`). -/
@[ext]
structure AttentionCapModel (M d d_k d_ff : ℕ) where
  /-- Input coordinate projection matrix $\mathbf{W}_{\text{in}} \in \mathbb{R}^{4 \times d}$. -/
  wIn : Matrix (Fin 4) (Fin d) ℝ
  /-- Stack of $L$ pre-norm Transformer encoder layers. -/
  layers : List (TransformerLayer M d d_k d_ff)
  /-- Output pre-projection RMSNorm parameters. -/
  outNorm : RMSNormParams d
  /-- Output linear projection matrix $\mathbf{W}_{\text{out}} \in \mathbb{R}^{d \times d}$. -/
  wOut : Matrix (Fin d) (Fin d) ℝ

namespace AttentionCapModel

variable {M d d_k d_ff : ℕ} (model : AttentionCapModel M d d_k d_ff)

/-- Final Transformer hidden state
$\mathbf{h}^{(L)} = \mathsf{Transformer}(\mathsf{in}(\bm{\mathcal{S}}))$ (Eq. 8). -/
noncomputable def hiddenState [Fintype n] (S : Matrix n (Fin 4) ℝ) : Matrix n (Fin d) ℝ :=
  transformerEncoder model.layers (inputEmbed model.wIn S)

lemma hiddenState_def [Fintype n] (S : Matrix n (Fin 4) ℝ) :
    model.hiddenState S = transformerEncoder model.layers (inputEmbed model.wIn S) := by rfl

/-- Learned Gram representation mapping
$\mathcal{G}_{\mathcal{T}}(\bm{\mathcal{S}}) = \hat{\mathbf{G}}
= \mathsf{out}(\mathsf{Transformer}(\mathsf{in}(\bm{\mathcal{S}}))) \in \mathbb{R}^{n \times d}$
(Eqs. 7–8). -/
noncomputable def gramRepr [Fintype n] (S : Matrix n (Fin 4) ℝ) : Matrix n (Fin d) ℝ :=
  outputGram model.outNorm model.wOut (model.hiddenState S)

lemma gramRepr_def [Fintype n] (S : Matrix n (Fin 4) ℝ) :
    model.gramRepr S = outputGram model.outNorm model.wOut (model.hiddenState S) := by rfl

/-- Raw symmetric-attention capacitance prediction
$\hat{\mathbf{C}} = \frac{1}{\sqrt{d}}\hat{\mathbf{G}}\hat{\mathbf{G}}^\top
\in \mathbb{R}^{n \times n}$ (Eq. 11). -/
noncomputable def rawCapMatrix [Fintype n] (S : Matrix n (Fin 4) ℝ) : Matrix n n ℝ :=
  rawCapFromGram (model.gramRepr S)

lemma rawCapMatrix_def [Fintype n] (S : Matrix n (Fin 4) ℝ) :
    model.rawCapMatrix S = rawCapFromGram (model.gramRepr S) := by rfl

/-- Laplacian-enforced capacitance matrix prediction setting
$\hat{C}_{ii} = \sum_{j \ne i} \hat{C}_{ij}$ (Section 3.3, line 271). -/
noncomputable def predictCapMatrix [Fintype n] [DecidableEq n] (S : Matrix n (Fin 4) ℝ) :
    Matrix n n ℝ :=
  enforceLaplacianDiag (model.rawCapMatrix S)

lemma predictCapMatrix_def [Fintype n] [DecidableEq n] (S : Matrix n (Fin 4) ℝ) :
    model.predictCapMatrix S = enforceLaplacianDiag (model.rawCapMatrix S) := by rfl

/-- Multi-process-node Gram representation mapping with learnable node embedding
$\mathsf{Embed}(\mathcal{T}_i)$ (Eq. 14). -/
noncomputable def multiNodeGramRepr [Fintype n] (nodeEmbed : Fin d → ℝ)
    (S : Matrix n (Fin 4) ℝ) : Matrix n (Fin d) ℝ :=
  outputGram model.outNorm model.wOut
    (transformerEncoder model.layers (multiNodeInputEmbed model.wIn nodeEmbed S))

lemma multiNodeGramRepr_def [Fintype n] (nodeEmbed : Fin d → ℝ) (S : Matrix n (Fin 4) ℝ) :
    model.multiNodeGramRepr nodeEmbed S =
      outputGram model.outNorm model.wOut
        (transformerEncoder model.layers (multiNodeInputEmbed model.wIn nodeEmbed S)) := by rfl

/-- Multi-process-node Laplacian-enforced capacitance matrix prediction. -/
noncomputable def multiNodePredictCapMatrix [Fintype n] [DecidableEq n]
    (nodeEmbed : Fin d → ℝ) (S : Matrix n (Fin 4) ℝ) : Matrix n n ℝ :=
  enforceLaplacianDiag (rawCapFromGram (model.multiNodeGramRepr nodeEmbed S))

lemma multiNodePredictCapMatrix_def [Fintype n] [DecidableEq n]
    (nodeEmbed : Fin d → ℝ) (S : Matrix n (Fin 4) ℝ) :
    model.multiNodePredictCapMatrix nodeEmbed S =
      enforceLaplacianDiag (rawCapFromGram (model.multiNodeGramRepr nodeEmbed S)) := by rfl

/-- Every raw capacitance prediction `model.rawCapMatrix S` is symmetric and positive
semi-definite. -/
theorem posSemidef_rawCapMatrix [Fintype n] (S : Matrix n (Fin 4) ℝ) :
    (model.rawCapMatrix S).IsSymm ∧ (model.rawCapMatrix S).PosSemidef := by
  rw [rawCapMatrix_def]
  exact ⟨isSymm_rawCapFromGram (model.gramRepr S), posSemidef_rawCapFromGram (model.gramRepr S)⟩

/-- Every Laplacian-enforced capacitance prediction `model.predictCapMatrix S` is symmetric and
satisfies the signless Laplacian diagonal sum identity
$\hat{C}_{ii} = \sum_{j \ne i} \hat{C}_{ij}$. -/
theorem isSymm_and_diag_sum_predictCapMatrix [Fintype n] [DecidableEq n]
    (S : Matrix n (Fin 4) ℝ) :
    (model.predictCapMatrix S).IsSymm ∧
      ∀ i : n, model.predictCapMatrix S i i =
        ∑ j ∈ Finset.univ.erase i, model.predictCapMatrix S i j := by
  rw [predictCapMatrix_def, rawCapMatrix_def]
  refine ⟨isSymm_enforceLaplacianDiag (isSymm_rawCapFromGram (model.gramRepr S)), fun i ↦ ?_⟩
  rw [enforceLaplacianDiag_apply_diag]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [enforceLaplacianDiag_apply_offDiag _ (Finset.ne_of_mem_erase hj).symm]

/-- Every multi-process-node prediction `model.multiNodePredictCapMatrix nodeEmbed S` is symmetric
and satisfies the signless Laplacian diagonal sum identity
$\hat{C}_{ii} = \sum_{j \ne i} \hat{C}_{ij}$. -/
theorem isSymm_and_diag_sum_multiNodePredictCapMatrix [Fintype n] [DecidableEq n]
    (nodeEmbed : Fin d → ℝ) (S : Matrix n (Fin 4) ℝ) :
    (model.multiNodePredictCapMatrix nodeEmbed S).IsSymm ∧
      ∀ i : n, model.multiNodePredictCapMatrix nodeEmbed S i i =
        ∑ j ∈ Finset.univ.erase i, model.multiNodePredictCapMatrix nodeEmbed S i j := by
  rw [multiNodePredictCapMatrix_def]
  refine ⟨isSymm_enforceLaplacianDiag (isSymm_rawCapFromGram _), fun i ↦ ?_⟩
  rw [enforceLaplacianDiag_apply_diag]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [enforceLaplacianDiag_apply_offDiag _ (Finset.ne_of_mem_erase hj).symm]

/-- **Permutation Equivariance of AttentionCap Gram Representation** (Section 3.3, Eq. 10):
$\mathcal{G}_{\mathcal{T}}(\pi \bm{\mathcal{S}}) =
\pi \mathcal{G}_{\mathcal{T}}(\bm{\mathcal{S}})$ for every conductor permutation $\pi$. -/
theorem gramRepr_submatrix [Fintype n] (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    model.gramRepr (S.submatrix π id) = (model.gramRepr S).submatrix π id := by
  rw [gramRepr_def, gramRepr_def, hiddenState_def, hiddenState_def,
    inputEmbed_submatrix, transformerEncoder_submatrix, outputGram_submatrix]

/-- `model.gramRepr` satisfies canonical `Function.IsPermEquivariant` from
`PaperLib.Analysis.Approximation.PermutationEquivariant`. -/
theorem isPermEquivariant_gramRepr [Fintype n] :
    Function.IsPermEquivariant (model.gramRepr (n := n)) :=
  fun π S ↦ model.gramRepr_submatrix π S

/-- Matrix form of Eq. (10): left multiplication of the input cross-section $\bm{\mathcal{S}}$ by
any row-permutation matrix $\mathbf{P}_\pi$ left-multiplies the Gram representation
$\mathcal{G}_{\mathcal{T}}(\bm{\mathcal{S}})$ by $\mathbf{P}_\pi$. -/
theorem gramRepr_permMatrix_mul [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (S : Matrix n (Fin 4) ℝ) :
    model.gramRepr (π.permMatrix ℝ * S) = π.permMatrix ℝ * model.gramRepr S :=
  Function.isPermEquivariant_iff_permMatrix_mul.mp model.isPermEquivariant_gramRepr π S

/-- Multi-process-node Gram representation is also permutation-equivariant in conductor order. -/
theorem multiNodeGramRepr_submatrix [Fintype n] (nodeEmbed : Fin d → ℝ)
    (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    model.multiNodeGramRepr nodeEmbed (S.submatrix π id) =
      (model.multiNodeGramRepr nodeEmbed S).submatrix π id := by
  rw [multiNodeGramRepr_def, multiNodeGramRepr_def,
    multiNodeInputEmbed_submatrix, transformerEncoder_submatrix, outputGram_submatrix]

/-- `model.multiNodeGramRepr nodeEmbed` satisfies canonical `Function.IsPermEquivariant`. -/
theorem isPermEquivariant_multiNodeGramRepr [Fintype n] (nodeEmbed : Fin d → ℝ) :
    Function.IsPermEquivariant (model.multiNodeGramRepr (n := n) nodeEmbed) :=
  fun π S ↦ model.multiNodeGramRepr_submatrix nodeEmbed π S

/-- Matrix form of permutation equivariance for the multi-process-node Gram representation. -/
theorem multiNodeGramRepr_permMatrix_mul [Fintype n] [DecidableEq n] (nodeEmbed : Fin d → ℝ)
    (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    model.multiNodeGramRepr nodeEmbed (π.permMatrix ℝ * S) =
      π.permMatrix ℝ * model.multiNodeGramRepr nodeEmbed S :=
  Function.isPermEquivariant_iff_permMatrix_mul.mp
    (model.isPermEquivariant_multiNodeGramRepr nodeEmbed) π S

/-- Permuting input conductors by $\pi$ permutes both rows and columns of the raw
symmetric-attention capacitance matrix prediction by $\pi$. -/
theorem rawCapMatrix_submatrix [Fintype n] (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    model.rawCapMatrix (S.submatrix π id) = (model.rawCapMatrix S).submatrix π π := by
  rw [rawCapMatrix_def, rawCapMatrix_def, model.gramRepr_submatrix π S, rawCapFromGram_submatrix]

/-- Permutation-matrix conjugation equivariance of the raw symmetric-attention capacitance matrix:
$\hat{\mathbf{C}}_{\text{raw}}(\mathbf{P}_\pi \bm{\mathcal{S}}) =
  \mathbf{P}_\pi \hat{\mathbf{C}}_{\text{raw}}(\bm{\mathcal{S}}) \mathbf{P}_\pi^\top$. -/
theorem rawCapMatrix_permMatrix_mul [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (S : Matrix n (Fin 4) ℝ) :
    model.rawCapMatrix (π.permMatrix ℝ * S) =
      π.permMatrix ℝ * model.rawCapMatrix S * (π.permMatrix ℝ)ᵀ := by
  rw [permMatrix_mul_eq_submatrix, conj_permMatrix_eq_submatrix, model.rawCapMatrix_submatrix]

/-- Permuting input conductors by $\pi$ permutes both rows and columns of the Laplacian-enforced
capacitance matrix prediction by $\pi$. -/
theorem predictCapMatrix_submatrix [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (S : Matrix n (Fin 4) ℝ) :
    model.predictCapMatrix (S.submatrix π id) =
      (model.predictCapMatrix S).submatrix π π := by
  rw [predictCapMatrix_def, predictCapMatrix_def, model.rawCapMatrix_submatrix π S,
    enforceLaplacianDiag_submatrix]

/-- Permutation-matrix conjugation equivariance of the full Laplacian-enforced AttentionCap
capacitance matrix prediction:
$\hat{\mathbf{C}}(\mathbf{P}_\pi \bm{\mathcal{S}}) =
  \mathbf{P}_\pi \hat{\mathbf{C}}(\bm{\mathcal{S}}) \mathbf{P}_\pi^\top$. -/
theorem predictCapMatrix_permMatrix_mul [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (S : Matrix n (Fin 4) ℝ) :
    model.predictCapMatrix (π.permMatrix ℝ * S) =
      π.permMatrix ℝ * model.predictCapMatrix S * (π.permMatrix ℝ)ᵀ := by
  rw [permMatrix_mul_eq_submatrix, conj_permMatrix_eq_submatrix, model.predictCapMatrix_submatrix]

/-- Permuting input conductors by $\pi$ permutes both rows and columns of the multi-process-node
capacitance matrix prediction by $\pi$. -/
theorem multiNodePredictCapMatrix_submatrix [Fintype n] [DecidableEq n]
    (nodeEmbed : Fin d → ℝ) (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    model.multiNodePredictCapMatrix nodeEmbed (S.submatrix π id) =
      (model.multiNodePredictCapMatrix nodeEmbed S).submatrix π π := by
  rw [multiNodePredictCapMatrix_def, multiNodePredictCapMatrix_def,
    model.multiNodeGramRepr_submatrix nodeEmbed π S, rawCapFromGram_submatrix,
    enforceLaplacianDiag_submatrix]

/-- Permutation-matrix conjugation equivariance of the multi-process-node AttentionCap
capacitance matrix prediction. -/
theorem multiNodePredictCapMatrix_permMatrix_mul [Fintype n] [DecidableEq n]
    (nodeEmbed : Fin d → ℝ) (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    model.multiNodePredictCapMatrix nodeEmbed (π.permMatrix ℝ * S) =
      π.permMatrix ℝ * model.multiNodePredictCapMatrix nodeEmbed S * (π.permMatrix ℝ)ᵀ := by
  rw [permMatrix_mul_eq_submatrix, conj_permMatrix_eq_submatrix,
    model.multiNodePredictCapMatrix_submatrix]

end AttentionCapModel

end AttentionCap

/-! ### 3. Intended-Domain Non-Vacuity Witness for AttentionCapModel -/

section NonVacuity

private lemma pos_of_sum_pos {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : 0 < ∑ i : ι, f i :=
  Finset.sum_pos (fun i _ ↦ hf i) Finset.univ_nonempty

/-- Explicit non-degenerate 1-layer, 2-head AttentionCap model with positive weights and
$\epsilon = 1$ for intended-domain non-vacuity verification. -/
def sampleAttentionCapModel : AttentionCapModel 2 2 1 2 where
  wIn := Matrix.of fun _ _ ↦ 1
  layers := [{
    norm1 := ⟨fun _ ↦ 1, 1⟩
    mha := {
      heads := fun _ ↦ ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1⟩
      wO := Matrix.of fun _ _ ↦ 1
    }
    norm2 := ⟨fun _ ↦ 1, 1⟩
    ffn := ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1⟩
  }]
  outNorm := ⟨fun _ ↦ 1, 1⟩
  wOut := Matrix.of fun _ _ ↦ 1

/-- Explicit 3-conductor layout $\bm{\mathcal{S}} \in \mathbb{R}^{3 \times 4}$ with distinct
positive coordinates $(x_i, y_i, w_i, h_i)$. -/
def sampleThreeConductorLayout : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i c ↦ (i.1 + c.1 + 1 : ℝ)

private lemma sampleAttentionCapModel_pos_from_init {h0 : Matrix (Fin 3) (Fin 2) ℝ}
    (h_in : ∀ i r, 0 < h0 i r) :
    let G := outputGram sampleAttentionCapModel.outNorm sampleAttentionCapModel.wOut
      (transformerEncoder sampleAttentionCapModel.layers h0)
    let C := enforceLaplacianDiag (rawCapFromGram G)
    IsSignlessLaplacianMatrix C ∧ C.PosSemidef ∧ ∀ i : Fin 3, 0 < C i i := by
  intro G C
  have h_rms : ∀ {h : Matrix (Fin 3) (Fin 2) ℝ}, (∀ i r, 0 < h i r) →
      ∀ i r, 0 < rmsNorm ⟨fun _ ↦ 1, 1⟩ h i r := fun {h} hh i r ↦ by
    rw [rmsNorm_def, of_apply, rmsNormVec_apply]
    simpa using div_pos (hh i r) (rmsDenominator_pos zero_lt_one (h i))
  let L0 : TransformerLayer 2 2 1 2 := {
    norm1 := ⟨fun _ ↦ 1, 1⟩
    mha := {
      heads := fun _ ↦ ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1⟩
      wO := Matrix.of fun _ _ ↦ 1
    }
    norm2 := ⟨fun _ ↦ 1, 1⟩
    ffn := ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1⟩
  }
  have h_attn : ∀ i r, 0 < L0.attnBlock h0 i r := by
    intro i r
    rw [TransformerLayer.attnBlock_def, Matrix.add_apply]
    have hnorm := h_rms h_in
    have hmha : 0 < multiHeadAttention L0.mha (rmsNorm L0.norm1 h0) i r := by
      rw [multiHeadAttention_def, Matrix.mul_apply]
      refine pos_of_sum_pos fun p ↦ ?_
      have hwo : L0.mha.wO p r = 1 := rfl
      rw [hwo, mul_one, concatHeads_def, of_apply, AttentionHeadWeights.headOutput_def,
        Matrix.mul_apply]
      refine pos_of_sum_pos fun j ↦ ?_
      have hatt : 0 < (L0.mha.heads (finProdFinEquiv.symm p).1).attentionMatrix
          (rmsNorm L0.norm1 h0) i j := by
        rw [AttentionHeadWeights.attentionMatrix_def]
        exact Matrix.rowSoftmax_pos _ i j
      have hval : 0 < (L0.mha.heads (finProdFinEquiv.symm p).1).valueMatrix
          (rmsNorm L0.norm1 h0) j (finProdFinEquiv.symm p).2 := by
        rw [AttentionHeadWeights.valueMatrix_def, Matrix.mul_apply]
        exact pos_of_sum_pos fun k ↦ by simpa [L0] using hnorm j k
      exact mul_pos hatt hval
    exact add_pos (h_in i r) hmha
  have h_hid : ∀ i r, 0 < transformerEncoder sampleAttentionCapModel.layers h0 i r := by
    intro i r
    have heq : transformerEncoder sampleAttentionCapModel.layers h0 = L0.eval h0 := by
      change transformerEncoder [L0] h0 = L0.eval h0
      simp
    rw [heq, TransformerLayer.eval_def, Matrix.add_apply]
    have hnorm2 := h_rms h_attn
    have hffn : 0 < swigluFFN L0.ffn (rmsNorm L0.norm2 (L0.attnBlock h0)) i r := by
      rw [swigluFFN_def, of_apply, swigluVec_def]
      refine pos_of_sum_pos fun k ↦ ?_
      have hup : 0 < (rmsNorm L0.norm2 (L0.attnBlock h0) i ᵥ* L0.ffn.wUp) k := by
        rw [vecMul]
        exact pos_of_sum_pos fun j ↦ by simpa [L0] using hnorm2 i j
      have hgate : 0 < (rmsNorm L0.norm2 (L0.attnBlock h0) i ᵥ* L0.ffn.wGate) k := by
        rw [vecMul]
        exact pos_of_sum_pos fun j ↦ by simpa [L0] using hnorm2 i j
      have hsilu : 0 < Real.silu ((rmsNorm L0.norm2 (L0.attnBlock h0) i ᵥ* L0.ffn.wGate) k) :=
        Real.silu_pos_of_pos hgate
      have hdown : L0.ffn.wDown r k = 1 := rfl
      rw [hdown, mul_one]
      exact mul_pos hup hsilu
    exact add_pos (h_attn i r) hffn
  have h_gram : ∀ i r, 0 < G i r := fun i r ↦ by
    dsimp only [G]
    rw [outputGram_def, Matrix.mul_apply]
    exact pos_of_sum_pos fun k ↦ by simpa [sampleAttentionCapModel] using h_rms h_hid i k
  have h_raw : ∀ i j : Fin 3, 0 < rawCapFromGram G i j := fun i j ↦ by
    rw [rawCapFromGram_apply]
    refine div_pos ?_ (Real.sqrt_pos.mpr (by norm_num))
    exact pos_of_sum_pos fun r ↦ mul_pos (h_gram i r) (h_gram j r)
  have hSignless : IsSignlessLaplacianMatrix C :=
    isSignlessLaplacianMatrix_enforceLaplacianDiag (isSymm_rawCapFromGram G)
      (fun i j _ ↦ (h_raw i j).le)
  refine ⟨hSignless, hSignless.posSemidef, fun i ↦ ?_⟩
  dsimp only [C]
  rw [enforceLaplacianDiag_apply_diag]
  refine Finset.sum_pos (fun j _ ↦ h_raw i j) ?_
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- **End-to-End Intended-Domain Non-Vacuity**: `sampleAttentionCapModel` evaluated on
`sampleThreeConductorLayout` produces a strictly positive signless Laplacian capacitance matrix
that is positive semi-definite and strictly non-zero. -/
theorem attentionCapModel_nonvacuity :
    IsSignlessLaplacianMatrix
        (sampleAttentionCapModel.predictCapMatrix sampleThreeConductorLayout) ∧
      (sampleAttentionCapModel.predictCapMatrix sampleThreeConductorLayout).PosSemidef ∧
      ∀ i : Fin 3, 0 < sampleAttentionCapModel.predictCapMatrix sampleThreeConductorLayout i i := by
  have hS : ∀ i : Fin 3, ∀ c : Fin 4, 0 < sampleThreeConductorLayout i c := fun i c ↦ by
    simp only [sampleThreeConductorLayout, of_apply]
    positivity
  have h_in : ∀ i : Fin 3, ∀ r : Fin 2,
      0 < inputEmbed sampleAttentionCapModel.wIn sampleThreeConductorLayout i r := fun i r ↦ by
    rw [inputEmbed_def, Matrix.mul_apply]
    exact pos_of_sum_pos fun c ↦ by simpa [sampleAttentionCapModel] using hS i c
  simpa only [AttentionCapModel.predictCapMatrix_def, AttentionCapModel.rawCapMatrix_def,
    AttentionCapModel.gramRepr_def, AttentionCapModel.hiddenState_def] using
    sampleAttentionCapModel_pos_from_init h_in

/-- Sample process-node embedding vector $\mathsf{Embed}(\mathcal{T}_1) \in \mathbb{R}^2$
for multi-process-node non-vacuity verification (Section 3.4). -/
def sampleNodeEmbed : Fin 2 → ℝ := fun _ ↦ 1

/-- Distinct sample process-node embedding vector $\mathsf{Embed}(\mathcal{T}_2) \in \mathbb{R}^2$
for multi-process-node separation verification (Section 3.4). -/
def sampleNodeEmbedAlt : Fin 2 → ℝ := fun _ ↦ 2

/-- **Multi-Process-Node End-to-End Non-Vacuity** (Section 3.4): on `sampleThreeConductorLayout`,
`sampleAttentionCapModel.multiNodePredictCapMatrix sampleNodeEmbed` produces a strictly positive
signless Laplacian capacitance matrix that is positive semi-definite, while distinct process-node
embeddings `sampleNodeEmbed` and `sampleNodeEmbedAlt` induce distinct initial hidden states. -/
theorem multiNodeAttentionCapModel_nonvacuity :
    IsSignlessLaplacianMatrix
        (sampleAttentionCapModel.multiNodePredictCapMatrix
          sampleNodeEmbed sampleThreeConductorLayout) ∧
      (sampleAttentionCapModel.multiNodePredictCapMatrix
        sampleNodeEmbed sampleThreeConductorLayout).PosSemidef ∧
      (∀ i : Fin 3,
        0 < sampleAttentionCapModel.multiNodePredictCapMatrix
          sampleNodeEmbed sampleThreeConductorLayout i i) ∧
      multiNodeInputEmbed sampleAttentionCapModel.wIn sampleNodeEmbed
          sampleThreeConductorLayout ≠
        multiNodeInputEmbed sampleAttentionCapModel.wIn sampleNodeEmbedAlt
          sampleThreeConductorLayout := by
  have hS : ∀ i : Fin 3, ∀ c : Fin 4, 0 < sampleThreeConductorLayout i c := fun i c ↦ by
    simp only [sampleThreeConductorLayout, of_apply]
    positivity
  have h_in : ∀ i : Fin 3, ∀ r : Fin 2,
      0 < multiNodeInputEmbed sampleAttentionCapModel.wIn sampleNodeEmbed
        sampleThreeConductorLayout i r := fun i r ↦ by
    rw [multiNodeInputEmbed_def, of_apply, Matrix.mul_apply]
    refine add_pos (pos_of_sum_pos fun c ↦ by simpa [sampleAttentionCapModel] using hS i c) ?_
    simp [sampleNodeEmbed]
  obtain ⟨hSignless, hPsd, hDiag⟩ := sampleAttentionCapModel_pos_from_init h_in
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [AttentionCapModel.multiNodePredictCapMatrix_def,
      AttentionCapModel.multiNodeGramRepr_def] using hSignless
  · simpa only [AttentionCapModel.multiNodePredictCapMatrix_def,
      AttentionCapModel.multiNodeGramRepr_def] using hPsd
  · simpa only [AttentionCapModel.multiNodePredictCapMatrix_def,
      AttentionCapModel.multiNodeGramRepr_def] using hDiag
  · intro heq
    have hEmbed : sampleNodeEmbed = sampleNodeEmbedAlt :=
      multiNodeInputEmbed_injective sampleAttentionCapModel.wIn sampleThreeConductorLayout heq
    have h0 : sampleNodeEmbed 0 = sampleNodeEmbedAlt 0 := congrFun hEmbed 0
    simp only [sampleNodeEmbed, sampleNodeEmbedAlt] at h0
    norm_num at h0

end NonVacuity

end Papers.arxiv_2606_08161
