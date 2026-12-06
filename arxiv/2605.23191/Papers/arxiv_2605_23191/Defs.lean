module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Shangyu Zhang, Junwei Pan,
   Wentao Ning, Jin Chen, Gengsheng Xue, Chao Zhou, Shudong Huang, Haijie Gu, Menglin Yang,
   "Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in
   Recommendation", arXiv:2605.23191 (v1), https://arxiv.org/abs/2605.23191, DOI:
   https://doi.org/10.1145/3770855.3818049. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Matrix.StableRank
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Matrix.Order

/-!
# Core Definitions for RankMixer and RankElastor (`arXiv:2605.23191v1`)

This module defines the mathematical objects analyzed in *Expand More, Shrink Less: Shaping
Effective-Rank Dynamics for Dense Scaling in Recommendation* (`arXiv:2605.23191v1`) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, all encapsulated inside
`Papers.arxiv_2605_23191`.

## Main declarations

* Effective rank (`eq:norm-erank`): `effectiveRank`, `effectiveRank_def`,
  `effectiveRank_eq_stableRank`.
* Block-transpose & RankMixer token mixing (`sec:background:prelim`, `eq:rankmixer-mixing`):
  `blockTranspose`, `blockTransposeLinearEquiv`, `frobenius_norm_blockTranspose`,
  `commutationBlockMatrix`, `vec_transpose_blockTranspose`, `rankMixerTokenMix`.
* Parameterized block & full mixing (`Eq. (3)` / `eq:full-mixing`, `Theorem 3.1` /
  `thm:parameterized-block-mixing`, `Theorem C.1` / `thm:expressivity`): `blockPackEquiv`,
  `blockMixOperator`, `paramBlockMix`, `paramBlockMixLin`, `rankElastorFullMix`,
  `vec_transpose_rankElastorFullMix_pre`, `rowColVecEquiv`,
  `rankElastorFullMix_eq_layerNorm_paramBlockMix`, `reachableSet`, `realizableLinearMaps`,
  `vecBlock`, `blockSpan`.
* Feedforward networks & spectral conditions (`thm:ffn_failure`, `eq:geglu-ffn`,
  `thm:geglu_recovery`, `sec:method:complexity`): `standardFFN`, `gluFFN`, `IsPosHomog`,
  `directionalResponseRatio`, `HasResponseGap`, `HasSpectralConcentration`,
  `IsIIDMeanZeroVarSubgaussianMatrix`, parameter count formulas.

## Source correspondence

* `eq:norm-erank` (`sections/preliminaries.tex:20-23`): `effectiveRank`.
* `eq:rankmixer-mixing` (`sections/method.tex:23-26`): `commutationBlockMatrix`,
  `vec_transpose_blockTranspose`, `rankMixerTokenMix`.
* `eq:full-mixing` (`sections/method.tex:33-37`) & `thm:expressivity`
  (`sections/appendix.tex:380-393`): `paramBlockMix`, `rankElastorFullMix`, `reachableSet`,
  `realizableLinearMaps`, `blockSpan`.
* `thm:ffn_failure` (`sections/preliminaries.tex:180-210`, `sections/appendix.tex:201-215`):
  `standardFFN`, `IsPosHomog`, `directionalResponseRatio`, `HasResponseGap`,
  `HasSpectralConcentration`, `IsIIDMeanZeroVarSubgaussianMatrix`.
* `eq:geglu-ffn` & `sec:method:complexity` (`sections/method.tex:65-69,110-122`): `gluFFN`,
  `rankMixerTokenMixParams`, `fullMixParams`, `rankMixerFfnParams`, `gluFfnParams`.
-/

public section

namespace Papers.arxiv_2605_23191

open scoped Matrix Matrix.Norms.Frobenius Kronecker NNReal

/-! ### 1. Effective Rank (Stable Rank) -/

section EffectiveRank

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Norm-based effective rank (stable rank) `\mathrm{erank}(X) = \|X\|_F^2 / \|X\|_2^2`
(`eq:norm-erank`), defined via `Matrix.stableRank`. -/
@[nolint defsWithUnderscore]
noncomputable def effectiveRank [DecidableEq n] (X : Matrix m n ℝ) : ℝ :=
  Matrix.stableRank X

/-- Definitional formula for `effectiveRank` in terms of Frobenius and spectral norms. -/
theorem effectiveRank_def [DecidableEq n] (X : Matrix m n ℝ) :
    effectiveRank X = ‖X‖ ^ 2 / Matrix.spectralNorm X ^ 2 := by
  exact Matrix.stableRank_def X

/-- `effectiveRank` coincides with `Matrix.stableRank`. -/
@[simp, grind =]
theorem effectiveRank_eq_stableRank [DecidableEq n] (X : Matrix m n ℝ) :
    effectiveRank X = Matrix.stableRank X := by
  rfl

end EffectiveRank

/-! ### 2. Block-Transpose Operator and RankMixer Token Mixing -/

section BlockTranspose

variable {τ δ : Type*}

/-- Block-transpose operator `\mathcal{T}` on a matrix `X : Matrix τ (τ × δ) ℝ` viewed as a
`τ × τ` grid of row blocks `X_{ij} ∈ ℝ^{1 × δ}`: `(\mathcal{T}(X))_{ij} = X_{ji}`. -/
@[nolint defsWithUnderscore]
def blockTranspose (X : Matrix τ (τ × δ) ℝ) : Matrix τ (τ × δ) ℝ :=
  Matrix.of fun i jk ↦ X jk.1 (i, jk.2)

/-- Definitional expansion of `blockTranspose`. -/
theorem blockTranspose_def (X : Matrix τ (τ × δ) ℝ) :
    blockTranspose X = Matrix.of fun i jk ↦ X jk.1 (i, jk.2) := by
  rfl

/-- Entrywise evaluation of `blockTranspose`. -/
@[simp, grind =]
theorem blockTranspose_apply (X : Matrix τ (τ × δ) ℝ) (i : τ) (jk : τ × δ) :
    blockTranspose X i jk = X jk.1 (i, jk.2) := by
  rfl

/-- `blockTranspose` is an involution. -/
@[simp, grind =]
theorem blockTranspose_blockTranspose (X : Matrix τ (τ × δ) ℝ) :
    blockTranspose (blockTranspose X) = X := by
  ext i ⟨j, s⟩
  simp

/-- `blockTranspose` maps `0` to `0`. -/
@[simp]
theorem blockTranspose_zero : blockTranspose (0 : Matrix τ (τ × δ) ℝ) = 0 := by
  ext i ⟨j, s⟩
  simp

/-- `blockTranspose` commutes with negation. -/
@[simp]
theorem blockTranspose_neg (X : Matrix τ (τ × δ) ℝ) :
    blockTranspose (-X) = -blockTranspose X := by
  ext i ⟨j, s⟩
  simp

/-- `blockTranspose` preserves matrix addition. -/
@[simp]
theorem blockTranspose_add (X Y : Matrix τ (τ × δ) ℝ) :
    blockTranspose (X + Y) = blockTranspose X + blockTranspose Y := by
  ext i ⟨j, s⟩
  simp

/-- `blockTranspose` preserves real scalar multiplication. -/
@[simp]
theorem blockTranspose_smul (c : ℝ) (X : Matrix τ (τ × δ) ℝ) :
    blockTranspose (c • X) = c • blockTranspose X := by
  ext i ⟨j, s⟩
  simp

/-- `blockTranspose` bundled as an involutive `ℝ`-linear equivalence. -/
@[nolint defsWithUnderscore]
def blockTransposeLinearEquiv (τ δ : Type*) :
    Matrix τ (τ × δ) ℝ ≃ₗ[ℝ] Matrix τ (τ × δ) ℝ where
  toFun := blockTranspose
  invFun := blockTranspose
  map_add' := blockTranspose_add
  map_smul' := blockTranspose_smul
  left_inv := blockTranspose_blockTranspose
  right_inv := blockTranspose_blockTranspose

@[simp]
theorem blockTransposeLinearEquiv_apply (X : Matrix τ (τ × δ) ℝ) :
    blockTransposeLinearEquiv τ δ X = blockTranspose X := by
  rfl

@[simp]
theorem blockTransposeLinearEquiv_symm_apply (X : Matrix τ (τ × δ) ℝ) :
    (blockTransposeLinearEquiv τ δ).symm X = blockTranspose X := by
  rfl

/-- `blockTranspose` merely permutes matrix entries and therefore preserves the Frobenius norm. -/
@[simp]
theorem frobenius_norm_blockTranspose [Fintype τ] [Fintype δ] (X : Matrix τ (τ × δ) ℝ) :
    ‖blockTranspose X‖ = ‖X‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  rw [show (∑ i : τ, ∑ jk : τ × δ, ‖blockTranspose X i jk‖ ^ (2 : ℝ)) =
      ∑ i : τ, ∑ j : τ, ∑ s : δ, ‖X j (i, s)‖ ^ (2 : ℝ) by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp]
  rw [show (∑ i : τ, ∑ jk : τ × δ, ‖X i jk‖ ^ (2 : ℝ)) =
      ∑ i : τ, ∑ j : τ, ∑ s : δ, ‖X i (j, s)‖ ^ (2 : ℝ) by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]]
  rw [Finset.sum_comm]

/-- The Kronecker commutation matrix `P ⊗ I_δ` acting on row-major blocks `(τ × τ) × δ`
(`eq:rankmixer-mixing`). -/
@[nolint defsWithUnderscore]
def commutationBlockMatrix (τ δ : Type*) [DecidableEq τ] [DecidableEq δ] :
    Matrix ((τ × τ) × δ) ((τ × τ) × δ) ℝ :=
  Matrix.kroneckerComm ℝ τ τ ⊗ₖ (1 : Matrix δ δ ℝ)

/-- Definitional formula for `commutationBlockMatrix`. -/
theorem commutationBlockMatrix_def (τ δ : Type*) [DecidableEq τ] [DecidableEq δ] :
    commutationBlockMatrix τ δ = Matrix.kroneckerComm ℝ τ τ ⊗ₖ (1 : Matrix δ δ ℝ) := by
  rfl

/-- Entrywise characterization of `commutationBlockMatrix`. -/
@[simp, grind =]
theorem commutationBlockMatrix_apply (τ δ : Type*) [DecidableEq τ] [DecidableEq δ]
    (ij k : (τ × τ) × δ) :
    commutationBlockMatrix τ δ ij k =
      if ij.1.swap = k.1 ∧ ij.2 = k.2 then 1 else 0 := by
  rw [commutationBlockMatrix_def, Matrix.kronecker_apply, Matrix.kroneckerComm_apply,
    Matrix.one_apply]
  split_ifs <;> simp_all

/-- Row-major vectorization identity `eq:rankmixer-mixing`: block-transposition corresponds to
left multiplication of `\mathrm{vec}(X^\top)` by `P ⊗ I_δ` under `Equiv.prodAssoc`. -/
theorem vec_transpose_blockTranspose [Fintype τ] [Fintype δ] [DecidableEq τ] [DecidableEq δ]
    (X : Matrix τ (τ × δ) ℝ) (ijd : (τ × τ) × δ) :
    (blockTranspose X)ᵀ.vec (Equiv.prodAssoc τ τ δ ijd) =
      (commutationBlockMatrix τ δ *ᵥ (fun x ↦ Xᵀ.vec (Equiv.prodAssoc τ τ δ x))) ijd := by
  rcases ijd with ⟨⟨i, j⟩, s⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [commutationBlockMatrix_apply, Matrix.vec, blockTranspose_apply, Equiv.prodAssoc_apply,
    Matrix.transpose_apply, Prod.swap_prod_mk, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (by
    intro a _ ha
    simp [ha.symm]) (by intro hj; exact False.elim (hj (Finset.mem_univ j)))]
  rw [Finset.sum_eq_single i (by
    intro b _ hb
    simp [hb.symm]) (by intro hi; exact False.elim (hi (Finset.mem_univ i)))]
  rw [Finset.sum_eq_single s (by
    intro c _ hc
    simp [hc.symm]) (by intro hs; exact False.elim (hs (Finset.mem_univ s)))]
  simp

/-- RankMixer token-mixing layer (`eq:rankmixer-mixing`): adds `blockTranspose X` to `X` and applies
`NeuralNetwork.layerNorm` row-wise to each token embedding. -/
@[nolint defsWithUnderscore]
noncomputable def rankMixerTokenMix {T d : ℕ} (eps : ℝ) (γ β : Fin (T * d) → ℝ)
    (X : Matrix (Fin T) (Fin T × Fin d) ℝ) : Matrix (Fin T) (Fin T × Fin d) ℝ :=
  let M := X + blockTranspose X
  Matrix.of fun t js ↦
    NeuralNetwork.layerNorm eps γ β (fun k ↦ M t (finProdFinEquiv.symm k)) (finProdFinEquiv js)

/-- Definitional formula for `rankMixerTokenMix`. -/
theorem rankMixerTokenMix_def {T d : ℕ} (eps : ℝ) (γ β : Fin (T * d) → ℝ)
    (X : Matrix (Fin T) (Fin T × Fin d) ℝ) :
    rankMixerTokenMix eps γ β X =
      Matrix.of fun t js ↦
        NeuralNetwork.layerNorm eps γ β
          (fun k ↦ (X + blockTranspose X) t (finProdFinEquiv.symm k)) (finProdFinEquiv js) := by
  rfl

/-- Entrywise evaluation of `rankMixerTokenMix`. -/
@[simp, grind =]
theorem rankMixerTokenMix_apply {T d : ℕ} (eps : ℝ) (γ β : Fin (T * d) → ℝ)
    (X : Matrix (Fin T) (Fin T × Fin d) ℝ) (t : Fin T) (js : Fin T × Fin d) :
    rankMixerTokenMix eps γ β X t js =
      NeuralNetwork.layerNorm eps γ β
        (fun k ↦ (X + blockTranspose X) t (finProdFinEquiv.symm k)) (finProdFinEquiv js) := by
  rfl

/-- Vectorization equivalence linking `rankMixerTokenMix` to `(P ⊗ I) vec(Xᵀ) + vec(Xᵀ)`. -/
theorem rankMixerTokenMix_eq_commutation {T d : ℕ} (eps : ℝ) (γ β : Fin (T * d) → ℝ)
    (X : Matrix (Fin T) (Fin T × Fin d) ℝ) (t : Fin T) (js : Fin T × Fin d) :
    rankMixerTokenMix eps γ β X t js =
      NeuralNetwork.layerNorm eps γ β
        (fun k ↦
          let p := finProdFinEquiv.symm k
          (commutationBlockMatrix (Fin T) (Fin d) *ᵥ
            (fun x ↦ Xᵀ.vec (Equiv.prodAssoc (Fin T) (Fin T) (Fin d) x))) ((t, p.1), p.2) +
            Xᵀ.vec (t, p))
        (finProdFinEquiv js) := by
  simp only [rankMixerTokenMix_apply]
  congr 1
  ext k
  have h1 := vec_transpose_blockTranspose X
    ((t, (finProdFinEquiv.symm k).1), (finProdFinEquiv.symm k).2)
  rw [← h1]
  simp only [Matrix.add_apply, Equiv.prodAssoc_apply, Matrix.vec, Matrix.transpose_apply]
  rw [add_comm]

end BlockTranspose

/-! ### 3. Parameterized Block Mixing and Full Mixing -/

section ParameterizedMixing

/-- Canonical contiguous-block equivalence between `Fin K × Fin dStar` (for `K` blocks of size
`dStar`) and `Fin D × Fin T` (the index domain of `Matrix.vec` on `Matrix (Fin T) (Fin D) ℝ`). -/
@[nolint defsWithUnderscore]
def blockPackEquiv {K dStar T D : ℕ} (hN : K * dStar = T * D) :
    Fin K × Fin dStar ≃ Fin D × Fin T :=
  (finProdFinEquiv.trans (Fin.castOrderIso (hN.trans (Nat.mul_comm T D))).toEquiv).trans
    finProdFinEquiv.symm

/-- Entrywise evaluation of `blockPackEquiv`. -/
theorem blockPackEquiv_apply {K dStar T D : ℕ} (hN : K * dStar = T * D) (p : Fin K × Fin dStar) :
    blockPackEquiv hN p =
      finProdFinEquiv.symm (Fin.cast (hN.trans (Nat.mul_comm T D)) (finProdFinEquiv p)) := by
  rfl

/-- The block-Kronecker mixing operator `W ⊗ₖ I_{d*}` on `Fin K × Fin dStar`. -/
@[nolint defsWithUnderscore]
def blockMixOperator {K : ℕ} (dStar : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K × Fin dStar) (Fin K × Fin dStar) ℝ :=
  W ⊗ₖ (1 : Matrix (Fin dStar) (Fin dStar) ℝ)

/-- Definitional expansion of `blockMixOperator`. -/
theorem blockMixOperator_def {K : ℕ} (dStar : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) :
    blockMixOperator dStar W = W ⊗ₖ (1 : Matrix (Fin dStar) (Fin dStar) ℝ) := by
  rfl

@[simp, grind =]
theorem blockMixOperator_apply {K : ℕ} (dStar : ℕ) (W : Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin K × Fin dStar) :
    blockMixOperator dStar W i j = if i.2 = j.2 then W i.1 j.1 else 0 := by
  rw [blockMixOperator_def, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- Parameterized block-mixing map `\Phi_{d*}(X; W) = X + \mathrm{reshape}((W ⊗ I_{d*}) vec(X))`
(`thm:parameterized-block-mixing`). -/
@[nolint defsWithUnderscore]
noncomputable def paramBlockMix {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (W : Matrix (Fin K) (Fin K) ℝ) (X : Matrix (Fin T) (Fin D) ℝ) : Matrix (Fin T) (Fin D) ℝ :=
  let e := blockPackEquiv hN
  X + (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm
    ((blockMixOperator dStar W *ᵥ (X.vec ∘ e)) ∘ e.symm)

/-- Definitional expansion of `paramBlockMix`. -/
theorem paramBlockMix_def {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (W : Matrix (Fin K) (Fin K) ℝ) (X : Matrix (Fin T) (Fin D) ℝ) :
    paramBlockMix hN W X =
      X + (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm
        ((blockMixOperator dStar W *ᵥ (X.vec ∘ blockPackEquiv hN)) ∘
          (blockPackEquiv hN).symm) := by
  rfl

/-- Parameterized block-mixing as a linear map `Matrix (Fin T) (Fin D) ℝ →ₗ[ℝ] ...`. -/
@[nolint defsWithUnderscore]
noncomputable def paramBlockMixLin {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (W : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin T) (Fin D) ℝ →ₗ[ℝ] Matrix (Fin T) (Fin D) ℝ :=
  let e := blockPackEquiv hN
  LinearMap.id +
    ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm.toLinearMap ∘ₗ
      (LinearMap.funLeft ℝ ℝ e.symm) ∘ₗ
      (Matrix.mulVecLin (blockMixOperator dStar W)) ∘ₗ
      (LinearMap.funLeft ℝ ℝ e) ∘ₗ
      (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).toLinearMap)

@[simp]
theorem paramBlockMixLin_apply {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (W : Matrix (Fin K) (Fin K) ℝ) (X : Matrix (Fin T) (Fin D) ℝ) :
    paramBlockMixLin hN W X = paramBlockMix hN W X := by
  rw [paramBlockMix_def, paramBlockMixLin]
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply, Matrix.coe_vecLinearEquiv]
  rfl

/-- RankElastor parameterized full token-mixing layer (`Eq. (3)` / `eq:full-mixing`,
`sections/method.tex:33-37`), applying `(W + I)` to the row-major vectorization
`\mathrm{vec}(X^\top)` followed by per-token `NeuralNetwork.layerNorm`. -/
@[nolint defsWithUnderscore]
noncomputable def rankElastorFullMix {T D : ℕ} (eps : ℝ) (γ β : Fin D → ℝ)
    (W : Matrix (Fin (T * D)) (Fin (T * D)) ℝ) (X : Matrix (Fin T) (Fin D) ℝ) :
    Matrix (Fin T) (Fin D) ℝ :=
  let y : Fin (T * D) → ℝ := (W + 1) *ᵥ (fun k ↦ Xᵀ.vec (finProdFinEquiv.symm k))
  let M : Matrix (Fin T) (Fin D) ℝ := Matrix.of fun t d ↦ y (finProdFinEquiv (t, d))
  Matrix.of fun t d ↦ NeuralNetwork.layerNorm eps γ β (M t) d

/-- Definitional expansion of `rankElastorFullMix`. -/
theorem rankElastorFullMix_def {T D : ℕ} (eps : ℝ) (γ β : Fin D → ℝ)
    (W : Matrix (Fin (T * D)) (Fin (T * D)) ℝ) (X : Matrix (Fin T) (Fin D) ℝ) :
    rankElastorFullMix eps γ β W X =
      let y : Fin (T * D) → ℝ := (W + 1) *ᵥ (fun k ↦ Xᵀ.vec (finProdFinEquiv.symm k))
      let M : Matrix (Fin T) (Fin D) ℝ := Matrix.of fun t d ↦ y (finProdFinEquiv (t, d))
      Matrix.of fun t d ↦ NeuralNetwork.layerNorm eps γ β (M t) d := by
  rfl

/-- Entrywise evaluation of `rankElastorFullMix`. -/
@[simp, grind =]
theorem rankElastorFullMix_apply {T D : ℕ} (eps : ℝ) (γ β : Fin D → ℝ)
    (W : Matrix (Fin (T * D)) (Fin (T * D)) ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (t : Fin T) (d : Fin D) :
    rankElastorFullMix eps γ β W X t d =
      NeuralNetwork.layerNorm eps γ β
        (fun d' ↦ ((W + 1) *ᵥ (fun k ↦ Xᵀ.vec (finProdFinEquiv.symm k)))
          (finProdFinEquiv (t, d')))
        d := by
  rfl

/-- Row-major vectorization identity for the pre-LayerNorm matrix `M` of `Eq. (3)`
(`eq:full-mixing`, `sections/method.tex:33-37`):
`\mathrm{vec}(M^\top) = (W + I)\,\mathrm{vec}(X^\top)`. -/
theorem vec_transpose_rankElastorFullMix_pre {T D : ℕ}
    (W : Matrix (Fin (T * D)) (Fin (T * D)) ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (k : Fin (T * D)) :
    let y : Fin (T * D) → ℝ := (W + 1) *ᵥ (fun i ↦ Xᵀ.vec (finProdFinEquiv.symm i))
    let M : Matrix (Fin T) (Fin D) ℝ := Matrix.of fun t d ↦ y (finProdFinEquiv (t, d))
    Mᵀ.vec (finProdFinEquiv.symm k) = y k := by
  dsimp only [Matrix.vec, Matrix.transpose_apply, Matrix.of_apply]
  rw [Equiv.apply_symm_apply]

/-- Canonical permutation equivalence on `Fin (T * D)` relating row-major (`\mathrm{vec}(X^\top)`)
and column-major (`\mathrm{vec}(X)`) coordinate orderings. -/
@[nolint defsWithUnderscore]
def rowColVecEquiv (T D : ℕ) : Fin (T * D) ≃ Fin (T * D) :=
  (finProdFinEquiv (m := T) (n := D)).symm.trans
    ((Equiv.prodComm (Fin T) (Fin D)).trans
      (finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm D T)).toEquiv))

private theorem blockPackEquiv_rowColVecEquiv {T D : ℕ} (k : Fin (T * D)) :
    blockPackEquiv (mul_one (T * D)) (rowColVecEquiv T D k, 0) =
      (finProdFinEquiv.symm k).swap := by
  apply finProdFinEquiv.injective
  rw [blockPackEquiv_apply, Equiv.apply_symm_apply]
  ext
  simp [rowColVecEquiv, finProdFinEquiv]

/-- Equivalence between row-major `rankElastorFullMix` (`Eq. (3)`) and column-major
`paramBlockMix` (`d* = 1`, `Theorem 3.1`) under permutation conjugation of `W`. -/
theorem rankElastorFullMix_eq_layerNorm_paramBlockMix {T D : ℕ} (eps : ℝ) (γ β : Fin D → ℝ)
    (W : Matrix (Fin (T * D)) (Fin (T * D)) ℝ) (X : Matrix (Fin T) (Fin D) ℝ) :
    let e := rowColVecEquiv T D
    let M := paramBlockMix (mul_one (T * D)) (Matrix.reindex e e W) X
    rankElastorFullMix eps γ β W X =
      Matrix.of fun t d ↦ NeuralNetwork.layerNorm eps γ β (M t) d := by
  intro e M
  ext t d
  rw [rankElastorFullMix_apply]
  dsimp only [Matrix.of_apply]
  congr 1
  ext d'
  have hM : M t d' =
      ((W + 1) *ᵥ (fun k ↦ Xᵀ.vec (finProdFinEquiv.symm k))) (finProdFinEquiv (t, d')) := by
    let p : Fin (T * D) := finProdFinEquiv (t, d')
    have hp : blockPackEquiv (mul_one (T * D)) (e p, 0) = (d', t) := by
      rw [blockPackEquiv_rowColVecEquiv]
      simp [p]
    have hvec : M.vec (d', t) = M t d' := rfl
    rw [← hvec, ← hp]
    dsimp only [M, paramBlockMix]
    rw [Matrix.vec_add, Pi.add_apply]
    have hre := congrArg (fun f ↦ f (blockPackEquiv (mul_one (T * D)) (e p, 0)))
      ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).apply_symm_apply
        ((blockMixOperator 1 (Matrix.reindex e e W) *ᵥ
          (X.vec ∘ blockPackEquiv (mul_one (T * D)))) ∘
          (blockPackEquiv (mul_one (T * D))).symm))
    simp only [Matrix.coe_vecLinearEquiv] at hre
    rw [hre, Function.comp_apply, Equiv.symm_apply_apply]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    have hres : X.vec (blockPackEquiv (mul_one (T * D)) (e p, 0)) =
        Xᵀ.vec (finProdFinEquiv.symm p) := by
      rw [hp]; simp [p, Matrix.vec]
    rw [hres, add_comm]
    congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      blockMixOperator_apply, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Function.comp_apply]
    rw [Matrix.mulVec, dotProduct]
    refine (Equiv.sum_comp e (fun x ↦ W p (e.symm x) *
      X.vec (blockPackEquiv (mul_one (T * D)) (x, 0)))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Equiv.symm_apply_apply, blockPackEquiv_rowColVecEquiv]
    simp [p, Matrix.vec]
  exact hM.symm

/-- Reachable output set `\mathcal{R}_{d*}(X)` (`thm:expressivity`). -/
@[nolint defsWithUnderscore]
def reachableSet {T D K dStar : ℕ} (hN : K * dStar = T * D) (X : Matrix (Fin T) (Fin D) ℝ) :
    Set (Matrix (Fin T) (Fin D) ℝ) :=
  {C | ∃ W : Matrix (Fin K) (Fin K) ℝ, paramBlockMix hN W X = C}

@[simp]
theorem mem_reachableSet_iff {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (X C : Matrix (Fin T) (Fin D) ℝ) :
    C ∈ reachableSet hN X ↔ ∃ W : Matrix (Fin K) (Fin K) ℝ, paramBlockMix hN W X = C := by
  rfl

/-- Set of linear transformations on `Matrix (Fin T) (Fin D) ℝ` realizable by `\Phi_{d*}`. -/
@[nolint defsWithUnderscore]
def realizableLinearMaps (T D K dStar : ℕ) (hN : K * dStar = T * D) :
    Set (Matrix (Fin T) (Fin D) ℝ →ₗ[ℝ] Matrix (Fin T) (Fin D) ℝ) :=
  {L | ∃ W : Matrix (Fin K) (Fin K) ℝ, paramBlockMixLin hN W = L}

@[simp]
theorem mem_realizableLinearMaps_iff (T D K dStar : ℕ) (hN : K * dStar = T * D)
    (L : Matrix (Fin T) (Fin D) ℝ →ₗ[ℝ] Matrix (Fin T) (Fin D) ℝ) :
    L ∈ realizableLinearMaps T D K dStar hN ↔
      ∃ W : Matrix (Fin K) (Fin K) ℝ, paramBlockMixLin hN W = L := by
  rfl

/-- The `k`-th contiguous block `\mathbf{b}_k ∈ ℝ^{d*}` of `\mathrm{vec}(X)`. -/
@[nolint defsWithUnderscore]
def vecBlock {T D K dStar : ℕ} (hN : K * dStar = T * D) (X : Matrix (Fin T) (Fin D) ℝ)
    (k : Fin K) : Fin dStar → ℝ :=
  fun s ↦ X.vec (blockPackEquiv hN (k, s))

/-- Definitional formula for `vecBlock`. -/
theorem vecBlock_def {T D K dStar : ℕ} (hN : K * dStar = T * D) (X : Matrix (Fin T) (Fin D) ℝ)
    (k : Fin K) :
    vecBlock hN X k = fun s ↦ X.vec (blockPackEquiv hN (k, s)) := by
  rfl

@[simp, grind =]
theorem vecBlock_apply {T D K dStar : ℕ} (hN : K * dStar = T * D) (X : Matrix (Fin T) (Fin D) ℝ)
    (k : Fin K) (s : Fin dStar) :
    vecBlock hN X k s = X.vec (blockPackEquiv hN (k, s)) := by
  rfl

theorem vecBlock_add {T D K dStar : ℕ} (hN : K * dStar = T * D) (X Y : Matrix (Fin T) (Fin D) ℝ)
    (k : Fin K) :
    vecBlock hN (X + Y) k = vecBlock hN X k + vecBlock hN Y k := by
  ext s
  simp

theorem vecBlock_sub {T D K dStar : ℕ} (hN : K * dStar = T * D) (X Y : Matrix (Fin T) (Fin D) ℝ)
    (k : Fin K) :
    vecBlock hN (X - Y) k = vecBlock hN X k - vecBlock hN Y k := by
  ext s
  simp

/-- The block subspace `V_{\mathrm{blocks}} = \mathrm{span}\{\mathbf{b}_1, \dots, \mathbf{b}_K\}`
in `ℝ^{d*}` (`thm:expressivity`). -/
@[nolint defsWithUnderscore]
def blockSpan {T D K dStar : ℕ} (hN : K * dStar = T * D) (X : Matrix (Fin T) (Fin D) ℝ) :
    Submodule ℝ (Fin dStar → ℝ) :=
  Submodule.span ℝ (Set.range (vecBlock hN X))

/-- Definitional characterization of `blockSpan`. -/
theorem blockSpan_def {T D K dStar : ℕ} (hN : K * dStar = T * D) (X : Matrix (Fin T) (Fin D) ℝ) :
    blockSpan hN X = Submodule.span ℝ (Set.range (vecBlock hN X)) := by
  rfl

theorem vecBlock_mem_blockSpan {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (X : Matrix (Fin T) (Fin D) ℝ) (k : Fin K) :
    vecBlock hN X k ∈ blockSpan hN X := by
  rw [blockSpan_def]
  exact Submodule.subset_span ⟨k, rfl⟩

/-- Block perturbation identity (`appendix.tex:401`): the `k`-th block of `\Phi_{d*}(X; W) - X`
equals `∑ j, W k j • \mathbf{b}_j`. -/
theorem vecBlock_paramBlockMix_sub {T D K dStar : ℕ} (hN : K * dStar = T * D)
    (W : Matrix (Fin K) (Fin K) ℝ) (X : Matrix (Fin T) (Fin D) ℝ) (k : Fin K) :
    vecBlock hN (paramBlockMix hN W X - X) k = ∑ j : Fin K, W k j • vecBlock hN X j := by
  ext s
  simp only [vecBlock_apply, paramBlockMix_def, add_sub_cancel_left]
  set v : Fin D × Fin T → ℝ :=
    (blockMixOperator dStar W *ᵥ (X.vec ∘ blockPackEquiv hN)) ∘ (blockPackEquiv hN).symm
  have hre : ((Matrix.vecLinearEquiv ℝ (Fin T) (Fin D)).symm v).vec (blockPackEquiv hN (k, s)) =
      v (blockPackEquiv hN (k, s)) := by
    have hv := congrArg (fun f ↦ f (blockPackEquiv hN (k, s)))
      (Matrix.vecLinearEquiv ℝ (Fin T) (Fin D) |>.apply_symm_apply v)
    simp only [Matrix.vecLinearEquiv_apply] at hv
    exact hv
  rw [hre]
  simp only [v, Function.comp_apply, Equiv.symm_apply_apply]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [blockMixOperator_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp [Function.comp_apply]
  · intro t _ hts
    simp [hts.symm]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

end ParameterizedMixing

/-! ### 4. Standard FFNs, GLU-Improved P-FFNs, and Spectral Conditions -/

section FeedforwardAndProb

/-- Per-row standard feedforward network `\mathcal{F}(X) = \phi(X A) B` (`thm:ffn_failure`). -/
@[nolint defsWithUnderscore]
def standardFFN {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) : Matrix (Fin T) (Fin D) ℝ :=
  (X * A).map φ * B

/-- Definitional expansion of `standardFFN`. -/
theorem standardFFN_def {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    standardFFN φ X A B = (X * A).map φ * B := by
  rfl

/-- Entrywise evaluation of `standardFFN`. -/
@[simp, grind =]
theorem standardFFN_apply {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) (t : Fin T) (d : Fin D) :
    standardFFN φ X A B t d = ∑ j : Fin m, φ (∑ r : Fin D, X t r * A r j) * B j d := by
  simp [standardFFN_def, Matrix.mul_apply]

/-- Per-row GLU-improved P-FFN with residual `\mathcal{G}(X) = (\phi(XA) \odot (XC)) B + X W_r`
(`eq:geglu-ffn`, `thm:geglu_recovery`). -/
@[nolint defsWithUnderscore]
def gluFFN {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A C : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (Wr : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin T) (Fin D) ℝ :=
  ((X * A).map φ ⊙ (X * C)) * B + X * Wr

/-- Definitional expansion of `gluFFN`. -/
theorem gluFFN_def {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A C : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (Wr : Matrix (Fin D) (Fin D) ℝ) :
    gluFFN φ X A C B Wr = ((X * A).map φ ⊙ (X * C)) * B + X * Wr := by
  rfl

/-- Entrywise evaluation of `gluFFN`. -/
@[simp, grind =]
theorem gluFFN_apply {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A C : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (Wr : Matrix (Fin D) (Fin D) ℝ) (t : Fin T) (d : Fin D) :
    gluFFN φ X A C B Wr t d =
      (∑ j : Fin m, φ (∑ r : Fin D, X t r * A r j) * (∑ r : Fin D, X t r * C r j) * B j d) +
        ∑ r : Fin D, X t r * Wr r d := by
  simp [gluFFN_def, Matrix.mul_apply, Matrix.hadamard_apply]

/-- Positive homogeneity of degree `1`: `\phi(c x) = c \phi(x)` for all `c ≥ 0` and `x : ℝ`. -/
@[nolint defsWithUnderscore]
def IsPosHomog (φ : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ x : ℝ, φ (c * x) = c * φ x

theorem isPosHomog_def (φ : ℝ → ℝ) :
    IsPosHomog φ ↔ ∀ c : ℝ, 0 ≤ c → ∀ x : ℝ, φ (c * x) = c * φ x := by
  rfl

theorem isPosHomog_map_zero {φ : ℝ → ℝ} (hφ : IsPosHomog φ) : φ 0 = 0 := by
  rw [isPosHomog_def] at hφ
  simpa using hφ 0 le_rfl 0

theorem isPosHomog_relu : IsPosHomog Real.relu := by
  rw [isPosHomog_def]
  intro c hc x
  exact Real.relu_smul_of_nonneg hc x

theorem isPosHomog_leakyRelu (α : ℝ) : IsPosHomog (Real.leakyRelu α) := by
  rw [isPosHomog_def]
  intro c hc x
  rw [Real.leakyRelu_def, Real.leakyRelu_def, mul_max_of_nonneg _ _ hc]
  ring_nf

/-- Directional response ratio `\rho(u) = \mathbb{E}[\phi(\langle u, h\rangle)^2] /
\mathbb{E}[\langle u, h\rangle^2]` (`appendix.tex:207-209`). -/
@[nolint defsWithUnderscore]
noncomputable def directionalResponseRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {m : ℕ} (φ : ℝ → ℝ) (h : Ω → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∫ ω, (φ (∑ i : Fin m, u i * h ω i)) ^ 2 ∂μ) /
    (∫ ω, (∑ i : Fin m, u i * h ω i) ^ 2 ∂μ)

/-- Definitional expansion of `directionalResponseRatio`. -/
theorem directionalResponseRatio_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {m : ℕ} (φ : ℝ → ℝ) (h : Ω → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin m)) :
    directionalResponseRatio μ φ h u =
      (∫ ω, (φ (∑ i : Fin m, u i * h ω i)) ^ 2 ∂μ) /
        (∫ ω, (∑ i : Fin m, u i * h ω i) ^ 2 ∂μ) := by
  rfl

/-- Response-Gap condition (`appendix.tex:210-214`): there exist nonempty disjoint sets of unit
vectors `\mathcal{U}_{\mathrm{top}}` and `\mathcal{U}_{\mathrm{low}}` with positive directional
second moment and constants `0 ≤ c_{\mathrm{low}} < c_{\mathrm{top}}` separating `\rho(u)`. -/
@[nolint defsWithUnderscore]
def HasResponseGap {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {m : ℕ} (φ : ℝ → ℝ) (h : Ω → (Fin m → ℝ)) : Prop :=
  ∃ Utop Ulow : Set (EuclideanSpace ℝ (Fin m)),
    Utop.Nonempty ∧ Ulow.Nonempty ∧ Disjoint Utop Ulow ∧
    (∀ u ∈ Utop, ‖u‖ = 1) ∧ (∀ u ∈ Ulow, ‖u‖ = 1) ∧
    (∀ u ∈ Utop ∪ Ulow, 0 < ∫ ω, (∑ i : Fin m, u i * h ω i) ^ 2 ∂μ) ∧
    ∃ cLow cTop : ℝ, 0 ≤ cLow ∧ cLow < cTop ∧
      (∀ u ∈ Utop, cTop ≤ directionalResponseRatio μ φ h u) ∧
      (∀ u ∈ Ulow, directionalResponseRatio μ φ h u ≤ cLow)

/-- Definitional characterization of `HasResponseGap`. -/
theorem hasResponseGap_iff {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {m : ℕ} (φ : ℝ → ℝ) (h : Ω → (Fin m → ℝ)) :
    HasResponseGap μ φ h ↔
      ∃ Utop Ulow : Set (EuclideanSpace ℝ (Fin m)),
        Utop.Nonempty ∧ Ulow.Nonempty ∧ Disjoint Utop Ulow ∧
        (∀ u ∈ Utop, ‖u‖ = 1) ∧ (∀ u ∈ Ulow, ‖u‖ = 1) ∧
        (∀ u ∈ Utop ∪ Ulow, 0 < ∫ ω, (∑ i : Fin m, u i * h ω i) ^ 2 ∂μ) ∧
        ∃ cLow cTop : ℝ, 0 ≤ cLow ∧ cLow < cTop ∧
          (∀ u ∈ Utop, cTop ≤ directionalResponseRatio μ φ h u) ∧
          (∀ u ∈ Ulow, directionalResponseRatio μ φ h u ≤ cLow) := by
  rfl

/-- The scaled Gram matrix `(1 / T) • (Hᵀ * H)` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_scaled_gram {T m : ℕ} (H : Matrix (Fin T) (Fin m) ℝ) :
    ((1 / (T : ℝ)) • (Hᵀ * H)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul]

/-- Spectral concentration of `Σ_H = (1/T) Hᵀ H` (`appendix.tex:201-205`): at most `r`
eigenvalues of `Σ_H` capture at least an `η`-fraction of its trace `tr(Σ_H)`. -/
@[nolint defsWithUnderscore]
def HasSpectralConcentration {T m : ℕ} (H : Matrix (Fin T) (Fin m) ℝ) (r : ℕ) (η : ℝ) : Prop :=
  let S : Matrix (Fin m) (Fin m) ℝ := (1 / (T : ℝ)) • (Hᵀ * H)
  ∃ I : Finset (Fin m), I.card ≤ r ∧
    η * S.trace ≤ ∑ i ∈ I, (isHermitian_scaled_gram H).eigenvalues i

/-- Definitional characterization of `HasSpectralConcentration`. -/
theorem hasSpectralConcentration_iff {T m : ℕ} (H : Matrix (Fin T) (Fin m) ℝ) (r : ℕ) (η : ℝ) :
    HasSpectralConcentration H r η ↔
      ∃ I : Finset (Fin m), I.card ≤ r ∧
        η * ((1 / (T : ℝ)) • (Hᵀ * H)).trace ≤
          ∑ i ∈ I, (isHermitian_scaled_gram H).eigenvalues i := by
  rfl

/-- Whenever `1 ≤ T` and `(X * A).rank ≤ r`, `HasSpectralConcentration (X * A) r η` holds for
every `η ≤ 1` (e.g., `r = 1, η = 1` when rows are collinear). -/
theorem hasSpectralConcentration_of_rank_le {T m : ℕ} (hT : 0 < T)
    {H : Matrix (Fin T) (Fin m) ℝ} {r : ℕ} (hr : H.rank ≤ r) {η : ℝ} (hη : η ≤ 1) :
    HasSpectralConcentration H r η := by
  rw [hasSpectralConcentration_iff]
  let S : Matrix (Fin m) (Fin m) ℝ := (1 / (T : ℝ)) • (Hᵀ * H)
  have hS_psd : S.PosSemidef := by
    have hpos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self H).smul hpos
  let hS : S.IsHermitian := isHermitian_scaled_gram H
  let I : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < hS.eigenvalues i)
  refine ⟨I, ?_, ?_⟩
  · have hrank_S : S.rank ≤ H.rank := by
      have h1 : S.rank ≤ (Hᵀ * H).rank := by
        by_cases hzero : (1 / (T : ℝ)) = 0
        · simp [S, hzero]
        · exact le_of_eq (Matrix.rank_smul_of_mem_nonZeroDivisors (Hᵀ * H)
            (mem_nonZeroDivisors_of_ne_zero hzero))
      have h2 : (Hᵀ * H).rank ≤ H.rank := by
        simpa using Matrix.rank_mul_le_right Hᵀ H
      exact h1.trans h2
    have hcard : I.card = S.rank := by
      rw [hS.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
      congr 1
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ne_of_gt, fun h ↦ (hS_psd.eigenvalues_nonneg i).lt_of_ne' h⟩
    exact hcard ▸ hrank_S.trans hr
  · have htr : S.trace = ∑ i ∈ I, hS.eigenvalues i := by
      rw [hS.trace_eq_sum_eigenvalues]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hle : hS.eigenvalues i ≤ 0 := by
        simpa [I] using hi
      exact le_antisymm hle (hS_psd.eigenvalues_nonneg i)
    have htr_nn : 0 ≤ S.trace := hS_psd.trace_nonneg
    rw [← htr]
    exact mul_le_of_le_one_left htr_nn hη

/-- Random matrix with i.i.d. mean-zero, variance-`v`, `K`-sub-Gaussian entries. -/
@[nolint defsWithUnderscore]
def IsIIDMeanZeroVarSubgaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {p q : ℕ} (M : Ω → Matrix (Fin p) (Fin q) ℝ)
    (v K : ℝ≥0) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  ProbabilityTheory.iIndepFun (fun idx : Fin p × Fin q ↦ fun ω ↦ M ω idx.1 idx.2) μ ∧
  (∀ i₁ j₁ i₂ j₂,
    ProbabilityTheory.IdentDistrib (fun ω ↦ M ω i₁ j₁) (fun ω ↦ M ω i₂ j₂) μ μ) ∧
  (∀ i j, ∫ ω, M ω i j ∂μ = 0) ∧
  (∀ i j, ∫ ω, (M ω i j) ^ 2 ∂μ = (v : ℝ)) ∧
  (∀ i j, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ M ω i j) K μ)

/-- Definitional characterization of `IsIIDMeanZeroVarSubgaussianMatrix`. -/
theorem isIIDMeanZeroVarSubgaussianMatrix_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {p q : ℕ} (M : Ω → Matrix (Fin p) (Fin q) ℝ)
    (v K : ℝ≥0) :
    IsIIDMeanZeroVarSubgaussianMatrix μ M v K ↔
      MeasureTheory.IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun (fun idx : Fin p × Fin q ↦ fun ω ↦ M ω idx.1 idx.2) μ ∧
      (∀ i₁ j₁ i₂ j₂,
        ProbabilityTheory.IdentDistrib (fun ω ↦ M ω i₁ j₁) (fun ω ↦ M ω i₂ j₂) μ μ) ∧
      (∀ i j, ∫ ω, M ω i j ∂μ = 0) ∧
      (∀ i j, ∫ ω, (M ω i j) ^ 2 ∂μ = (v : ℝ)) ∧
      (∀ i j, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ M ω i j) K μ) := by
  rfl

/-- Parameter count of RankMixer block-transpose token mixing (`0`, `sec:method:complexity`). -/
@[nolint defsWithUnderscore]
def rankMixerTokenMixParams : ℕ := 0

theorem rankMixerTokenMixParams_def : rankMixerTokenMixParams = 0 := by rfl

/-- Parameter count of RankElastor parameterized full mixing (`(T * D)^2`). -/
@[nolint defsWithUnderscore]
def fullMixParams (T D : ℕ) : ℕ := (T * D) ^ 2

theorem fullMixParams_def (T D : ℕ) : fullMixParams T D = (T * D) ^ 2 := by rfl

/-- Parameter count of RankMixer GELU P-FFN (`2 * r * D^2`). -/
@[nolint defsWithUnderscore]
def rankMixerFfnParams (r D : ℕ) : ℕ := 2 * r * D ^ 2

theorem rankMixerFfnParams_def (r D : ℕ) : rankMixerFfnParams r D = 2 * r * D ^ 2 := by rfl

/-- Parameter count of RankElastor GLU-improved P-FFN (`(3 * r + 1) * D^2`). -/
@[nolint defsWithUnderscore]
def gluFfnParams (r D : ℕ) : ℕ := (3 * r + 1) * D ^ 2

theorem gluFfnParams_def (r D : ℕ) : gluFfnParams r D = (3 * r + 1) * D ^ 2 := by rfl

theorem gluFfnParams_eq_constant_factor (r D : ℕ) :
    gluFfnParams r D = 3 * (r * D ^ 2) + D ^ 2 := by
  simp [gluFfnParams_def]
  ring

end FeedforwardAndProb

end Papers.arxiv_2605_23191
