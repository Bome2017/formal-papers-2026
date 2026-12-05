module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Tak Shing Au Yeung, Eric T.
   Chung, Simon See, "Graph-Based Meshfree Multi-scale Coarse Space Approximation for Two-Level
   Schwarz Methods", arXiv:2603.26149, https://arxiv.org/abs/2603.26149. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SP-LPMA Graph U-Net Architecture for Multiscale Coarse Space Approximation

This module formalizes under standard Lean axioms the Spectral-Prior Low-Pass
Multiscale-Attentive Graph U-Net (SP-LPMA GUNet) architecture from Section 3.1 of Yucheng Liu,
Tak Shing Au Yeung, Eric T. Chung, and Simon See, *"Graph-Based Meshfree Multi-scale Coarse Space
Approximation for Two-Level Schwarz Methods"* (`arXiv:2603.26149v1`) on `Matrix` carriers, together
with algebraic, spectral, and analytic invariants of every block and a concrete non-degenerate
witness producing a nontrivial proper coarse subspace.

## Main declarations

- **Pre-processing**: `normalizedGraphAdj`, `normalizedGraphAdj_apply`, `isSymm_normalizedGraphAdj`,
  `posSemidef_normalizedGraphAdj`, `PreprocParams`, `rowAffine`, `featureInit`.
- **Spectral low-pass frontend**: `appnpState`, `appnpState_eq_pow_mul`, `appnpDiffusion`,
  `mul_geom_sum_smul`, `resolvent_mul_appnpDiffusion`, `rowMean`, `rowVar`, `rowStd`,
  `rowLayerNorm`, `sum_rowLayerNorm`, `rowVar_rowLayerNorm`, `rowLayerNorm_rowScaleShift`,
  `spectralLowPassFrontend`.
- **Signed multi-head attention**: `posPartMat`, `negPartMat`, `posPartMat_sub_negPartMat`,
  `posNeighborFinset`, `negNeighborFinset`, `disjoint_posNeighborFinset_negNeighborFinset`,
  `AttnHeadParams`, `attnQuery`, `signedAttnLogitPos`, `signedAttnLogitNeg`, `maskedSoftmax`,
  `sum_maskedSoftmax`, `signedAttnHeadOut`, `elu`, `neg_one_lt_elu`, `monotone_elu`,
  `continuous_elu`, `concatHeadMatrices`, `signedAttnConv`.
- **Graph pooling, bottleneck, unpooling, and skip fusion**: `poolScore`, `IsTopKIdx`,
  `selectTopKIdx`, `isTopKIdx_selectTopKIdx`, `exists_isTopKIdx`, `logisticSigmoid`,
  `graphPoolFeatures`, `graphPoolAdj`, `isSymm_graphPoolAdj`, `posSemidef_graphPoolAdj`,
  `BottleneckParams`, `bottleneckLayer`, `graphUnpool`, `submatrix_graphUnpool`,
  `graphUnpool_apply_of_notMem_range`, `skipConcatProj`, `skipGate`, `gatedSkipFusion`,
  `gatedSkipFusion_bounds`.
- **Recursive depth-$L$ Graph U-Net and readout**: `EncoderLevelParams`, `DecoderLevelParams`,
  `GraphUNetArch`, `graphUNetEval`, `linearReadout`, `SPLPMAGUNetParams`, `spLpmaGUNetEval`,
  `predictedCoarseSubspace`, `finrank_predictedCoarseSubspace_le`, `witnessAdj`, `witnessParams`,
  `posDef_witnessAdj`, `nontrivial_witnessCoarseSubspace`, `finrank_witnessCoarseSubspace`.

## Source correspondence

From `main.tex`, Section 3.1 (`Neural network architectures`,
lines 388–510):
- Pre-processing (lines 409–422): `normalizedGraphAdj`, `PreprocParams`, `rowAffine`, `featureInit`.
- Spectral Low-Pass Frontend (lines 424–437): `appnpState`, `appnpDiffusion`, `rowLayerNorm`,
  `spectralLowPassFrontend`.
- Encoder Signed Attention & Pooling (lines 446–470): `posPartMat`, `negPartMat`, `AttnHeadParams`,
  `maskedSoftmax`, `signedAttnHeadOut`, `elu`, `signedAttnConv`, `poolScore`, `IsTopKIdx`,
  `selectTopKIdx`, `logisticSigmoid`, `graphPoolFeatures`, `graphPoolAdj`.
- Bottleneck, Unpooling, Skip Fusion & Readout (lines 472–502): `BottleneckParams`,
  `bottleneckLayer`, `graphUnpool`, `gatedSkipFusion`, `GraphUNetArch`, `graphUNetEval`,
  `linearReadout`, `SPLPMAGUNetParams`, `spLpmaGUNetEval`, `predictedCoarseSubspace`.
-/

@[expose] public section

namespace Papers.arxiv_2603_26149

open scoped Matrix

/-! ### Pre-Processing Block -/

/-- Symmetric degree-normalized subdomain graph operator $S = D^{-1/2} A D^{-1/2}$. -/
noncomputable def normalizedGraphAdj {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun v ↦ (Real.sqrt (d v))⁻¹) * A *
    Matrix.diagonal (fun v ↦ (Real.sqrt (d v))⁻¹)

theorem normalizedGraphAdj_def {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (A : Matrix n n ℝ) :
    normalizedGraphAdj d A = Matrix.diagonal (fun v ↦ (Real.sqrt (d v))⁻¹) * A *
      Matrix.diagonal (fun v ↦ (Real.sqrt (d v))⁻¹) := rfl

/-- Explicit entry formula $(D^{-1/2} A D^{-1/2})_{ij} = A_{ij} / (\sqrt{d_i}\sqrt{d_j})$. -/
@[simp, grind =]
theorem normalizedGraphAdj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (A : Matrix n n ℝ) (i j : n) :
    normalizedGraphAdj d A i j = A i j / (Real.sqrt (d i) * Real.sqrt (d j)) := by
  simp only [normalizedGraphAdj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [div_eq_mul_inv, mul_inv]; ring

theorem normalizedGraphAdj_diag_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (A : Matrix n n ℝ) {i : n} (hdi : 0 ≤ d i) :
    normalizedGraphAdj d A i i = A i i / d i := by
  rw [normalizedGraphAdj_apply, Real.mul_self_sqrt hdi]

/-- Symmetric normalization preserves matrix symmetry. -/
theorem isSymm_normalizedGraphAdj {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) {A : Matrix n n ℝ} (hA : A.IsSymm) : (normalizedGraphAdj d A).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j
  rw [normalizedGraphAdj_apply, normalizedGraphAdj_apply, hA.apply, mul_comm]

/-- Symmetric normalization preserves positive semidefiniteness. -/
theorem posSemidef_normalizedGraphAdj {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) {A : Matrix n n ℝ} (hA : A.PosSemidef) : (normalizedGraphAdj d A).PosSemidef := by
  let D : Matrix n n ℝ := Matrix.diagonal (fun v ↦ (Real.sqrt (d v))⁻¹)
  have hD : Dᴴ = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hmul : normalizedGraphAdj d A = Dᴴ * A * D := by change D * A * D = Dᴴ * A * D; rw [hD]
  rw [hmul]; exact hA.conjTranspose_mul_mul_same D

/-- Row-broadcast affine map $X \mapsto X W + \mathbf{1} b^\top$ adding $b$ to every node row. -/
def rowAffine {n d_in d_out : Type*} [Fintype d_in]
    (X : Matrix n d_in ℝ) (W : Matrix d_in d_out ℝ) (b : d_out → ℝ) : Matrix n d_out ℝ :=
  Matrix.of fun i j ↦ (X * W) i j + b j

theorem rowAffine_def {n d_in d_out : Type*} [Fintype d_in]
    (X : Matrix n d_in ℝ) (W : Matrix d_in d_out ℝ) (b : d_out → ℝ) :
    rowAffine X W b = Matrix.of fun i j ↦ (X * W) i j + b j := rfl

@[simp, grind =]
theorem rowAffine_apply {n d_in d_out : Type*} [Fintype d_in]
    (X : Matrix n d_in ℝ) (W : Matrix d_in d_out ℝ) (b : d_out → ℝ) (i : n) (j : d_out) :
    rowAffine X W b i j = (X * W) i j + b j := rfl

@[simp, grind =]
theorem rowAffine_zero_bias {n d_in d_out : Type*} [Fintype d_in]
    (X : Matrix n d_in ℝ) (W : Matrix d_in d_out ℝ) : rowAffine X W 0 = X * W := by
  ext i j; simp [rowAffine]

/-- Trainable parameters $(W_{\mathrm{pre}}, b_{\mathrm{pre}})$ of feature initialization. -/
@[ext]
structure PreprocParams (d₀ : Type*) where
  /-- Input linear projection matrix $W_{\mathrm{pre}} \in \mathbb{R}^{3 \times d_0}$. -/
  wPre : Matrix (Fin 3) d₀ ℝ
  /-- Input channel bias vector $b_{\mathrm{pre}} \in \mathbb{R}^{d_0}$. -/
  bPre : d₀ → ℝ

/-- Initial node feature projection $H_0 = Z W_{\mathrm{pre}} + b_{\mathrm{pre}}$. -/
def featureInit {n d₀ : Type*}
    (Z : Matrix n (Fin 3) ℝ) (W_pre : Matrix (Fin 3) d₀ ℝ) (b_pre : d₀ → ℝ) : Matrix n d₀ ℝ :=
  rowAffine Z W_pre b_pre

theorem featureInit_def {n d₀ : Type*}
    (Z : Matrix n (Fin 3) ℝ) (W_pre : Matrix (Fin 3) d₀ ℝ) (b_pre : d₀ → ℝ) :
    featureInit Z W_pre b_pre = rowAffine Z W_pre b_pre := rfl

@[simp, grind =]
theorem featureInit_apply {n d₀ : Type*}
    (Z : Matrix n (Fin 3) ℝ) (W_pre : Matrix (Fin 3) d₀ ℝ) (b_pre : d₀ → ℝ) (i : n) (j : d₀) :
    featureInit Z W_pre b_pre i j = (Z * W_pre) i j + b_pre j := rfl

/-! ### Spectral Low-Pass Frontend Block -/

/-- Recursive $t$-step graph propagation state $V_0 = H_0$, $V_{t+1} = S V_t$ for APPNP. -/
def appnpState {n d₀ : Type*} [Fintype n] (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) :
    ℕ → Matrix n d₀ ℝ
  | 0 => H₀
  | t + 1 => S * appnpState S H₀ t

@[simp, grind =]
theorem appnpState_zero {n d₀ : Type*} [Fintype n] (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) :
    appnpState S H₀ 0 = H₀ := rfl

@[simp, grind =]
theorem appnpState_succ {n d₀ : Type*} [Fintype n]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (t : ℕ) :
    appnpState S H₀ (t + 1) = S * appnpState S H₀ t := rfl

/-- Closed-form matrix-power representation $V_t = S^t H_0$ of the $t$-step APPNP state. -/
theorem appnpState_eq_pow_mul {n d₀ : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (t : ℕ) : appnpState S H₀ t = S ^ t * H₀ := by
  induction t with
  | zero => simp
  | succ t ih => rw [appnpState_succ, ih, pow_succ', Matrix.mul_assoc]

/-- $K$-step personalized PageRank diffusion $H_{\mathrm{low}} = (1 - \alpha) \sum_{t=0}^K
\alpha^t V_t$. -/
def appnpDiffusion {n d₀ : Type*} [Fintype n]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (α : ℝ) (K : ℕ) : Matrix n d₀ ℝ :=
  (1 - α) • ∑ t ∈ Finset.range (K + 1), α ^ t • appnpState S H₀ t

theorem appnpDiffusion_def {n d₀ : Type*} [Fintype n]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (α : ℝ) (K : ℕ) :
    appnpDiffusion S H₀ α K = (1 - α) • ∑ t ∈ Finset.range (K + 1), α ^ t • appnpState S H₀ t := rfl

@[simp]
theorem appnpDiffusion_smul_right {n d₀ : Type*} [Fintype n]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (α c : ℝ) (K : ℕ) :
    appnpDiffusion S (c • H₀) α K = c • appnpDiffusion S H₀ α K := by
  have hstate : ∀ t : ℕ, appnpState S (c • H₀) t = c • appnpState S H₀ t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [appnpState_succ, ih, Matrix.mul_smul, appnpState_succ]
  simp only [appnpDiffusion, hstate, smul_comm _ c, ← Finset.smul_sum]

/-- Exact telescoping Neumann-series identity
$(I - \alpha S) \sum_{t=0}^K (\alpha S)^t = I - (\alpha S)^{K+1}$. -/
theorem mul_geom_sum_smul {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (α : ℝ) (K : ℕ) :
    (1 - α • S) * ∑ t ∈ Finset.range (K + 1), (α • S) ^ t = 1 - (α • S) ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel

/-- Truncated resolvent equation $(I - \alpha S) H_{\mathrm{low}} = (1 - \alpha)(I -
(\alpha S)^{K+1}) H_0$. -/
theorem resolvent_mul_appnpDiffusion {n d₀ : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (α : ℝ) (K : ℕ) :
    (1 - α • S) * appnpDiffusion S H₀ α K = (1 - α) • ((1 - (α • S) ^ (K + 1)) * H₀) := by
  have hterm : ∀ t : ℕ, α ^ t • appnpState S H₀ t = (α • S) ^ t * H₀ := fun t ↦ by
    rw [appnpState_eq_pow_mul, smul_pow, Matrix.smul_mul]
  have hsum : (∑ t ∈ Finset.range (K + 1), (α • S) ^ t * H₀) =
      (∑ t ∈ Finset.range (K + 1), (α • S) ^ t) * H₀ := by
    ext i j; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
  calc (1 - α • S) * appnpDiffusion S H₀ α K
      = (1 - α • S) * ((1 - α) • ∑ t ∈ Finset.range (K + 1), ((α • S) ^ t * H₀)) := by
          simp only [appnpDiffusion, hterm]
    _ = (1 - α) • (((1 - α • S) * ∑ t ∈ Finset.range (K + 1), (α • S) ^ t) * H₀) := by
          rw [Matrix.mul_smul, hsum, Matrix.mul_assoc]
    _ = (1 - α) • ((1 - (α • S) ^ (K + 1)) * H₀) := by rw [mul_geom_sum_smul]

/-- Channel mean $\mu_i = \frac{1}{|d_0|} \sum_j X_{ij}$ of row $i$. -/
noncomputable def rowMean {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) : ℝ :=
  (∑ j : d₀, X i j) / (Fintype.card d₀ : ℝ)

/-- Channel variance $\sigma_i^2 = \frac{1}{|d_0|} \sum_j (X_{ij} - \mu_i)^2$ of row $i$. -/
noncomputable def rowVar {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) : ℝ :=
  (∑ j : d₀, (X i j - rowMean X i) ^ 2) / (Fintype.card d₀ : ℝ)

/-- Channel standard deviation $\sigma_i = \sqrt{\sigma_i^2}$ of row $i$. -/
noncomputable def rowStd {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) : ℝ :=
  Real.sqrt (rowVar X i)

/-- Row-wise channel layer normalization mapping constant or empty rows to zero and normalizing
non-constant rows to zero mean and unit variance. -/
noncomputable def rowLayerNorm {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) : Matrix n d₀ ℝ :=
  Matrix.of fun i j ↦ if 0 < rowStd X i then (X i j - rowMean X i) / rowStd X i else 0

theorem rowLayerNorm_def {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) :
    rowLayerNorm X =
      Matrix.of fun i j ↦ if 0 < rowStd X i then (X i j - rowMean X i) / rowStd X i else 0 := rfl

@[simp, grind =]
theorem rowLayerNorm_apply {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) (j : d₀) :
    rowLayerNorm X i j =
      if 0 < rowStd X i then (X i j - rowMean X i) / rowStd X i else 0 := rfl

theorem rowVar_nonneg {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) : 0 ≤ rowVar X i := by
  unfold rowVar; positivity

theorem rowStd_nonneg {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) : 0 ≤ rowStd X i :=
  Real.sqrt_nonneg _

private theorem sum_sub_rowMean {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) :
    ∑ j : d₀, (X i j - rowMean X i) = 0 := by
  by_cases hcard : Fintype.card d₀ = 0
  · have : IsEmpty d₀ := Fintype.card_eq_zero_iff.mp hcard; simp
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rowMean,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcard), sub_self]

/-- Every row of `rowLayerNorm X` has zero channel sum. -/
theorem sum_rowLayerNorm {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) :
    ∑ j : d₀, rowLayerNorm X i j = 0 := by
  simp only [rowLayerNorm_apply]; split_ifs with h
  · rw [← Finset.sum_div, sum_sub_rowMean, zero_div]
  · simp

@[simp]
theorem rowMean_rowLayerNorm {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (i : n) :
    rowMean (rowLayerNorm X) i = 0 := by rw [rowMean, sum_rowLayerNorm, zero_div]

theorem card_pos_of_rowStd_pos {n d₀ : Type*} [Fintype d₀]
    {X : Matrix n d₀ ℝ} {i : n} (h : 0 < rowStd X i) : 0 < Fintype.card d₀ := by
  by_contra hle
  have hstd : rowStd X i = 0 := by simp [rowStd, rowVar, Nat.eq_zero_of_not_pos hle]
  linarith

/-- On any row with strictly positive standard deviation, `rowLayerNorm` achieves exact unit
channel variance. -/
theorem rowVar_rowLayerNorm {n d₀ : Type*} [Fintype d₀]
    {X : Matrix n d₀ ℝ} {i : n} (h : 0 < rowStd X i) : rowVar (rowLayerNorm X) i = 1 := by
  have hvar_pos : 0 < rowVar X i := by
    by_contra hnp
    have hv0 : rowVar X i = 0 := le_antisymm (not_lt.mp hnp) (rowVar_nonneg X i)
    have hs0 : rowStd X i = 0 := by simp [rowStd, hv0]
    linarith
  have hsq : rowStd X i ^ 2 = rowVar X i := Real.sq_sqrt (rowVar_nonneg X i)
  rw [rowVar, rowMean_rowLayerNorm]
  have hterm : (∑ j : d₀, (rowLayerNorm X i j - 0) ^ 2) =
      (∑ j : d₀, (X i j - rowMean X i) ^ 2) / rowVar X i := by
    calc (∑ j : d₀, (rowLayerNorm X i j - 0) ^ 2)
        = ∑ j : d₀, (X i j - rowMean X i) ^ 2 / rowStd X i ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [rowLayerNorm_apply, ite_eq_left h, div_pow]
      _ = (∑ j : d₀, (X i j - rowMean X i) ^ 2) / rowVar X i := by rw [← Finset.sum_div, hsq]
  rw [hterm, div_right_comm]; exact div_self hvar_pos.ne'

/-- `rowLayerNorm` is invariant under per-row channel shifts and strictly positive per-row channel
rescalings $X_{ij} \mapsto a_i X_{ij} + c_i$ ($a_i > 0$). -/
theorem rowLayerNorm_rowScaleShift {n d₀ : Type*} [Fintype d₀]
    (X : Matrix n d₀ ℝ) (a c : n → ℝ) (ha : ∀ i, 0 < a i) :
    rowLayerNorm (Matrix.of fun i j ↦ a i * X i j + c i) = rowLayerNorm X := by
  by_cases hcard : Fintype.card d₀ = 0
  · have : IsEmpty d₀ := Fintype.card_eq_zero_iff.mp hcard
    ext i j; exact False.elim (IsEmpty.false j)
  · have hcardR : (Fintype.card d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    let X' : Matrix n d₀ ℝ := Matrix.of fun i j ↦ a i * X i j + c i
    have hmean : ∀ i, rowMean X' i = a i * rowMean X i + c i := fun i ↦ by
      simp only [X', rowMean, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hcardR]
    have hdiff : ∀ i j, X' i j - rowMean X' i = a i * (X i j - rowMean X i) := fun i j ↦ by
      simp only [X', Matrix.of_apply, hmean i]; ring
    have hvar : ∀ i, rowVar X' i = a i ^ 2 * rowVar X i := fun i ↦ by
      simp only [rowVar, hdiff i, mul_pow, ← Finset.mul_sum, mul_div_assoc]
    have hstd : ∀ i, rowStd X' i = a i * rowStd X i := fun i ↦ by
      rw [rowStd, hvar i, Real.sqrt_mul (sq_nonneg (a i)), Real.sqrt_sq (ha i).le]; rfl
    ext i j; change rowLayerNorm X' i j = rowLayerNorm X i j
    simp only [rowLayerNorm_apply, hstd i, hdiff i, mul_pos_iff_of_pos_left (ha i)]
    split_ifs with hpos
    · exact mul_div_mul_left _ _ (ha i).ne'
    · rfl

theorem rowLayerNorm_rowShift {n d₀ : Type*} [Fintype d₀] (X : Matrix n d₀ ℝ) (c : n → ℝ) :
    rowLayerNorm (Matrix.of fun i j ↦ X i j + c i) = rowLayerNorm X := by
  simpa using rowLayerNorm_rowScaleShift X (fun _ ↦ 1) c (fun _ ↦ one_pos)

theorem rowLayerNorm_smul_pos {n d₀ : Type*} [Fintype d₀]
    (X : Matrix n d₀ ℝ) {s : ℝ} (hs : 0 < s) : rowLayerNorm (s • X) = rowLayerNorm X := by
  have h : s • X = Matrix.of fun i j ↦ s * X i j + 0 := by ext i j; simp
  rw [h]; exact rowLayerNorm_rowScaleShift X (fun _ ↦ s) (fun _ ↦ 0) (fun _ ↦ hs)

/-- Spectral low-pass frontend $H_{\mathrm{in}} = \mathrm{LayerNorm}(H_{\mathrm{low}} + \beta H_0)$.
-/
noncomputable def spectralLowPassFrontend {n d₀ : Type*} [Fintype n] [Fintype d₀]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (α β : ℝ) (K : ℕ) : Matrix n d₀ ℝ :=
  rowLayerNorm (appnpDiffusion S H₀ α K + β • H₀)

theorem spectralLowPassFrontend_def {n d₀ : Type*} [Fintype n] [Fintype d₀]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (α β : ℝ) (K : ℕ) :
    spectralLowPassFrontend S H₀ α β K = rowLayerNorm (appnpDiffusion S H₀ α K + β • H₀) := rfl

theorem spectralLowPassFrontend_smul_pos {n d₀ : Type*} [Fintype n] [Fintype d₀]
    (S : Matrix n n ℝ) (H₀ : Matrix n d₀ ℝ) (α β : ℝ) (K : ℕ) {c : ℝ} (hc : 0 < c) :
    spectralLowPassFrontend S (c • H₀) α β K = spectralLowPassFrontend S H₀ α β K := by
  simp only [spectralLowPassFrontend, appnpDiffusion_smul_right, smul_comm β c, ← smul_add,
    rowLayerNorm_smul_pos _ hc]

/-! ### Signed Multi-Head Attentive Convolution -/

/-- Entrywise positive part $A^+_{ij} = \max(A_{ij}, 0)$ of a real matrix. -/
def posPartMat {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ := Matrix.of fun i j ↦ max (A i j) 0

/-- Entrywise negative part $A^-_{ij} = \max(-A_{ij}, 0)$ of a real matrix. -/
def negPartMat {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (-A i j) 0

@[simp, grind =]
theorem posPartMat_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    posPartMat A i j = max (A i j) 0 := rfl

@[simp, grind =]
theorem negPartMat_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    negPartMat A i j = max (-A i j) 0 := rfl

theorem posPartMat_nonneg {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) : 0 ≤ posPartMat A i j :=
  le_max_right _ _

theorem negPartMat_nonneg {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) : 0 ≤ negPartMat A i j :=
  le_max_right _ _

/-- Exact signed decomposition $A^+ - A^- = A$. -/
@[simp]
theorem posPartMat_sub_negPartMat {m n : Type*} (A : Matrix m n ℝ) :
    posPartMat A - negPartMat A = A := by
  ext i j; simp only [Matrix.sub_apply, posPartMat_apply, negPartMat_apply]
  rcases le_total 0 (A i j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Positive-edge neighborhood $\mathcal{N}^+(i) = \{j \mid A_{ij} > 0\}$ of node $i$. -/
noncomputable def posNeighborFinset {n : Type*} [Fintype n] (A : Matrix n n ℝ) (i : n) : Finset n :=
  @Finset.filter n (fun j ↦ 0 < A i j) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Negative-edge neighborhood $\mathcal{N}^-(i) = \{j \mid A_{ij} < 0\}$ of node $i$. -/
noncomputable def negNeighborFinset {n : Type*} [Fintype n] (A : Matrix n n ℝ) (i : n) : Finset n :=
  @Finset.filter n (fun j ↦ A i j < 0) (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp, grind =]
theorem mem_posNeighborFinset {n : Type*} [Fintype n] {A : Matrix n n ℝ} {i j : n} :
    j ∈ posNeighborFinset A i ↔ 0 < A i j := by simp [posNeighborFinset]

@[simp, grind =]
theorem mem_negNeighborFinset {n : Type*} [Fintype n] {A : Matrix n n ℝ} {i j : n} :
    j ∈ negNeighborFinset A i ↔ A i j < 0 := by simp [negNeighborFinset]

/-- Positive and negative edge neighborhoods of every node are disjoint. -/
theorem disjoint_posNeighborFinset_negNeighborFinset {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (i : n) : Disjoint (posNeighborFinset A i) (negNeighborFinset A i) :=
  Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
    lt_asymm (mem_posNeighborFinset.mp hj1) (mem_negNeighborFinset.mp hj2)

/-- Trainable parameters $(W_h, a_h, \gamma^+, \gamma^-)$ of a single signed attention head. -/
@[ext]
structure AttnHeadParams (d_in d_head : Type*) where
  /-- Per-head feature projection matrix
  $W_h \in \mathbb{R}^{d_{\mathrm{in}} \times d_{\mathrm{head}}}$. -/
  weight : Matrix d_in d_head ℝ
  /-- Per-head attention scoring vector $a_h \in \mathbb{R}^{d_{\mathrm{head}}}$. -/
  attnVec : d_head → ℝ
  /-- Scalar edge-weight coupling $\gamma^+$ on positive adjacency entries. -/
  γPos : ℝ
  /-- Scalar edge-weight coupling $\gamma^-$ on negative adjacency magnitudes. -/
  γNeg : ℝ

/-- Per-head linear feature projection $Q_h = H W_h$. -/
def attnQuery {n d_in d_head : Type*} [Fintype d_in]
    (H : Matrix n d_in ℝ) (p : AttnHeadParams d_in d_head) : Matrix n d_head ℝ := H * p.weight

@[simp, grind =]
theorem attnQuery_def {n d_in d_head : Type*} [Fintype d_in]
    (H : Matrix n d_in ℝ) (p : AttnHeadParams d_in d_head) : attnQuery H p = H * p.weight := rfl

/-- Positive-channel pre-softmax attention logit $e_{ij}^{(h)+}$. -/
noncomputable def signedAttnLogitPos {n d_in d_head : Type*} [Fintype d_in] [Fintype d_head]
    (A : Matrix n n ℝ) (H : Matrix n d_in ℝ) (p : AttnHeadParams d_in d_head) (i j : n) : ℝ :=
  (∑ c : d_head, Real.tanh (attnQuery H p i c + attnQuery H p j c) * p.attnVec c) +
    p.γPos * posPartMat A i j

/-- Negative-channel pre-softmax attention logit $e_{ij}^{(h)-}$. -/
noncomputable def signedAttnLogitNeg {n d_in d_head : Type*} [Fintype d_in] [Fintype d_head]
    (A : Matrix n n ℝ) (H : Matrix n d_in ℝ) (p : AttnHeadParams d_in d_head) (i j : n) : ℝ :=
  (∑ c : d_head, Real.tanh (attnQuery H p i c + attnQuery H p j c) * p.attnVec c) +
    p.γNeg * negPartMat A i j

/-- Neighborhood-masked softmax $\alpha_j = \exp(e_j) / \sum_{k \in N} \exp(e_k)$ on $N$. -/
noncomputable def maskedSoftmax {n : Type*} [DecidableEq n]
    (N : Finset n) (e : n → ℝ) (j : n) : ℝ :=
  if j ∈ N then Real.exp (e j) / ∑ k ∈ N, Real.exp (e k) else 0

theorem maskedSoftmax_def {n : Type*} [DecidableEq n] (N : Finset n) (e : n → ℝ) (j : n) :
    maskedSoftmax N e j = if j ∈ N then Real.exp (e j) / ∑ k ∈ N, Real.exp (e k) else 0 := rfl

theorem maskedSoftmax_nonneg {n : Type*} [DecidableEq n] (N : Finset n) (e : n → ℝ) (j : n) :
    0 ≤ maskedSoftmax N e j := by
  unfold maskedSoftmax; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · exact le_rfl

theorem maskedSoftmax_pos {n : Type*} [DecidableEq n]
    {N : Finset n} (e : n → ℝ) {j : n} (hj : j ∈ N) : 0 < maskedSoftmax N e j := by
  rw [maskedSoftmax, ite_eq_left hj]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, hj⟩)

@[simp, grind =]
theorem maskedSoftmax_eq_zero_of_notMem {n : Type*} [DecidableEq n]
    {N : Finset n} (e : n → ℝ) {j : n} (hj : j ∉ N) : maskedSoftmax N e j = 0 := by
  rw [maskedSoftmax, ite_eq_right hj]

/-- `maskedSoftmax` forms a normalized probability distribution over any nonempty neighborhood. -/
@[simp]
theorem sum_maskedSoftmax {n : Type*} [DecidableEq n]
    {N : Finset n} (e : n → ℝ) (hN : N.Nonempty) : ∑ j ∈ N, maskedSoftmax N e j = 1 := by
  have hden : 0 < ∑ k ∈ N, Real.exp (e k) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hN
  have hcongr :
      ∑ j ∈ N, maskedSoftmax N e j = (∑ j ∈ N, Real.exp (e j)) / ∑ k ∈ N, Real.exp (e k) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [maskedSoftmax, ite_eq_left hj]
  rw [hcongr, div_self hden.ne']

/-- Output matrix $O_h$ of a single signed attention head. -/
noncomputable def signedAttnHeadOut {n d_in d_head : Type*}
    [Fintype n] [DecidableEq n] [Fintype d_in] [Fintype d_head]
    (A : Matrix n n ℝ) (H : Matrix n d_in ℝ) (p : AttnHeadParams d_in d_head) : Matrix n d_head ℝ :=
  let Q := attnQuery H p
  Matrix.of fun i c ↦
    (∑ j ∈ posNeighborFinset A i,
      maskedSoftmax (posNeighborFinset A i) (signedAttnLogitPos A H p i) j * Q j c) -
    (∑ j ∈ negNeighborFinset A i,
      maskedSoftmax (negNeighborFinset A i) (signedAttnLogitNeg A H p i) j * Q j c)

/-- Exponential Linear Unit activation $\mathrm{ELU}(x) = x$ ($x > 0$), $\exp(x) - 1$ ($x \le 0$).
-/
noncomputable def elu (x : ℝ) : ℝ := if 0 < x then x else Real.exp x - 1

theorem elu_def (x : ℝ) : elu x = if 0 < x then x else Real.exp x - 1 := rfl

@[simp, grind =]
theorem elu_zero : elu 0 = 0 := by simp [elu]

theorem elu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : elu x = x := by
  unfold elu
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact ite_eq_left hpos

theorem elu_of_nonpos {x : ℝ} (hx : x ≤ 0) : elu x = Real.exp x - 1 := by
  rw [elu, ite_eq_right (not_lt.mpr hx)]

theorem neg_one_lt_elu (x : ℝ) : -1 < elu x := by
  unfold elu; split_ifs with h <;> linarith [Real.exp_pos x]

theorem strictMono_elu : StrictMono elu := by
  intro x y hxy
  rcases le_total y 0 with hy | hy
  · rw [elu_of_nonpos (hxy.le.trans hy), elu_of_nonpos hy]; linarith [Real.exp_lt_exp.mpr hxy]
  · rcases le_total 0 x with hx | hx
    · rwa [elu_of_nonneg hx, elu_of_nonneg hy]
    · rw [elu_of_nonpos hx, elu_of_nonneg hy]
      rcases hx.eq_or_lt with rfl | hxneg
      · simpa using hxy
      · linarith [Real.exp_lt_one_iff.mpr hxneg]

theorem monotone_elu : Monotone elu := strictMono_elu.monotone

theorem continuous_elu : Continuous elu := by
  have heq : elu = fun x : ℝ ↦ if x ≤ 0 then Real.exp x - 1 else x := by
    ext x; rcases le_or_gt x 0 with hx | hx
    · rw [elu_of_nonpos hx, ite_eq_left hx]
    · rw [elu_of_nonneg hx.le, ite_eq_right (not_le.mpr hx)]
  rw [heq]
  exact continuous_if_le continuous_id continuous_const
    (Real.continuous_exp.sub continuous_const).continuousOn
    continuous_id.continuousOn (fun x hx ↦ by simp [hx])

/-- Horizontal feature concatenation $\|_{h=1}^{N_{\mathrm{head}}} O_h$ across attention heads. -/
def concatHeadMatrices {n : Type*} {nHead dHead : ℕ}
    (O : Fin nHead → Matrix n (Fin dHead) ℝ) : Matrix n (Fin (nHead * dHead)) ℝ :=
  Matrix.of fun i c ↦ O (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2

@[simp, grind =]
theorem concatHeadMatrices_apply_equiv {n : Type*} {nHead dHead : ℕ}
    (O : Fin nHead → Matrix n (Fin dHead) ℝ) (i : n) (h : Fin nHead) (c : Fin dHead) :
    concatHeadMatrices O i (finProdFinEquiv (h, c)) = O h i c := by
  unfold concatHeadMatrices; rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Multi-head signed attentive graph convolution
$H_{\mathrm{skip}}^{(l)} = \mathrm{ELU}(\|_{h=1}^{N_{\mathrm{head}}} O_h)$. -/
noncomputable def signedAttnConv {n d_in : Type*} [Fintype n] [DecidableEq n] [Fintype d_in]
    {nHead dHead : ℕ} (A : Matrix n n ℝ) (H : Matrix n d_in ℝ)
    (heads : Fin nHead → AttnHeadParams d_in (Fin dHead)) : Matrix n (Fin (nHead * dHead)) ℝ :=
  (concatHeadMatrices fun h ↦ signedAttnHeadOut A H (heads h)).map elu

@[simp, grind =]
theorem signedAttnConv_apply_equiv {n d_in : Type*} [Fintype n] [DecidableEq n] [Fintype d_in]
    {nHead dHead : ℕ} (A : Matrix n n ℝ) (H : Matrix n d_in ℝ)
    (heads : Fin nHead → AttnHeadParams d_in (Fin dHead))
    (i : n) (h : Fin nHead) (c : Fin dHead) :
    signedAttnConv A H heads i (finProdFinEquiv (h, c)) =
      elu (signedAttnHeadOut A H (heads h) i c) := by simp [signedAttnConv]

theorem neg_one_lt_signedAttnConv {n d_in : Type*} [Fintype n] [DecidableEq n] [Fintype d_in]
    {nHead dHead : ℕ} (A : Matrix n n ℝ) (H : Matrix n d_in ℝ)
    (heads : Fin nHead → AttnHeadParams d_in (Fin dHead)) (i : n) (col : Fin (nHead * dHead)) :
    -1 < signedAttnConv A H heads i col := neg_one_lt_elu _

/-! ### Graph Pooling, Bottleneck, Unpooling, and Gated Skip Fusion -/

/-- Node pooling score vector $s^{(l)} = H_{\mathrm{skip}}^{(l)} w_p^{(l)}$. -/
def poolScore {n d : Type*} [Fintype d] (H_skip : Matrix n d ℝ) (w_p : d → ℝ) : n → ℝ :=
  H_skip *ᵥ w_p

@[simp, grind =]
theorem poolScore_def {n d : Type*} [Fintype d] (H_skip : Matrix n d ℝ) (w_p : d → ℝ) :
    poolScore H_skip w_p = H_skip *ᵥ w_p := rfl

/-- Pooling node count $k_l = \lfloor p_{\mathrm{rate}} m \rfloor$. -/
noncomputable def poolNodeCount (p_rate : ℝ) (m : ℕ) : ℕ := ⌊p_rate * (m : ℝ)⌋₊

theorem poolNodeCount_le {p_rate : ℝ} (hp : p_rate ≤ 1) (m : ℕ) : poolNodeCount p_rate m ≤ m :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg m))

/-- Predicate asserting that an injective index selection `idx : Fin k ↪ Fin m` selects $k$ nodes
whose scores dominate every unselected node's score. -/
def IsTopKIdx {m k : ℕ} (s : Fin m → ℝ) (idx : Fin k ↪ Fin m) : Prop :=
  ∀ i : Fin k, ∀ j : Fin m, j ∉ Set.range idx → s j ≤ s (idx i)

theorem isTopKIdx_iff {m k : ℕ} (s : Fin m → ℝ) (idx : Fin k ↪ Fin m) :
    IsTopKIdx s idx ↔ ∀ i : Fin k, ∀ j : Fin m, j ∉ Set.range idx → s j ≤ s (idx i) := Iff.rfl

/-- Canonical stable descending top-$k$ node selector obtained from `Tuple.sortDesc s`. -/
noncomputable def selectTopKIdx {m : ℕ} (s : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) : Fin k ↪ Fin m :=
  (Fin.castLEEmb hk).trans (Tuple.sortDesc s).toEmbedding

@[simp, grind =]
theorem selectTopKIdx_apply {m : ℕ} (s : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) (i : Fin k) :
    selectTopKIdx s hk i = Tuple.sortDesc s (Fin.castLE hk i) := rfl

theorem antitone_score_selectTopKIdx {m : ℕ} (s : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    Antitone (fun i : Fin k ↦ s (selectTopKIdx s hk i)) := fun _ _ hij ↦
  Tuple.antitone_sortDesc s (Fin.le_def.mpr hij)

/-- `selectTopKIdx s hk` satisfies the top-$k$ optimality specification `IsTopKIdx`. -/
theorem isTopKIdx_selectTopKIdx {m : ℕ} (s : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    IsTopKIdx s (selectTopKIdx s hk) := by
  intro i j hj
  let q : Fin m := (Tuple.sortDesc s).symm j
  have hqj : Tuple.sortDesc s q = j := (Tuple.sortDesc s).apply_symm_apply j
  have hkq : k ≤ q.val := by
    by_contra hlt; push Not at hlt
    exact hj ⟨⟨q.val, hlt⟩, by simp [selectTopKIdx_apply, Fin.castLE, hqj]⟩
  have hle : Fin.castLE hk i ≤ q := Fin.le_def.mpr (le_trans (le_of_lt i.isLt) hkq)
  simpa [Function.comp_apply, hqj, selectTopKIdx_apply] using Tuple.antitone_sortDesc s hle

/-- Existence of a valid top-$k$ node embedding for every $s \in \mathbb{R}^m$ and $k \le m$. -/
theorem exists_isTopKIdx {m k : ℕ} (s : Fin m → ℝ) (hk : k ≤ m) :
    ∃ idx : Fin k ↪ Fin m, IsTopKIdx s idx :=
  ⟨selectTopKIdx s hk, isTopKIdx_selectTopKIdx s hk⟩

/-- Logistic sigmoid gating function $\sigma(x) = (1 + \exp(-x))^{-1}$. -/
noncomputable def logisticSigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

theorem logisticSigmoid_def (x : ℝ) : logisticSigmoid x = (1 + Real.exp (-x))⁻¹ := rfl
theorem logisticSigmoid_eq_sigmoid (x : ℝ) : logisticSigmoid x = Real.sigmoid x := rfl
theorem logisticSigmoid_pos (x : ℝ) : 0 < logisticSigmoid x := Real.sigmoid_pos x
theorem logisticSigmoid_lt_one (x : ℝ) : logisticSigmoid x < 1 := Real.sigmoid_lt_one x
theorem logisticSigmoid_neg (x : ℝ) : logisticSigmoid (-x) = 1 - logisticSigmoid x :=
  Real.sigmoid_neg x

/-- Sigmoid-gated feature pooling $H^{(l+1)}$. -/
noncomputable def graphPoolFeatures {m k d : Type*}
    (H_skip : Matrix m d ℝ) (s : m → ℝ) (idx : k ↪ m) : Matrix k d ℝ :=
  Matrix.of fun r c ↦ H_skip (idx r) c * logisticSigmoid (s (idx r))

@[simp, grind =]
theorem graphPoolFeatures_apply {m k d : Type*}
    (H_skip : Matrix m d ℝ) (s : m → ℝ) (idx : k ↪ m) (r : k) (c : d) :
    graphPoolFeatures H_skip s idx r c = H_skip (idx r) c * logisticSigmoid (s (idx r)) := rfl

/-- Principal-submatrix graph coarsening $A^{(l+1)} = A^{(l)}[\mathcal{I}^{(l+1)},
\mathcal{I}^{(l+1)}]$. -/
def graphPoolAdj {m k : Type*} (A : Matrix m m ℝ) (idx : k ↪ m) : Matrix k k ℝ :=
  A.submatrix idx idx

@[simp, grind =]
theorem graphPoolAdj_apply {m k : Type*} (A : Matrix m m ℝ) (idx : k ↪ m) (r₁ r₂ : k) :
    graphPoolAdj A idx r₁ r₂ = A (idx r₁) (idx r₂) := rfl

theorem isSymm_graphPoolAdj {m k : Type*} {A : Matrix m m ℝ}
    (hA : A.IsSymm) (idx : k ↪ m) : (graphPoolAdj A idx).IsSymm := hA.submatrix idx

theorem posSemidef_graphPoolAdj {m k : Type*} {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (idx : k ↪ m) : (graphPoolAdj A idx).PosSemidef := hA.submatrix idx

theorem posDef_graphPoolAdj {m k : Type*} {A : Matrix m m ℝ}
    (hA : A.PosDef) (idx : k ↪ m) : (graphPoolAdj A idx).PosDef := hA.submatrix idx.injective

/-- Trainable parameters $(W_{\mathrm{fc}}, b_{\mathrm{fc}})$ of the coarsest-level bottleneck. -/
@[ext]
structure BottleneckParams (d : Type*) where
  /-- Coarsest-level residual linear weight matrix $W_{\mathrm{fc}} \in \mathbb{R}^{d \times d}$. -/
  wFc : Matrix d d ℝ
  /-- Coarsest-level residual channel bias vector $b_{\mathrm{fc}} \in \mathbb{R}^d$. -/
  bFc : d → ℝ

/-- Coarsest-level residual bottleneck
$H_{\mathrm{dec}}^{(L)} = H^{(L)} + (H^{(L)} W_{\mathrm{fc}} + b_{\mathrm{fc}})$. -/
def bottleneckLayer {n d : Type*} [Fintype d]
    (H : Matrix n d ℝ) (W_fc : Matrix d d ℝ) (b_fc : d → ℝ) : Matrix n d ℝ :=
  H + rowAffine H W_fc b_fc

theorem bottleneckLayer_def {n d : Type*} [Fintype d]
    (H : Matrix n d ℝ) (W_fc : Matrix d d ℝ) (b_fc : d → ℝ) :
    bottleneckLayer H W_fc b_fc = H + rowAffine H W_fc b_fc := rfl

@[simp, grind =]
theorem bottleneckLayer_apply {n d : Type*} [Fintype d]
    (H : Matrix n d ℝ) (W_fc : Matrix d d ℝ) (b_fc : d → ℝ) (i : n) (c : d) :
    bottleneckLayer H W_fc b_fc i c = H i c + ((H * W_fc) i c + b_fc c) := rfl

/-- Spatial resolution restoration mapping coarse row $r$ back to node `idx r` and padding
unselected nodes outside `Set.range idx` with zeros. -/
noncomputable def graphUnpool {m k d : Type*} (idx : k ↪ m) (H_dec : Matrix k d ℝ) : Matrix m d ℝ :=
  Matrix.of fun i c ↦ @dite ℝ (i ∈ Set.range idx) (Classical.propDecidable _)
    (fun hi ↦ H_dec hi.choose c) (fun _ ↦ 0)

@[simp, grind =]
theorem graphUnpool_apply_idx {m k d : Type*}
    (idx : k ↪ m) (H_dec : Matrix k d ℝ) (r : k) (c : d) :
    graphUnpool idx H_dec (idx r) c = H_dec r c := by
  have hi : idx r ∈ Set.range idx := ⟨r, rfl⟩
  simp only [graphUnpool, Matrix.of_apply, dite_eq_left hi]; rw [idx.injective hi.choose_spec]

@[simp, grind =]
theorem submatrix_graphUnpool {m k d : Type*} (idx : k ↪ m) (H_dec : Matrix k d ℝ) :
    (graphUnpool idx H_dec).submatrix idx id = H_dec := by ext r c; simp

@[simp, grind =]
theorem graphUnpool_apply_of_notMem_range {m k d : Type*}
    (idx : k ↪ m) (H_dec : Matrix k d ℝ) {i : m} (hi : i ∉ Set.range idx) (c : d) :
    graphUnpool idx H_dec i c = 0 := by simp only [graphUnpool, Matrix.of_apply, dite_eq_right hi]

/-- Projected skip concatenation $U^{(l)} = [H_{\mathrm{up}} \parallel H_{\mathrm{skip}}] W_s$. -/
def skipConcatProj {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ) : Matrix n d ℝ :=
  Matrix.fromCols H_up H_skip * W_s

/-- Learned elementwise skip-fusion gate $g^{(l)} = \mathrm{sigmoid}(U^{(l)} W_g + b_g)$. -/
noncomputable def skipGate {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ)
    (W_g : Matrix d d ℝ) (b_g : d → ℝ) : Matrix n d ℝ :=
  (rowAffine (skipConcatProj H_up H_skip W_s) W_g b_g).map logisticSigmoid

@[simp, grind =]
theorem skipGate_apply {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ)
    (W_g : Matrix d d ℝ) (b_g : d → ℝ) (i : n) (c : d) :
    skipGate H_up H_skip W_s W_g b_g i c =
      logisticSigmoid (rowAffine (skipConcatProj H_up H_skip W_s) W_g b_g i c) := rfl

theorem skipGate_pos {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ)
    (W_g : Matrix d d ℝ) (b_g : d → ℝ) (i : n) (c : d) :
    0 < skipGate H_up H_skip W_s W_g b_g i c := logisticSigmoid_pos _

theorem skipGate_lt_one {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ)
    (W_g : Matrix d d ℝ) (b_g : d → ℝ) (i : n) (c : d) :
    skipGate H_up H_skip W_s W_g b_g i c < 1 := logisticSigmoid_lt_one _

/-- Gated skip-connection fusion
$Y^{(l)} = g^{(l)} \odot H_{\mathrm{up}}^{(l)} + (1 - g^{(l)}) \odot H_{\mathrm{skip}}^{(l)}$. -/
noncomputable def gatedSkipFusion {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ)
    (W_g : Matrix d d ℝ) (b_g : d → ℝ) : Matrix n d ℝ :=
  let g := skipGate H_up H_skip W_s W_g b_g
  Matrix.of fun i c ↦ g i c * H_up i c + (1 - g i c) * H_skip i c

@[simp, grind =]
theorem gatedSkipFusion_apply {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ)
    (W_g : Matrix d d ℝ) (b_g : d → ℝ) (i : n) (c : d) :
    gatedSkipFusion H_up H_skip W_s W_g b_g i c =
      skipGate H_up H_skip W_s W_g b_g i c * H_up i c +
        (1 - skipGate H_up H_skip W_s W_g b_g i c) * H_skip i c := rfl

/-- Pointwise convex enclosure of gated skip fusion between `H_up` and `H_skip`. -/
theorem gatedSkipFusion_bounds {n d : Type*} [Fintype d]
    (H_up H_skip : Matrix n d ℝ) (W_s : Matrix (d ⊕ d) d ℝ)
    (W_g : Matrix d d ℝ) (b_g : d → ℝ) (i : n) (c : d) :
    min (H_up i c) (H_skip i c) ≤ gatedSkipFusion H_up H_skip W_s W_g b_g i c ∧
      gatedSkipFusion H_up H_skip W_s W_g b_g i c ≤ max (H_up i c) (H_skip i c) := by
  let g := skipGate H_up H_skip W_s W_g b_g i c
  have hg0 : 0 < g := skipGate_pos H_up H_skip W_s W_g b_g i c
  have hg1 : g < 1 := skipGate_lt_one H_up H_skip W_s W_g b_g i c
  rw [gatedSkipFusion_apply]
  change min (H_up i c) (H_skip i c) ≤ g * H_up i c + (1 - g) * H_skip i c ∧
    g * H_up i c + (1 - g) * H_skip i c ≤ max (H_up i c) (H_skip i c)
  constructor <;>
    nlinarith [min_le_left (H_up i c) (H_skip i c), min_le_right (H_up i c) (H_skip i c),
      le_max_left (H_up i c) (H_skip i c), le_max_right (H_up i c) (H_skip i c)]

/-! ### Recursive Depth-$L$ Graph U-Net and End-to-End SP-LPMA GUNet Readout -/

/-- Trainable encoder parameters at a single Graph U-Net resolution level. -/
@[ext]
structure EncoderLevelParams (d_in : Type*) (nHead dHead : ℕ) where
  /-- Per-head parameters of the encoder signed multi-head attention block. -/
  heads : Fin nHead → AttnHeadParams d_in (Fin dHead)
  /-- Node-pooling projection vector $w_p \in \mathbb{R}^{N_{\mathrm{head}} d_{\mathrm{head}}}$. -/
  wPool : Fin (nHead * dHead) → ℝ

/-- Trainable decoder parameters at a single Graph U-Net resolution level. -/
@[ext]
structure DecoderLevelParams (d_skip nHeadOut dHeadOut : ℕ) where
  /-- Concatenation-projection matrix
  $W_s \in \mathbb{R}^{2 d_{\mathrm{skip}} \times d_{\mathrm{skip}}}$. -/
  wSkip : Matrix (Fin d_skip ⊕ Fin d_skip) (Fin d_skip) ℝ
  /-- Skip-fusion gating weight matrix
  $W_g \in \mathbb{R}^{d_{\mathrm{skip}} \times d_{\mathrm{skip}}}$. -/
  wGate : Matrix (Fin d_skip) (Fin d_skip) ℝ
  /-- Skip-fusion gating bias vector $b_g \in \mathbb{R}^{d_{\mathrm{skip}}}$. -/
  bGate : Fin d_skip → ℝ
  /-- Per-head parameters of the decoder signed multi-head attention block. -/
  heads : Fin nHeadOut → AttnHeadParams (Fin d_skip) (Fin dHeadOut)

/-- Inductive U-shaped Graph U-Net architecture of arbitrary depth $L$, input node count $n$, and
outer feature width $d$, enforcing monotone node coarsening and multi-head channel factorizations.
-/
inductive GraphUNetArch : ℕ → ℕ → ℕ → Type where
  | bottleneck {n d : ℕ} (fc : BottleneckParams (Fin d)) : GraphUNetArch 0 n d
  | level {L n k nHeadEnc dHeadEnc nHeadDec dHeadDec : ℕ} (hk : k ≤ n)
      (enc : EncoderLevelParams (Fin (nHeadDec * dHeadDec)) nHeadEnc dHeadEnc)
      (sub : GraphUNetArch L k (nHeadEnc * dHeadEnc))
      (dec : DecoderLevelParams (nHeadEnc * dHeadEnc) nHeadDec dHeadDec) :
      GraphUNetArch (L + 1) n (nHeadDec * dHeadDec)

/-- Number of nodes $n_L$ at the coarsest bottleneck level of a `GraphUNetArch`. -/
def GraphUNetArch.coarsestNodeCount : {L n d : ℕ} → GraphUNetArch L n d → ℕ
  | _, n, _, .bottleneck _ => n
  | _, _, _, .level _ _ sub _ => sub.coarsestNodeCount

theorem GraphUNetArch.coarsestNodeCount_le :
    ∀ {L n d : ℕ} (arch : GraphUNetArch L n d), arch.coarsestNodeCount ≤ n
  | _, _, _, .bottleneck _ => le_rfl
  | _, _, _, .level hk _ sub _ => (coarsestNodeCount_le sub).trans hk

/-- Recursive evaluation of the depth-$L$ Graph U-Net block mapping $(A^{(0)}, H^{(0)})$ to the
refined fine-scale decoder feature matrix $H_{\mathrm{dec}}^{(0)} \in \mathbb{R}^{n \times d}$. -/
noncomputable def graphUNetEval :
    {L n d : ℕ} → GraphUNetArch L n d →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ
  | _, _, _, .bottleneck fc, _, H => bottleneckLayer H fc.wFc fc.bFc
  | _, _, _, .level hk enc sub dec, A, H =>
      let H_skip := signedAttnConv A H enc.heads
      let s := poolScore H_skip enc.wPool
      let idx := selectTopKIdx s hk
      let H_dec_next := graphUNetEval sub (graphPoolAdj A idx) (graphPoolFeatures H_skip s idx)
      let Y := gatedSkipFusion (graphUnpool idx H_dec_next) H_skip dec.wSkip dec.wGate dec.bGate
      signedAttnConv A Y dec.heads

@[simp, grind =]
theorem graphUNetEval_bottleneck {n d : ℕ} (fc : BottleneckParams (Fin d))
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin d) ℝ) :
    graphUNetEval (.bottleneck fc) A H = bottleneckLayer H fc.wFc fc.bFc := rfl

theorem neg_one_lt_graphUNetEval_level {L n k nHeadEnc dHeadEnc nHeadDec dHeadDec : ℕ}
    (hk : k ≤ n) (enc : EncoderLevelParams (Fin (nHeadDec * dHeadDec)) nHeadEnc dHeadEnc)
    (sub : GraphUNetArch L k (nHeadEnc * dHeadEnc))
    (dec : DecoderLevelParams (nHeadEnc * dHeadEnc) nHeadDec dHeadDec)
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin (nHeadDec * dHeadDec)) ℝ)
    (i : Fin n) (c : Fin (nHeadDec * dHeadDec)) :
    -1 < graphUNetEval (.level hk enc sub dec) A H i c := neg_one_lt_signedAttnConv _ _ _ i c

/-- Fine-scale linear readout $\widehat{X} = H_{\mathrm{dec}}^{(0)} W_{\mathrm{out}} +
b_{\mathrm{out}} \in \mathbb{R}^{n \times n_c}$. -/
def linearReadout {n d₀ nc : Type*} [Fintype d₀]
    (H_dec : Matrix n d₀ ℝ) (W_out : Matrix d₀ nc ℝ) (b_out : nc → ℝ) : Matrix n nc ℝ :=
  rowAffine H_dec W_out b_out

@[simp, grind =]
theorem linearReadout_apply {n d₀ nc : Type*} [Fintype d₀]
    (H_dec : Matrix n d₀ ℝ) (W_out : Matrix d₀ nc ℝ) (b_out : nc → ℝ) (i : n) (j : nc) :
    linearReadout H_dec W_out b_out i j = (H_dec * W_out) i j + b_out j := rfl

/-- Complete hyperparameter and trainable-parameter specification of SP-LPMA GUNet. -/
@[ext]
structure SPLPMAGUNetParams (L n d₀ nc : ℕ) where
  /-- Input feature initialization parameters $(W_{\mathrm{pre}}, b_{\mathrm{pre}})$. -/
  preproc : PreprocParams (Fin d₀)
  /-- Personalized PageRank teleportation parameter $\alpha \in \mathbb{R}$. -/
  α : ℝ
  /-- Spectral low-pass residual mixing weight $\beta \in \mathbb{R}$. -/
  β : ℝ
  /-- Truncated APPNP propagation step count $K \in \mathbb{N}$. -/
  steps : ℕ
  /-- Hierarchical depth-$L$ Graph U-Net encoder-bottleneck-decoder specification. -/
  unet : GraphUNetArch L n d₀
  /-- Output linear readout weight matrix $W_{\mathrm{out}} \in \mathbb{R}^{d_0 \times n_c}$. -/
  wOut : Matrix (Fin d₀) (Fin nc) ℝ
  /-- Output linear readout channel bias vector $b_{\mathrm{out}} \in \mathbb{R}^{n_c}$. -/
  bOut : Fin nc → ℝ

/-- End-to-end forward pass of SP-LPMA GUNet mapping $(A, d, Z)$ to $\widehat{X}$. -/
noncomputable def spLpmaGUNetEval {L n d₀ nc : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ)
    (params : SPLPMAGUNetParams L n d₀ nc) : Matrix (Fin n) (Fin nc) ℝ :=
  let S := normalizedGraphAdj d A
  let H₀ := featureInit Z params.preproc.wPre params.preproc.bPre
  let H_in := spectralLowPassFrontend S H₀ params.α params.β params.steps
  linearReadout (graphUNetEval params.unet A H_in) params.wOut params.bOut

/-- Definitional expansion of `spLpmaGUNetEval`. -/
theorem spLpmaGUNetEval_def {L n d₀ nc : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ)
    (params : SPLPMAGUNetParams L n d₀ nc) :
    spLpmaGUNetEval A d Z params =
      linearReadout
        (graphUNetEval params.unet A
          (spectralLowPassFrontend (normalizedGraphAdj d A)
            (featureInit Z params.preproc.wPre params.preproc.bPre)
            params.α params.β params.steps))
        params.wOut params.bOut := rfl

/-- Local multiscale coarse subspace $\widehat{X}_i = \mathrm{Im}(\widehat{X}) \le \mathbb{R}^n$
spanned by the columns of `spLpmaGUNetEval A d Z params`. -/
noncomputable def predictedCoarseSubspace {L n d₀ nc : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ)
    (params : SPLPMAGUNetParams L n d₀ nc) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (spLpmaGUNetEval A d Z params).mulVecLin

theorem predictedCoarseSubspace_def {L n d₀ nc : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ)
    (params : SPLPMAGUNetParams L n d₀ nc) :
    predictedCoarseSubspace A d Z params =
      LinearMap.range (spLpmaGUNetEval A d Z params).mulVecLin := rfl

theorem predictedCoarseSubspace_eq_span_cols {L n d₀ nc : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ)
    (params : SPLPMAGUNetParams L n d₀ nc) :
    predictedCoarseSubspace A d Z params =
      Submodule.span ℝ (Set.range (spLpmaGUNetEval A d Z params).transpose) :=
  Matrix.range_mulVecLin _

theorem finrank_predictedCoarseSubspace_le {L n d₀ nc : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ)
    (params : SPLPMAGUNetParams L n d₀ nc) :
    Module.finrank ℝ (predictedCoarseSubspace A d Z params) ≤ nc := by
  rw [predictedCoarseSubspace]
  simpa using LinearMap.finrank_range_le (spLpmaGUNetEval A d Z params).mulVecLin

/-! ### Concrete Non-Degenerate Evaluation Witness -/

/-- Three-node 1D Darcy / Poisson subdomain stiffness matrix with signed off-diagonal couplings. -/
def witnessAdj : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]

/-- Partition-of-unity vertex multiplicity vector on the three-node witness subdomain. -/
def witnessDeg : Fin 3 → ℝ := ![1, 1, 2]

/-- Three-attribute node feature matrix encoding boundary indicator, $d_v$, and $s_v$. -/
def witnessFeatures : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 1, 0], ![1, 2, 1]]

/-- `witnessAdj` is symmetric and strictly positive definite on $\mathbb{R}^3$. -/
theorem posDef_witnessAdj : witnessAdj.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [witnessAdj]
  · have hquad : star x ⬝ᵥ (witnessAdj *ᵥ x) =
        x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + x 2 ^ 2 := by
      simp [witnessAdj, Fin.sum_univ_three, Matrix.mulVec, dotProduct]; ring
    rw [hquad]; by_contra hle
    have sq0 := sq_nonneg (x 0); have sq1 := sq_nonneg (x 0 - x 1)
    have sq2 := sq_nonneg (x 1 - x 2); have sq3 := sq_nonneg (x 2)
    have hx0 : x 0 = 0 := by nlinarith
    have hx10 : x 0 - x 1 = 0 := by nlinarith
    have hx2 : x 2 = 0 := by nlinarith
    exact hx (by ext i; fin_cases i <;> simp <;> linarith)

theorem witnessAdj_neighbors_nonempty (i : Fin 3) :
    (posNeighborFinset witnessAdj i).Nonempty ∧ (negNeighborFinset witnessAdj i).Nonempty := by
  fin_cases i
  · exact ⟨⟨0, by simp [witnessAdj]⟩, ⟨1, by simp [witnessAdj]⟩⟩
  · exact ⟨⟨1, by simp [witnessAdj]⟩, ⟨0, by simp [witnessAdj]⟩⟩
  · exact ⟨⟨2, by simp [witnessAdj]⟩, ⟨1, by simp [witnessAdj]⟩⟩

/-- Concrete depth-$1$ (`3 → 2` node coarsening, $d_0 = 2$ channels, $n_c = 1$ coarse mode)
SP-LPMA GUNet parameter configuration with nonzero weights in every layer. -/
noncomputable def witnessParams : SPLPMAGUNetParams 1 3 2 1 where
  preproc := { wPre := Matrix.of ![![1, -1], ![0, 1], ![1, 0]], bPre := ![0, 0] }
  α := 1 / 2
  β := 1
  steps := 1
  unet := GraphUNetArch.level (L := 0) (n := 3) (k := 2)
    (nHeadEnc := 2) (dHeadEnc := 1) (nHeadDec := 2) (dHeadDec := 1) (by decide)
    { heads := fun h ↦
        { weight := if h.val = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
          attnVec := ![1], γPos := 1, γNeg := 1 }
      wPool := ![1, -1] }
    (GraphUNetArch.bottleneck { wFc := 1, bFc := ![1, 0] })
    { wSkip := Matrix.fromRows 1 1, wGate := 1, bGate := ![0, 0]
      heads := fun h ↦
        { weight := if h.val = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
          attnVec := ![1], γPos := 1, γNeg := 1 } }
  wOut := Matrix.of ![![1], ![1]]
  bOut := ![3]

theorem one_lt_spLpmaGUNetEval_witness (i : Fin 3) :
    1 < spLpmaGUNetEval witnessAdj witnessDeg witnessFeatures witnessParams i 0 := by
  let S := normalizedGraphAdj witnessDeg witnessAdj
  let H₀ := featureInit witnessFeatures witnessParams.preproc.wPre witnessParams.preproc.bPre
  let H_in := spectralLowPassFrontend S H₀ witnessParams.α witnessParams.β witnessParams.steps
  let H_dec := graphUNetEval witnessParams.unet witnessAdj H_in
  have h0 : -1 < H_dec i 0 := by
    simpa [H_dec, witnessParams] using neg_one_lt_graphUNetEval_level (L := 0) (n := 3) (k := 2)
      (nHeadEnc := 2) (dHeadEnc := 1) (nHeadDec := 2) (dHeadDec := 1)
      (by decide) _ _ _ witnessAdj H_in i 0
  have h1 : -1 < H_dec i 1 := by
    simpa [H_dec, witnessParams] using neg_one_lt_graphUNetEval_level (L := 0) (n := 3) (k := 2)
      (nHeadEnc := 2) (dHeadEnc := 1) (nHeadDec := 2) (dHeadDec := 1)
      (by decide) _ _ _ witnessAdj H_in i 1
  have hout : spLpmaGUNetEval witnessAdj witnessDeg witnessFeatures witnessParams i 0 =
      H_dec i 0 + H_dec i 1 + 3 := by
    change linearReadout H_dec witnessParams.wOut witnessParams.bOut i 0 = _
    simp [linearReadout, rowAffine, witnessParams, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

/-- The concrete depth-$1$ SP-LPMA GUNet witness produces a nontrivial proper coarse subspace of
$\mathbb{R}^3$. -/
theorem nontrivial_witnessCoarseSubspace :
    predictedCoarseSubspace witnessAdj witnessDeg witnessFeatures witnessParams ≠ ⊥ ∧
      predictedCoarseSubspace witnessAdj witnessDeg witnessFeatures witnessParams ≠ ⊤ := by
  constructor
  · intro hbot
    let v := (spLpmaGUNetEval witnessAdj witnessDeg witnessFeatures witnessParams).mulVecLin ![1]
    have hv_mem :
        v ∈ predictedCoarseSubspace witnessAdj witnessDeg witnessFeatures witnessParams :=
      ⟨![1], rfl⟩
    rw [hbot, Submodule.mem_bot] at hv_mem
    have hv0 : v 0 = 0 := congrFun hv_mem 0
    have hv_pos : 1 < v 0 := by
      simpa [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
        one_lt_spLpmaGUNetEval_witness 0
    linarith
  · intro htop
    have hle := finrank_predictedCoarseSubspace_le
      witnessAdj witnessDeg witnessFeatures witnessParams
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle; omega

/-- The concrete depth-$1$ SP-LPMA GUNet witness coarse subspace has exact rank $1$. -/
theorem finrank_witnessCoarseSubspace :
    Module.finrank ℝ
      (predictedCoarseSubspace witnessAdj witnessDeg witnessFeatures witnessParams) = 1 := by
  have hle := finrank_predictedCoarseSubspace_le
    witnessAdj witnessDeg witnessFeatures witnessParams
  have hne0 : Module.finrank ℝ
      (predictedCoarseSubspace witnessAdj witnessDeg witnessFeatures witnessParams) ≠ 0 := by
    rw [ne_eq, Submodule.finrank_eq_zero]; exact nontrivial_witnessCoarseSubspace.1
  omega

end Papers.arxiv_2603_26149
