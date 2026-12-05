module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roderich Wallrath, "Transformer-Based Flow Shop
Scheduling Using MILP-Generated Training Data", arXiv:2608.29690 (v1),
https://arxiv.org/abs/2608.29690v1. Original paper copyright (c) 2026 Roderich Wallrath, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bidirectional Prefix Transformer Architecture and Padding Invariance

Formalization of the decoder-only Transformer architecture with padding-masked bidirectional
self-attention, learned relative position bias, GELU position-wise feed-forward network, residual
connections, layer normalization, and last-token softmax head from Section 3.1, Section 4, and
Appendix A of Roderich Wallrath, *Transformer-Based Flow Shop Scheduling Using MILP-Generated
Training Data* (`arXiv:2608.29690v1`).

## Main declarations

All declarations reside in the `Papers.arxiv_2608_29690` namespace:

- **Token embeddings, projections, and relative-bias attention**: `embedTokens`, `linProj`,
  `relPosOffset`, `relPosOffset_add_right`, `relBias_shift_int`, `relAttentionScore`,
  `relAttentionScore_shift`, `maskedAttentionWeight`, `maskedAttentionWeight_eq_zero_of_not_mem`,
  `sum_maskedAttentionWeight`, `isSimplexWeightOn_maskedAttentionWeight`, `maskedSelfAttention`,
  `maskedSelfAttention_eq_of_eqOn`, `maskedMultiHeadAttention`,
  `maskedMultiHeadAttention_eq_of_eqOn`.
- **GELU feed-forward network and layer normalization**: `gelu`, `gelu_zero`, `gelu_sub_gelu_neg`,
  `gelu_pos_of_pos`, `positionwiseFFN`, `vecMean`, `vecVar`, `layerNorm`, `layerNorm_add_const`,
  `sum_layerNorm_one_zero`, `vecMean_layerNorm_one_zero`, `layerNorm_zero_const_mul`,
  `vecVar_layerNorm_zero_one_zero`, `layerNorm_one_zero_sq_le`.
- **Stacked `L`-layer Transformer and study dimensions**: `TransformerLayerParams`,
  `transformerBlock`, `transformerStack`, `nextTokenLogits`, `nextTokenDist`,
  `nextTokenLogits_eq_of_eqOn`, `nextTokenDist_eq_of_eqOn`,
  `isSimplexWeightOn_nextTokenDist`, `TransformerHyperparams`, `studyTransformerDims`,
  `studyTransformer_padding_invariant_and_simplex`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.29690v1`):
- Section 3.1 and Appendix A: token
  embedding $\mathbb{R}^{|\mathcal{V}|} \to \mathbb{R}^{d_{\mathrm{model}}}$, $L = 4$ layers,
  $H = 8$ heads, padding-masked scaled dot-product self-attention with learned relative position
  bias, GELU FFN ($d_{\mathrm{ff}} = 256$), residual connections + layer normalization, and
  last-token softmax head.
- Section 4: study dimensions $(L, H, d_{\mathrm{model}}, d_k,
  d_{\mathrm{ff}}, |\mathcal{V}|) = (4, 8, 128, 16, 256, 152)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29690

/-! ### 1. Token embeddings, linear projections, and relative-bias masked self-attention -/

section EmbeddingAndLinear

/-- Embed a token sequence `xs : Fin T → V` into `Fin T → Fin d_model → ℝ` via `emb`. -/
def embedTokens {V : Type*} {T d_model : ℕ} (emb : V → Fin d_model → ℝ)
    (xs : Fin T → V) : Fin T → Fin d_model → ℝ := fun i ↦ emb (xs i)

lemma embedTokens_def {V : Type*} {T d_model : ℕ} (emb : V → Fin d_model → ℝ) (xs : Fin T → V) :
    embedTokens emb xs = fun i ↦ emb (xs i) := rfl

@[simp, grind =] lemma embedTokens_apply {V : Type*} {T d_model : ℕ} (emb : V → Fin d_model → ℝ)
    (xs : Fin T → V) (i : Fin T) : embedTokens emb xs i = emb (xs i) := rfl

/-- Token embeddings agree on `validPos` whenever the input sequences agree on `validPos`. -/
theorem embedTokens_eqOn {V : Type*} {T d_model : ℕ} (emb : V → Fin d_model → ℝ)
    {validPos : Finset (Fin T)} {xs₁ xs₂ : Fin T → V} (hxs : Set.EqOn xs₁ xs₂ validPos) :
    Set.EqOn (embedTokens emb xs₁) (embedTokens emb xs₂) validPos :=
  fun _ hi ↦ congrArg emb (hxs hi)

/-- Row-vector linear projection $(x^\top W)_m = \sum_{d} x_d W_{d, m}$. -/
def linProj {d_in d_out : ℕ} (W : Fin d_in → Fin d_out → ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  fun m ↦ ∑ d : Fin d_in, x d * W d m

lemma linProj_def {d_in d_out : ℕ} (W : Fin d_in → Fin d_out → ℝ) (x : Fin d_in → ℝ) :
    linProj W x = fun m ↦ ∑ d : Fin d_in, x d * W d m := rfl

@[simp, grind =] lemma linProj_apply {d_in d_out : ℕ} (W : Fin d_in → Fin d_out → ℝ)
    (x : Fin d_in → ℝ) (m : Fin d_out) : linProj W x m = ∑ d : Fin d_in, x d * W d m := rfl

/-- Signed relative position offset `(i : ℤ) - (j : ℤ)` between sequence indices `i` and `j`. -/
def relPosOffset (i j : ℕ) : ℤ := (i : ℤ) - (j : ℤ)

lemma relPosOffset_def (i j : ℕ) : relPosOffset i j = (i : ℤ) - (j : ℤ) := rfl

/-- Shift invariance of `relPosOffset` under simultaneous translation by `δ : ℕ`. -/
@[simp, grind =] theorem relPosOffset_add_right (i j δ : ℕ) :
    relPosOffset (i + δ) (j + δ) = relPosOffset i j := by
  simp only [relPosOffset_def, Nat.cast_add]; ring

/-- Shift invariance of any learned relative position bias under `(i + δ) - (j + δ) = i - j`. -/
theorem relBias_shift_int (relBias : ℤ → ℝ) (i j δ : ℤ) :
    relBias ((i + δ) - (j + δ)) = relBias (i - j) :=
  congrArg relBias (add_sub_add_right_eq_sub i j δ)

end EmbeddingAndLinear

section SingleHeadAttention

variable {T d_model d_k : ℕ}
  (WQ WK : Fin d_model → Fin d_k → ℝ) (WV : Fin d_model → Fin d_k → ℝ) (relBias : ℤ → ℝ)

/-- Scaled dot-product attention score $(\sqrt{d_k})^{-1} \langle X_i W_Q, X_j W_K \rangle +
\mathrm{relBias}(i - j)$ with learned relative position bias. -/
noncomputable def relAttentionScore (X : Fin T → Fin d_model → ℝ) (i j : Fin T) : ℝ :=
  (Real.sqrt (d_k : ℝ))⁻¹ * (∑ m : Fin d_k, linProj WQ (X i) m * linProj WK (X j) m) +
    relBias ((i : ℤ) - (j : ℤ))

lemma relAttentionScore_def (X : Fin T → Fin d_model → ℝ) (i j : Fin T) :
    relAttentionScore WQ WK relBias X i j =
      (Real.sqrt (d_k : ℝ))⁻¹ * (∑ m : Fin d_k, linProj WQ (X i) m * linProj WK (X j) m) +
        relBias ((i : ℤ) - (j : ℤ)) := rfl

/-- Translation equivariance of `relAttentionScore` under index shift `δ`. -/
theorem relAttentionScore_shift {T₁ T₂ : ℕ}
    (X₁ : Fin T₁ → Fin d_model → ℝ) (X₂ : Fin T₂ → Fin d_model → ℝ)
    {i j δ : ℕ} (hi₁ : i < T₁) (hj₁ : j < T₁) (hi₂ : i + δ < T₂) (hj₂ : j + δ < T₂)
    (hXi : X₂ ⟨i + δ, hi₂⟩ = X₁ ⟨i, hi₁⟩) (hXj : X₂ ⟨j + δ, hj₂⟩ = X₁ ⟨j, hj₁⟩) :
    relAttentionScore WQ WK relBias X₂ ⟨i + δ, hi₂⟩ ⟨j + δ, hj₂⟩ =
      relAttentionScore WQ WK relBias X₁ ⟨i, hi₁⟩ ⟨j, hj₁⟩ := by
  simp only [relAttentionScore_def, hXi, hXj, Nat.cast_add]; rw [relBias_shift_int relBias]

/-- Padding-masked bidirectional self-attention weight normalizing `relAttentionScore` via
`Finset.softmax` over `validPos` and assigning `0` outside `validPos`. -/
noncomputable def maskedAttentionWeight (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) (i j : Fin T) : ℝ :=
  if j ∈ validPos then validPos.softmax (relAttentionScore WQ WK relBias X i) j else 0

lemma maskedAttentionWeight_def (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) (i j : Fin T) :
    maskedAttentionWeight WQ WK relBias validPos X i j =
      if j ∈ validPos then validPos.softmax (relAttentionScore WQ WK relBias X i) j else 0 := rfl

@[grind =] lemma maskedAttentionWeight_of_mem {validPos : Finset (Fin T)}
    (X : Fin T → Fin d_model → ℝ) (i : Fin T) {j : Fin T} (hj : j ∈ validPos) :
    maskedAttentionWeight WQ WK relBias validPos X i j =
      validPos.softmax (relAttentionScore WQ WK relBias X i) j := by
  simp [maskedAttentionWeight_def, hj]

/-- Zero-padding-leakage for attention weights: padded key positions `j ∉ validPos` receive `0`. -/
@[simp, grind =] theorem maskedAttentionWeight_eq_zero_of_not_mem {validPos : Finset (Fin T)}
    (X : Fin T → Fin d_model → ℝ) (i : Fin T) {j : Fin T} (hj : j ∉ validPos) :
    maskedAttentionWeight WQ WK relBias validPos X i j = 0 := by
  simp [maskedAttentionWeight_def, hj]

/-- Masked attention weights are everywhere nonnegative. -/
theorem maskedAttentionWeight_nonneg (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) (i j : Fin T) :
    0 ≤ maskedAttentionWeight WQ WK relBias validPos X i j := by
  by_cases hj : j ∈ validPos
  · rw [maskedAttentionWeight_of_mem WQ WK relBias X i hj]; exact validPos.softmax_nonneg _ j
  · rw [maskedAttentionWeight_eq_zero_of_not_mem WQ WK relBias X i hj]

/-- Every non-padding key position `j ∈ validPos` receives strictly positive attention weight. -/
theorem maskedAttentionWeight_pos_of_mem {validPos : Finset (Fin T)}
    (X : Fin T → Fin d_model → ℝ) (i : Fin T) {j : Fin T} (hj : j ∈ validPos) :
    0 < maskedAttentionWeight WQ WK relBias validPos X i j := by
  rw [maskedAttentionWeight_of_mem WQ WK relBias X i hj]; exact validPos.softmax_pos ⟨j, hj⟩ _ j

/-- Masked attention weights sum to `1` over `validPos` whenever `validPos` is nonempty. -/
@[simp, grind =] theorem sum_validPos_maskedAttentionWeight {validPos : Finset (Fin T)}
    (hvalid : validPos.Nonempty) (X : Fin T → Fin d_model → ℝ) (i : Fin T) :
    ∑ j ∈ validPos, maskedAttentionWeight WQ WK relBias validPos X i j = 1 :=
  (Finset.sum_congr rfl fun _ hj ↦ maskedAttentionWeight_of_mem WQ WK relBias X i hj).trans
    (validPos.sum_softmax hvalid _)

/-- Simplex normalization over `Fin T`: when `validPos` is nonempty, masked attention weights sum
to `1` across all positions `j : Fin T`. -/
theorem sum_maskedAttentionWeight {validPos : Finset (Fin T)} (hvalid : validPos.Nonempty)
    (X : Fin T → Fin d_model → ℝ) (i : Fin T) :
    ∑ j : Fin T, maskedAttentionWeight WQ WK relBias validPos X i j = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ validPos)
    (fun j _ hj ↦ maskedAttentionWeight_eq_zero_of_not_mem WQ WK relBias X i hj)]
  exact sum_validPos_maskedAttentionWeight WQ WK relBias hvalid X i

/-- When `validPos` is nonempty, `maskedAttentionWeight` forms a probability simplex weight on both
`validPos` and `Finset.univ`. -/
theorem isSimplexWeightOn_maskedAttentionWeight {validPos : Finset (Fin T)}
    (hvalid : validPos.Nonempty) (X : Fin T → Fin d_model → ℝ) (i : Fin T) :
    validPos.IsSimplexWeightOn (maskedAttentionWeight WQ WK relBias validPos X i) ∧
      (Finset.univ : Finset (Fin T)).IsSimplexWeightOn
        (maskedAttentionWeight WQ WK relBias validPos X i) :=
  ⟨⟨fun j _ ↦ maskedAttentionWeight_nonneg WQ WK relBias validPos X i j,
      sum_validPos_maskedAttentionWeight WQ WK relBias hvalid X i⟩,
    ⟨fun j _ ↦ maskedAttentionWeight_nonneg WQ WK relBias validPos X i j,
      sum_maskedAttentionWeight WQ WK relBias hvalid X i⟩⟩

/-- Padding invariance of `maskedAttentionWeight` at valid query positions `i ∈ validPos`. -/
theorem maskedAttentionWeight_eq_of_eqOn {validPos : Finset (Fin T)}
    {X₁ X₂ : Fin T → Fin d_model → ℝ} (hX : Set.EqOn X₁ X₂ validPos)
    {i : Fin T} (hi : i ∈ validPos) (j : Fin T) :
    maskedAttentionWeight WQ WK relBias validPos X₁ i j =
      maskedAttentionWeight WQ WK relBias validPos X₂ i j := by
  by_cases hj : j ∈ validPos
  · rw [maskedAttentionWeight_of_mem WQ WK relBias X₁ i hj,
      maskedAttentionWeight_of_mem WQ WK relBias X₂ i hj,
      Finset.softmax_apply, Finset.softmax_apply]
    have hscore : ∀ r ∈ validPos,
        relAttentionScore WQ WK relBias X₁ i r = relAttentionScore WQ WK relBias X₂ i r :=
      fun r hr ↦ by simp only [relAttentionScore_def, hX hi, hX hr]
    rw [hscore j hj]; congr 1
    exact Finset.sum_congr rfl fun r hr ↦ congrArg Real.exp (hscore r hr)
  · rw [maskedAttentionWeight_eq_zero_of_not_mem WQ WK relBias X₁ i hj,
      maskedAttentionWeight_eq_zero_of_not_mem WQ WK relBias X₂ i hj]

/-- Single-head bidirectional masked self-attention over `Fin T`. -/
noncomputable def maskedSelfAttention (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) : Fin T → Fin d_k → ℝ :=
  fun i m ↦ ∑ j : Fin T, maskedAttentionWeight WQ WK relBias validPos X i j * linProj WV (X j) m

lemma maskedSelfAttention_def (validPos : Finset (Fin T)) (X : Fin T → Fin d_model → ℝ) :
    maskedSelfAttention WQ WK WV relBias validPos X =
      fun i m ↦ ∑ j : Fin T,
        maskedAttentionWeight WQ WK relBias validPos X i j * linProj WV (X j) m := rfl

@[simp, grind =] lemma maskedSelfAttention_apply (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) (i : Fin T) (m : Fin d_k) :
    maskedSelfAttention WQ WK WV relBias validPos X i m =
      ∑ j : Fin T, maskedAttentionWeight WQ WK relBias validPos X i j * linProj WV (X j) m := rfl

/-- `maskedSelfAttention` restricts identically to a sum over `validPos`. -/
theorem maskedSelfAttention_eq_sum_validPos (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) (i : Fin T) (m : Fin d_k) :
    maskedSelfAttention WQ WK WV relBias validPos X i m =
      ∑ j ∈ validPos, maskedAttentionWeight WQ WK relBias validPos X i j * linProj WV (X j) m := by
  rw [maskedSelfAttention_apply, ← Finset.sum_subset (Finset.subset_univ validPos)]
  intro j _ hj; rw [maskedAttentionWeight_eq_zero_of_not_mem WQ WK relBias X i hj, zero_mul]

/-- Zero-padding-leakage for single-head attention: modifying `X` outside `validPos` leaves
`maskedSelfAttention` identically unchanged at all `i ∈ validPos`. -/
theorem maskedSelfAttention_eq_of_eqOn {validPos : Finset (Fin T)}
    {X₁ X₂ : Fin T → Fin d_model → ℝ} (hX : Set.EqOn X₁ X₂ validPos) :
    Set.EqOn (maskedSelfAttention WQ WK WV relBias validPos X₁)
      (maskedSelfAttention WQ WK WV relBias validPos X₂) validPos := by
  intro i hi; ext m
  rw [maskedSelfAttention_eq_sum_validPos, maskedSelfAttention_eq_sum_validPos]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [maskedAttentionWeight_eq_of_eqOn WQ WK relBias hX hi j, hX hj]

end SingleHeadAttention

section MultiHeadAttention

variable {T H d_model d_k : ℕ}
  (WQ WK WV : Fin H → Fin d_model → Fin d_k → ℝ) (relBias : Fin H → ℤ → ℝ)
  (WO : Fin H → Fin d_k → Fin d_model → ℝ)

/-- Multi-head bidirectional masked self-attention with `H` heads and output projection `WO`. -/
noncomputable def maskedMultiHeadAttention (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) : Fin T → Fin d_model → ℝ :=
  fun i d ↦ ∑ h : Fin H, ∑ m : Fin d_k,
    maskedSelfAttention (WQ h) (WK h) (WV h) (relBias h) validPos X i m * WO h m d

lemma maskedMultiHeadAttention_def (validPos : Finset (Fin T)) (X : Fin T → Fin d_model → ℝ) :
    maskedMultiHeadAttention WQ WK WV relBias WO validPos X =
      fun i d ↦ ∑ h : Fin H, ∑ m : Fin d_k,
        maskedSelfAttention (WQ h) (WK h) (WV h) (relBias h) validPos X i m * WO h m d := rfl

@[simp, grind =] lemma maskedMultiHeadAttention_apply (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) (i : Fin T) (d : Fin d_model) :
    maskedMultiHeadAttention WQ WK WV relBias WO validPos X i d =
      ∑ h : Fin H, ∑ m : Fin d_k,
        maskedSelfAttention (WQ h) (WK h) (WV h) (relBias h) validPos X i m * WO h m d := rfl

/-- Zero-padding-leakage for multi-head attention: modifying `X` outside `validPos` leaves
`maskedMultiHeadAttention` identically unchanged at all `i ∈ validPos`. -/
theorem maskedMultiHeadAttention_eq_of_eqOn {validPos : Finset (Fin T)}
    {X₁ X₂ : Fin T → Fin d_model → ℝ} (hX : Set.EqOn X₁ X₂ validPos) :
    Set.EqOn (maskedMultiHeadAttention WQ WK WV relBias WO validPos X₁)
      (maskedMultiHeadAttention WQ WK WV relBias WO validPos X₂) validPos := by
  intro i hi; ext d; simp only [maskedMultiHeadAttention_apply]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [congrFun (maskedSelfAttention_eq_of_eqOn (WQ h) (WK h) (WV h) (relBias h) hX hi) m]

end MultiHeadAttention

/-! ### 2. Exact GELU activation, position-wise FFN, and layer normalization -/

section FeedForward

/-- Exact Gaussian Error Linear Unit
$\mathrm{GELU}(x) = x \bigl(\tfrac{1}{2} + \tfrac{1}{\sqrt{2\pi}}
\int_0^x e^{-t^2 / 2}\,\mathrm{d}t\bigr)$. -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * ((1 : ℝ) / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2))

lemma gelu_def (x : ℝ) :
    gelu x = x * ((1 : ℝ) / 2 +
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)) := rfl

/-- `gelu` vanishes at the origin. -/
@[simp, grind =] theorem gelu_zero : gelu 0 = 0 := by simp [gelu_def]

private lemma integral_exp_neg_sq_div_two_neg (x : ℝ) :
    (∫ t in (0 : ℝ)..(-x), Real.exp (-t ^ 2 / 2)) =
      -∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
  simp only [neg_sq, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm (-x) (0 : ℝ), ← hcomp]

/-- Odd-part identity $\mathrm{GELU}(x) - \mathrm{GELU}(-x) = x$. -/
theorem gelu_sub_gelu_neg (x : ℝ) : gelu x - gelu (-x) = x := by
  rw [gelu_def, gelu_def, integral_exp_neg_sq_div_two_neg x]; ring

/-- `gelu x` is strictly positive for every `x > 0`. -/
theorem gelu_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x := by
  rw [gelu_def]
  have hint : 0 ≤ ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hx.le fun t _ ↦ Real.exp_nonneg _
  have hterm : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hint
  nlinarith

variable {d_model d_ff : ℕ}
  (W1 : Fin d_model → Fin d_ff → ℝ) (b1 : Fin d_ff → ℝ)
  (W2 : Fin d_ff → Fin d_model → ℝ) (b2 : Fin d_model → ℝ)

/-- Two-layer position-wise FFN $\mathrm{FFN}(x) = \mathrm{GELU}(x W_1 + b_1) W_2 + b_2$. -/
noncomputable def positionwiseFFN (x : Fin d_model → ℝ) : Fin d_model → ℝ :=
  fun d ↦ (∑ k : Fin d_ff, gelu (linProj W1 x k + b1 k) * W2 k d) + b2 d

lemma positionwiseFFN_def (x : Fin d_model → ℝ) :
    positionwiseFFN W1 b1 W2 b2 x =
      fun d ↦ (∑ k : Fin d_ff, gelu (linProj W1 x k + b1 k) * W2 k d) + b2 d := rfl

@[simp, grind =] lemma positionwiseFFN_apply (x : Fin d_model → ℝ) (d : Fin d_model) :
    positionwiseFFN W1 b1 W2 b2 x d =
      (∑ k : Fin d_ff, gelu (linProj W1 x k + b1 k) * W2 k d) + b2 d := rfl

end FeedForward

section LayerNorm

variable {d : ℕ}

/-- Coordinate mean $\frac{1}{d} \sum_{i=0}^{d-1} v_i$ of `v : Fin d → ℝ` (`0` when `d = 0`). -/
noncomputable def vecMean (v : Fin d → ℝ) : ℝ := (∑ i : Fin d, v i) / (d : ℝ)

lemma vecMean_def (v : Fin d → ℝ) : vecMean v = (∑ i : Fin d, v i) / (d : ℝ) := rfl

private lemma vecMean_add_const (hd : 0 < d) (v : Fin d → ℝ) (c : ℝ) :
    vecMean (fun i ↦ v i + c) = vecMean v + c := by
  rw [vecMean_def, vecMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

private lemma vecMean_const_mul (a : ℝ) (v : Fin d → ℝ) :
    vecMean (fun i ↦ a * v i) = a * vecMean v := by
  rw [vecMean_def, vecMean_def, ← Finset.mul_sum, mul_div_assoc]

/-- Coordinate variance $\frac{1}{d} \sum_{i=0}^{d-1} (v_i - \bar{v})^2$ (`0` when `d = 0`). -/
noncomputable def vecVar (v : Fin d → ℝ) : ℝ := (∑ i : Fin d, (v i - vecMean v) ^ 2) / (d : ℝ)

lemma vecVar_def (v : Fin d → ℝ) : vecVar v = (∑ i : Fin d, (v i - vecMean v) ^ 2) / (d : ℝ) := rfl

/-- Coordinate variance `vecVar v` is nonnegative for every `v : Fin d → ℝ`. -/
theorem vecVar_nonneg (v : Fin d → ℝ) : 0 ≤ vecVar v :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg d)

private lemma vecVar_add_const (hd : 0 < d) (v : Fin d → ℝ) (c : ℝ) :
    vecVar (fun i ↦ v i + c) = vecVar v := by
  rw [vecVar_def, vecVar_def, vecMean_add_const hd]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecVar_const_mul (a : ℝ) (v : Fin d → ℝ) :
    vecVar (fun i ↦ a * v i) = a ^ 2 * vecVar v := by
  rw [vecVar_def, vecVar_def, vecMean_const_mul]
  have hsq : (∑ i : Fin d, (a * v i - a * vecMean v) ^ 2) =
      a ^ 2 * ∑ i : Fin d, (v i - vecMean v) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, mul_div_assoc]

/-- Layer normalization of `v : Fin d → ℝ` with stabilizer `ε`, gain `γ`, and bias `β`. -/
noncomputable def layerNorm (ε : ℝ) (γ β : Fin d → ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ((v i - vecMean v) / Real.sqrt (vecVar v + ε)) * γ i + β i

lemma layerNorm_def (ε : ℝ) (γ β : Fin d → ℝ) (v : Fin d → ℝ) :
    layerNorm ε γ β v = fun i ↦ ((v i - vecMean v) / Real.sqrt (vecVar v + ε)) * γ i + β i := rfl

@[simp, grind =] lemma layerNorm_apply (ε : ℝ) (γ β : Fin d → ℝ) (v : Fin d → ℝ) (i : Fin d) :
    layerNorm ε γ β v i = ((v i - vecMean v) / Real.sqrt (vecVar v + ε)) * γ i + β i := rfl

/-- Constant-shift invariance of `layerNorm` for `0 < d`. -/
theorem layerNorm_add_const (hd : 0 < d) (ε : ℝ) (γ β : Fin d → ℝ) (v : Fin d → ℝ) (c : ℝ) :
    layerNorm ε γ β (fun i ↦ v i + c) = layerNorm ε γ β v := by
  ext i; rw [layerNorm_apply, layerNorm_apply, vecMean_add_const hd, vecVar_add_const hd]; ring

/-- Unit-gain, zero-bias `layerNorm` has coordinate sum `0` whenever `0 < d`. -/
theorem sum_layerNorm_one_zero (hd : 0 < d) (ε : ℝ) (v : Fin d → ℝ) :
    ∑ i : Fin d, layerNorm ε 1 0 v i = 0 := by
  simp only [layerNorm_apply, Pi.one_apply, mul_one, Pi.zero_apply, add_zero]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    vecMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'), sub_self, zero_div]

/-- Unit-gain, zero-bias `layerNorm` has coordinate mean `0` whenever `0 < d`. -/
theorem vecMean_layerNorm_one_zero (hd : 0 < d) (ε : ℝ) (v : Fin d → ℝ) :
    vecMean (layerNorm ε 1 0 v) = 0 := by rw [vecMean_def, sum_layerNorm_one_zero hd, zero_div]

/-- Positive-scale invariance of unregularized `layerNorm` (`ε = 0`) for `0 < a`. -/
theorem layerNorm_zero_const_mul {a : ℝ} (ha : 0 < a) (γ β : Fin d → ℝ) (v : Fin d → ℝ) :
    layerNorm 0 γ β (fun i ↦ a * v i) = layerNorm 0 γ β v := by
  ext i
  rw [layerNorm_apply, layerNorm_apply, vecMean_const_mul, vecVar_const_mul, add_zero, add_zero,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, ← mul_sub, mul_div_mul_left _ _ ha.ne']

/-- Unit-variance normalization: when `0 < d` and `0 < vecVar v`,
`vecVar (layerNorm 0 1 0 v) = 1`. -/
theorem vecVar_layerNorm_zero_one_zero (hd : 0 < d) {v : Fin d → ℝ} (hv : 0 < vecVar v) :
    vecVar (layerNorm 0 1 0 v) = 1 := by
  rw [vecVar_def, vecMean_layerNorm_one_zero hd]
  have hsq : ∀ i : Fin d, (layerNorm 0 1 0 v i - 0) ^ 2 = (v i - vecMean v) ^ 2 / vecVar v := by
    intro i; rw [sub_zero, layerNorm_apply, Pi.one_apply, Pi.zero_apply, mul_one, add_zero,
      add_zero, div_pow, Real.sq_sqrt hv.le]
  simp_rw [hsq]; rw [← Finset.sum_div, div_right_comm, ← vecVar_def, div_self hv.ne']

/-- Uniform coordinate bound `(layerNorm ε 1 0 v i) ^ 2 ≤ d` for `0 < d` and `0 < ε`. -/
theorem layerNorm_one_zero_sq_le (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (v : Fin d → ℝ) (i : Fin d) :
    (layerNorm ε 1 0 v i) ^ 2 ≤ (d : ℝ) := by
  have hden : 0 < vecVar v + ε := add_pos_of_nonneg_of_pos (vecVar_nonneg v) hε
  rw [layerNorm_apply, Pi.one_apply, Pi.zero_apply, mul_one, add_zero, div_pow,
    Real.sq_sqrt hden.le, div_le_iff₀ hden]
  have hterm : (v i - vecMean v) ^ 2 ≤ ∑ j : Fin d, (v j - vecMean v) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j - vecMean v)) (Finset.mem_univ i)
  have hvar : ∑ j : Fin d, (v j - vecMean v) ^ 2 = (d : ℝ) * vecVar v := by
    rw [vecVar_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  nlinarith [vecVar_nonneg v]

end LayerNorm

/-! ### 3. Stacked `L`-layer Transformer, last-token projection, and study hyperparameters -/

section StackedTransformer

/-- Learnable parameters of a single post-LayerNorm Transformer block with `H` relative-position
attention heads of key/value dimension `d_k`, model width `d_model`, and FFN width `d_ff`. -/
@[ext] structure TransformerLayerParams (H d_model d_k d_ff : ℕ) where
  /-- Per-head query projections $W_Q^{(h)} \in \mathbb{R}^{d_{\mathrm{model}} \times d_k}$. -/
  wQ : Fin H → Fin d_model → Fin d_k → ℝ
  /-- Per-head key projections $W_K^{(h)} \in \mathbb{R}^{d_{\mathrm{model}} \times d_k}$. -/
  wK : Fin H → Fin d_model → Fin d_k → ℝ
  /-- Per-head value projections $W_V^{(h)} \in \mathbb{R}^{d_{\mathrm{model}} \times d_k}$. -/
  wV : Fin H → Fin d_model → Fin d_k → ℝ
  /-- Per-head learned relative position bias functions $\mathbb{Z} \to \mathbb{R}$. -/
  relBias : Fin H → ℤ → ℝ
  /-- Multi-head output projection $W_O \in \mathbb{R}^{H \times d_k \times d_{\mathrm{model}}}$. -/
  wO : Fin H → Fin d_k → Fin d_model → ℝ
  /-- First FFN weight matrix $W_1 \in \mathbb{R}^{d_{\mathrm{model}} \times d_{\mathrm{ff}}}$. -/
  wFF1 : Fin d_model → Fin d_ff → ℝ
  /-- First FFN bias vector $b_1 \in \mathbb{R}^{d_{\mathrm{ff}}}$. -/
  bFF1 : Fin d_ff → ℝ
  /-- Second FFN weight matrix $W_2 \in \mathbb{R}^{d_{\mathrm{ff}} \times d_{\mathrm{model}}}$. -/
  wFF2 : Fin d_ff → Fin d_model → ℝ
  /-- Second FFN bias vector $b_2 \in \mathbb{R}^{d_{\mathrm{model}}}$. -/
  bFF2 : Fin d_model → ℝ
  /-- Gain vector $\gamma_1$ of the post-attention layer normalization. -/
  gamma1 : Fin d_model → ℝ
  /-- Bias vector $\beta_1$ of the post-attention layer normalization. -/
  beta1 : Fin d_model → ℝ
  /-- Gain vector $\gamma_2$ of the post-FFN layer normalization. -/
  gamma2 : Fin d_model → ℝ
  /-- Bias vector $\beta_2$ of the post-FFN layer normalization. -/
  beta2 : Fin d_model → ℝ

section BlockAndStack

variable {T H d_model d_k d_ff : ℕ}

/-- Single Transformer block applying masked relative-bias multi-head self-attention + residual +
`layerNorm`, followed by `gelu` position-wise FFN + residual + `layerNorm`. -/
noncomputable def transformerBlock (ε : ℝ) (layer : TransformerLayerParams H d_model d_k d_ff)
    (validPos : Finset (Fin T)) (X : Fin T → Fin d_model → ℝ) : Fin T → Fin d_model → ℝ :=
  let U : Fin T → Fin d_model → ℝ := fun i ↦
    layerNorm ε layer.gamma1 layer.beta1
      (X i + maskedMultiHeadAttention layer.wQ layer.wK layer.wV layer.relBias layer.wO
        validPos X i)
  fun i ↦ layerNorm ε layer.gamma2 layer.beta2
    (U i + positionwiseFFN layer.wFF1 layer.bFF1 layer.wFF2 layer.bFF2 (U i))

lemma transformerBlock_def (ε : ℝ) (layer : TransformerLayerParams H d_model d_k d_ff)
    (validPos : Finset (Fin T)) (X : Fin T → Fin d_model → ℝ) :
    transformerBlock ε layer validPos X =
      let U : Fin T → Fin d_model → ℝ := fun i ↦
        layerNorm ε layer.gamma1 layer.beta1
          (X i + maskedMultiHeadAttention layer.wQ layer.wK layer.wV layer.relBias layer.wO
            validPos X i)
      fun i ↦ layerNorm ε layer.gamma2 layer.beta2
        (U i + positionwiseFFN layer.wFF1 layer.bFF1 layer.wFF2 layer.bFF2 (U i)) := rfl

/-- Padding invariance of `transformerBlock` across `validPos`. -/
theorem transformerBlock_eq_of_eqOn (ε : ℝ) (layer : TransformerLayerParams H d_model d_k d_ff)
    {validPos : Finset (Fin T)} {X₁ X₂ : Fin T → Fin d_model → ℝ}
    (hX : Set.EqOn X₁ X₂ validPos) :
    Set.EqOn (transformerBlock ε layer validPos X₁)
      (transformerBlock ε layer validPos X₂) validPos := by
  intro i hi
  have hmha :=
    maskedMultiHeadAttention_eq_of_eqOn layer.wQ layer.wK layer.wV layer.relBias layer.wO hX hi
  dsimp only [transformerBlock]; rw [hX hi, hmha]

/-- Sequentially apply a stack `layers` of Transformer blocks with shared mask `validPos`. -/
noncomputable def transformerStack (ε : ℝ) :
    List (TransformerLayerParams H d_model d_k d_ff) →
      Finset (Fin T) → (Fin T → Fin d_model → ℝ) → (Fin T → Fin d_model → ℝ)
  | [], _, X => X
  | layer :: rest, validPos, X =>
      transformerStack ε rest validPos (transformerBlock ε layer validPos X)

@[simp, grind =] lemma transformerStack_nil (ε : ℝ) (validPos : Finset (Fin T))
    (X : Fin T → Fin d_model → ℝ) :
    transformerStack ε ([] : List (TransformerLayerParams H d_model d_k d_ff)) validPos X = X := rfl

@[simp, grind =] lemma transformerStack_cons (ε : ℝ)
    (layer : TransformerLayerParams H d_model d_k d_ff)
    (rest : List (TransformerLayerParams H d_model d_k d_ff))
    (validPos : Finset (Fin T)) (X : Fin T → Fin d_model → ℝ) :
    transformerStack ε (layer :: rest) validPos X =
      transformerStack ε rest validPos (transformerBlock ε layer validPos X) := rfl

/-- Multi-layer padding invariance across an arbitrary stack `layers`. -/
theorem transformerStack_eq_of_eqOn (ε : ℝ)
    (layers : List (TransformerLayerParams H d_model d_k d_ff))
    {validPos : Finset (Fin T)} {X₁ X₂ : Fin T → Fin d_model → ℝ}
    (hX : Set.EqOn X₁ X₂ validPos) :
    Set.EqOn (transformerStack ε layers validPos X₁)
      (transformerStack ε layers validPos X₂) validPos := by
  induction layers generalizing X₁ X₂ with
  | nil => exact hX
  | cons layer rest ih => exact ih (transformerBlock_eq_of_eqOn ε layer hX)

private lemma transformerStack_sq_le (hd : 0 < d_model) {ε : ℝ} (hε : 0 < ε)
    (layers : List (TransformerLayerParams H d_model d_k d_ff)) (hne : layers ≠ [])
    (hln : ∀ l ∈ layers, l.gamma2 = 1 ∧ l.beta2 = 0)
    (validPos : Finset (Fin T)) (X : Fin T → Fin d_model → ℝ) (i : Fin T) (d : Fin d_model) :
    (transformerStack ε layers validPos X i d) ^ 2 ≤ (d_model : ℝ) := by
  induction layers generalizing X with
  | nil => exact (hne rfl).elim
  | cons l rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hg, hb⟩ := hln l (List.mem_cons_self ..)
      simp only [transformerStack_cons, transformerStack_nil, transformerBlock_def, hg, hb]
      exact layerNorm_one_zero_sq_le hd hε _ d
    | cons l₂ rest₂ =>
      rw [transformerStack_cons]
      exact ih (List.cons_ne_nil l₂ rest₂)
        (fun l' hl' ↦ hln l' (List.mem_cons_of_mem l hl')) _

end BlockAndStack

section OutputHead

variable {V : Type*} {T H d_model d_k d_ff : ℕ}
  (emb : V → Fin d_model → ℝ) (ε : ℝ) (layers : List (TransformerLayerParams H d_model d_k d_ff))
  (wOut : V → Fin d_model → ℝ) (bOut : V → ℝ)

/-- Next-token logits over `V` projecting the final hidden vector at `lastPos`. -/
noncomputable def nextTokenLogits (validPos : Finset (Fin T)) (lastPos : Fin T)
    (xs : Fin T → V) (v : V) : ℝ :=
  (∑ d : Fin d_model,
    transformerStack ε layers validPos (embedTokens emb xs) lastPos d * wOut v d) + bOut v

lemma nextTokenLogits_def (validPos : Finset (Fin T)) (lastPos : Fin T) (xs : Fin T → V) (v : V) :
    nextTokenLogits emb ε layers wOut bOut validPos lastPos xs v =
      (∑ d : Fin d_model,
        transformerStack ε layers validPos (embedTokens emb xs) lastPos d * wOut v d) + bOut v :=
  rfl

/-- End-to-end padding invariance of `nextTokenLogits` whenever `lastPos ∈ validPos`. -/
theorem nextTokenLogits_eq_of_eqOn {validPos : Finset (Fin T)} {lastPos : Fin T}
    (hlast : lastPos ∈ validPos) {xs₁ xs₂ : Fin T → V} (hxs : Set.EqOn xs₁ xs₂ validPos) :
    nextTokenLogits emb ε layers wOut bOut validPos lastPos xs₁ =
      nextTokenLogits emb ε layers wOut bOut validPos lastPos xs₂ := by
  ext v; simp only [nextTokenLogits_def,
    transformerStack_eq_of_eqOn ε layers (embedTokens_eqOn emb hxs) hlast]

/-- Next-token probability distribution applying `Finset.softmax` to `nextTokenLogits` over `vocab`
(and `0` outside `vocab`). -/
noncomputable def nextTokenDist (vocab : Finset V) (validPos : Finset (Fin T)) (lastPos : Fin T)
    (xs : Fin T → V) (v : V) : ℝ := by
  classical exact if v ∈ vocab then
    vocab.softmax (nextTokenLogits emb ε layers wOut bOut validPos lastPos xs) v else 0

lemma nextTokenDist_def (vocab : Finset V) (validPos : Finset (Fin T)) (lastPos : Fin T)
    (xs : Fin T → V) (v : V) :
    nextTokenDist emb ε layers wOut bOut vocab validPos lastPos xs v = by
      classical exact if v ∈ vocab then
        vocab.softmax (nextTokenLogits emb ε layers wOut bOut validPos lastPos xs) v else 0 := rfl

lemma nextTokenDist_of_mem {vocab : Finset V} (validPos : Finset (Fin T)) (lastPos : Fin T)
    (xs : Fin T → V) {v : V} (hv : v ∈ vocab) :
    nextTokenDist emb ε layers wOut bOut vocab validPos lastPos xs v =
      vocab.softmax (nextTokenLogits emb ε layers wOut bOut validPos lastPos xs) v := by
  classical simp [nextTokenDist_def, hv]

@[simp, grind =] lemma nextTokenDist_eq_zero_of_not_mem {vocab : Finset V}
    (validPos : Finset (Fin T)) (lastPos : Fin T) (xs : Fin T → V) {v : V} (hv : v ∉ vocab) :
    nextTokenDist emb ε layers wOut bOut vocab validPos lastPos xs v = 0 := by
  classical simp [nextTokenDist_def, hv]

/-- `nextTokenDist` is nonnegative at every token `v : V`. -/
theorem nextTokenDist_nonneg (vocab : Finset V) (validPos : Finset (Fin T)) (lastPos : Fin T)
    (xs : Fin T → V) (v : V) :
    0 ≤ nextTokenDist emb ε layers wOut bOut vocab validPos lastPos xs v := by
  classical
  by_cases hv : v ∈ vocab
  · rw [nextTokenDist_of_mem emb ε layers wOut bOut validPos lastPos xs hv]
    exact vocab.softmax_nonneg _ v
  · rw [nextTokenDist_eq_zero_of_not_mem emb ε layers wOut bOut validPos lastPos xs hv]

/-- Whenever `vocab` is nonempty, `nextTokenDist` is a probability simplex weight on `vocab`. -/
theorem isSimplexWeightOn_nextTokenDist {vocab : Finset V} (hvocab : vocab.Nonempty)
    (validPos : Finset (Fin T)) (lastPos : Fin T) (xs : Fin T → V) :
    vocab.IsSimplexWeightOn (nextTokenDist emb ε layers wOut bOut vocab validPos lastPos xs) :=
  ⟨fun v _ ↦ nextTokenDist_nonneg emb ε layers wOut bOut vocab validPos lastPos xs v,
    (Finset.sum_congr rfl fun _ hv ↦
      nextTokenDist_of_mem emb ε layers wOut bOut validPos lastPos xs hv).trans
      (vocab.sum_softmax hvocab _)⟩

/-- End-to-end padding invariance of `nextTokenDist` whenever `lastPos ∈ validPos`. -/
theorem nextTokenDist_eq_of_eqOn (vocab : Finset V) {validPos : Finset (Fin T)} {lastPos : Fin T}
    (hlast : lastPos ∈ validPos) {xs₁ xs₂ : Fin T → V} (hxs : Set.EqOn xs₁ xs₂ validPos) :
    nextTokenDist emb ε layers wOut bOut vocab validPos lastPos xs₁ =
      nextTokenDist emb ε layers wOut bOut vocab validPos lastPos xs₂ := by
  ext v; classical
  simp only [nextTokenDist_def, nextTokenLogits_eq_of_eqOn emb ε layers wOut bOut hlast hxs]

end OutputHead

/-- Architectural hyperparameter bundle recording layer count, head count, model width, key/value
dimension, feed-forward width, and vocabulary size. -/
@[ext] structure TransformerHyperparams where
  /-- Number $L$ of stacked Transformer blocks. -/
  numLayers : ℕ
  /-- Number $H$ of parallel attention heads per block. -/
  numHeads : ℕ
  /-- Token embedding and residual stream dimension $d_{\mathrm{model}}$. -/
  dModel : ℕ
  /-- Per-head query/key/value projection dimension $d_k$. -/
  dKey : ℕ
  /-- Position-wise feed-forward hidden dimension $d_{\mathrm{ff}}$. -/
  dFF : ℕ
  /-- Cardinality $|\mathcal{V}|$ of the operation-tuple vocabulary. -/
  vocabSize : ℕ

/-- Concrete Transformer dimensions from the computational study: $L = 4$, $H = 8$,
$d_{\mathrm{model}} = 128$, $d_k = 16$, $d_{\mathrm{ff}} = 256$, and $|\mathcal{V}| = 152$. -/
def studyTransformerDims : TransformerHyperparams := ⟨4, 8, 128, 16, 256, 152⟩

/-- Structural dimension relations of `studyTransformerDims` ($8 \cdot 16 = 128$, $256 = 2 \cdot
128$, $0 < 152$). -/
theorem studyTransformerDims_relations :
    studyTransformerDims.numHeads * studyTransformerDims.dKey = studyTransformerDims.dModel ∧
      studyTransformerDims.dFF = 2 * studyTransformerDims.dModel ∧
      0 < studyTransformerDims.vocabSize := by decide

/-- Non-degenerate end-to-end verification on `studyTransformerDims` over $T = 32$ and `Fin 152`:
there exists a 4-layer stack with non-zero embeddings, attention projections, FFN matrices, and
output head whose `nextTokenDist` is padding-invariant for every mask `validPos`, forms a
probability simplex weight on `Fin 152`, and separates distinct tokens. -/
theorem studyTransformer_padding_invariant_and_simplex :
    ∃ (emb : Fin studyTransformerDims.vocabSize → Fin studyTransformerDims.dModel → ℝ)
      (layers : List (TransformerLayerParams studyTransformerDims.numHeads
        studyTransformerDims.dModel studyTransformerDims.dKey studyTransformerDims.dFF))
      (wOut : Fin studyTransformerDims.vocabSize → Fin studyTransformerDims.dModel → ℝ)
      (bOut : Fin studyTransformerDims.vocabSize → ℝ),
      layers.length = studyTransformerDims.numLayers ∧
      emb ≠ 0 ∧ wOut ≠ 0 ∧ bOut ≠ 0 ∧
      (∀ (validPos : Finset (Fin 32)) (lastPos : Fin 32), lastPos ∈ validPos →
        ∀ xs₁ xs₂ : Fin 32 → Fin studyTransformerDims.vocabSize, Set.EqOn xs₁ xs₂ validPos →
          nextTokenDist emb (1e-5 : ℝ) layers wOut bOut Finset.univ validPos lastPos xs₁ =
            nextTokenDist emb (1e-5 : ℝ) layers wOut bOut Finset.univ validPos lastPos xs₂) ∧
      (∀ (validPos : Finset (Fin 32)) (lastPos : Fin 32)
        (xs : Fin 32 → Fin studyTransformerDims.vocabSize),
        (Finset.univ : Finset (Fin studyTransformerDims.vocabSize)).IsSimplexWeightOn
          (nextTokenDist emb (1e-5 : ℝ) layers wOut bOut Finset.univ validPos lastPos xs)) ∧
      (∀ (validPos : Finset (Fin 32)) (lastPos : Fin 32)
        (xs : Fin 32 → Fin studyTransformerDims.vocabSize),
        nextTokenDist emb (1e-5 : ℝ) layers wOut bOut Finset.univ validPos lastPos xs
          ⟨0, Nat.zero_lt_succ 151⟩ ≠
        nextTokenDist emb (1e-5 : ℝ) layers wOut bOut Finset.univ validPos lastPos xs
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 150)⟩) := by
  let emb : Fin 152 → Fin 128 → ℝ := fun v d ↦ if d.val = 0 then (v.val : ℝ) else 1
  let eyeProj : ∀ {a b : ℕ}, Fin a → Fin b → ℝ := fun i j ↦ if i.val = j.val then 1 else 0
  let layer0 : TransformerLayerParams 8 128 16 256 :=
    ⟨fun _ ↦ eyeProj, fun _ ↦ eyeProj, fun _ ↦ eyeProj, fun _ _ ↦ 0,
     fun _ ↦ eyeProj, eyeProj, 0, eyeProj, 0, 1, 0, 1, 0⟩
  let layers : List (TransformerLayerParams 8 128 16 256) := List.replicate 4 layer0
  let wOut : Fin 152 → Fin 128 → ℝ := fun v d ↦ if d.val = 0 then (v.val : ℝ) else 0
  let bOut : Fin 152 → ℝ := fun v ↦ 100 * (v.val : ℝ)
  have huniv : (Finset.univ : Finset (Fin 152)).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ 151⟩, Finset.mem_univ _⟩
  have hemb_ne : emb ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
    norm_num [emb] at h0
  have hwOut_ne : wOut ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
    norm_num [wOut] at h0
  have hbOut_ne : bOut ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨1, by decide⟩
    norm_num [bOut] at h0
  refine ⟨emb, layers, wOut, bOut, List.length_replicate, hemb_ne, hwOut_ne, hbOut_ne,
    fun _ _ hlast _ _ hxs ↦
      nextTokenDist_eq_of_eqOn emb (1e-5 : ℝ) layers wOut bOut Finset.univ hlast hxs,
    fun validPos lastPos xs ↦
      isSimplexWeightOn_nextTokenDist emb (1e-5 : ℝ) layers wOut bOut huniv validPos lastPos xs,
    fun validPos lastPos xs heq ↦ ?_⟩
  let univ152 : Finset (Fin 152) := Finset.univ
  let xs' : Fin 32 → Fin 152 := xs
  have heq' :
      nextTokenDist emb (1e-5 : ℝ) layers wOut bOut univ152 validPos lastPos xs'
        ⟨0, Nat.zero_lt_succ 151⟩ =
      nextTokenDist emb (1e-5 : ℝ) layers wOut bOut univ152 validPos lastPos xs'
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 150)⟩ := heq
  let z := nextTokenLogits emb (1e-5 : ℝ) layers wOut bOut validPos lastPos xs'
  rw [nextTokenDist_of_mem emb (1e-5 : ℝ) layers wOut bOut validPos lastPos xs' (Finset.mem_univ _),
    nextTokenDist_of_mem emb (1e-5 : ℝ) layers wOut bOut validPos lastPos xs' (Finset.mem_univ _)]
    at heq'
  have hlog := congrArg Real.log heq'
  rw [Finset.log_softmax huniv z, Finset.log_softmax huniv z] at hlog
  let h0Val : ℝ :=
    transformerStack (1e-5 : ℝ) layers validPos (embedTokens emb xs') lastPos ⟨0, by decide⟩
  have hsq : h0Val ^ 2 ≤ (128 : ℝ) := by
    simpa [h0Val] using transformerStack_sq_le (by decide : 0 < 128) (by norm_num : (0 : ℝ) < 1e-5)
      layers (by simp [layers]) (fun l hl ↦ by
        have h_eq : l = layer0 := List.eq_of_mem_replicate hl
        subst h_eq; exact ⟨rfl, rfl⟩)
      validPos (embedTokens emb xs') lastPos ⟨0, by decide⟩
  have hsum0 : ∑ d : Fin 128,
      transformerStack (1e-5 : ℝ) layers validPos (embedTokens emb xs') lastPos d *
        wOut ⟨0, by decide⟩ d = 0 :=
    Finset.sum_eq_zero fun d _ ↦ by simp [wOut]
  have hsum1 : ∑ d : Fin 128,
      transformerStack (1e-5 : ℝ) layers validPos (embedTokens emb xs') lastPos d *
        wOut ⟨1, by decide⟩ d = h0Val := by
    rw [Finset.sum_eq_single ⟨0, by decide⟩]
    · simp [wOut, h0Val]
    · intro d _ hd
      have hd0 : d.val ≠ 0 := fun h0 ↦ hd (Fin.ext h0)
      dsimp only [wOut]
      split_ifs
      · contradiction
      · ring
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hz0 : z ⟨0, Nat.zero_lt_succ 151⟩ = 0 := by
    dsimp only [z]
    rw [nextTokenLogits_def, hsum0]
    simp [bOut]
  have hz1 : z ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 150)⟩ = h0Val + 100 := by
    dsimp only [z]
    rw [nextTokenLogits_def, hsum1]
    simp [bOut]
  nlinarith

end StackedTransformer

end Papers.arxiv_2608_29690
