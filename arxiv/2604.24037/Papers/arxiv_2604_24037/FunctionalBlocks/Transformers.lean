module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24037.FunctionalBlocks.SelfAttention

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lip Numbers of Post-LN/Pre-LN Transformers, GPT-1, and GPT-2

This module formalizes Section 4.4 (Examples 6, 7, 8, and 9) and Appendix A.2.3 and A.2.4 of
`arXiv:2604.24037v1` in Lean with standard Lean axioms: global non-Lipschitzness of Post-LN
Transformers and GPT-1, and global Lipschitzness and Lip-number bounds for Pre-LN Transformers
and GPT-2.

## Main declarations

- `Papers.«arxiv-2604.24037».postLNCounterexampleWeights`,
  `not_isLipschitzOn_univ_postLNTransformerBlock`,
  `exists_not_isLipschitzOn_univ_postLNTransformerBlock`, `not_isLipschitzOn_univ_gpt1Arch`,
  `exists_not_isLipschitzOn_univ_gpt1Arch`: global non-Lipschitzness of Post-LN and GPT-1
  (`\label{ex7}`, `\label{ex9}`, `\label{postlayernorm}`).
- `Papers.«arxiv-2604.24037».isLipschitzOn_univ_mlp_comp_ln`, `lubLip_univ_mlp_comp_ln_le`,
  `isLipschitzOn_univ_msa_comp_ln`, `lubLip_univ_msa_comp_ln_le`,
  `isLipschitzOn_univ_preLNTransformerBlock`, `lubLip_preLNTransformerBlock_le_one`,
  `lipNumber_preLNTransformerBlock_le_one`, `scalePreLNWeights`,
  `scalePreLNWeights_preLNTransformerBlock`, `not_dahlquistNumber_pos_univ_msa_ln`,
  `not_dahlquistNumber_pos_univ_mlp_ln`,
  `exists_scaled_preLNTransformerBlock_lipNumber_lt_one`, `preLNTransformerBlock_add_constRow`,
  `strictAccretivePreLNWeights`, `rowSumSlice12`, `constToken12`, `antiToken12`,
  `strictAccretiveHalfStep`, `rowSumSlice12_strictAccretive_props`,
  `strictAccretivePreLNWeights_nonvacuous`, `rowSumSlice12_preLN_half_props`,
  `lipschitzWith_gpt2Arch_le_spectralNorm`, `isLipschitzOn_univ_gpt2Arch`,
  `lubLip_univ_gpt2Arch_le`, `lipNumber_univ_gpt2Arch_le`: Pre-LN and GPT-2 bounds (`\label{ex8}`,
  `\label{ex10}`, `\label{prelayernorm}`).

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`), Section 4.4
(lines 975–1053) and Appendix A.2.3 (lines 2265–2274) and A.2.4 (lines 2366–2395).
-/

@[expose] public section
noncomputable section

open Filter Metric Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2604_24037

private lemma layerNormMean_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    layerNormMean x = (d : ℝ)⁻¹ * ∑ i : Fin d, x.ofLp i := rfl
private lemma layerNormVar_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    layerNormVar x = (d : ℝ)⁻¹ * ∑ i : Fin d, (x.ofLp i - layerNormMean x) ^ 2 := rfl
private lemma layerNormStd_def {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    layerNormStd ε x = Real.sqrt (layerNormVar x + ε) := rfl
private lemma attentionScores_def {N d d_K : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (X : TokenMatrix N d) : attentionScores W_Q W_K X = (Real.sqrt (d : ℝ))⁻¹ •
      ((tokenMatrixToMatrix X * W_Q) * (tokenMatrixToMatrix X * W_K).transpose) := rfl
private lemma attentionWeights_def {N d d_K : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (X : TokenMatrix N d) : attentionWeights W_Q W_K X =
      Matrix.of fun i j ↦ softmaxVec (attentionScores W_Q W_K X i) j := rfl
private lemma multiHeadAttention_def {N d K d_K d_V : ℕ}
    (W_Q W_K : Fin K → Matrix (Fin d) (Fin d_K) ℝ) (W_V : Fin K → Matrix (Fin d) (Fin d_V) ℝ)
    (W_O : Matrix (Fin (K * d_V)) (Fin d) ℝ) (X : TokenMatrix N d) :
    multiHeadAttention W_Q W_K W_V W_O X =
      let heads := fun h ↦ singleHeadAttention (W_Q h) (W_K h) (W_V h) X
      matrixToTokenMatrix ((Matrix.of fun i idx ↦
        (heads (finProdFinEquiv.symm idx).1).ofLp i (finProdFinEquiv.symm idx).2) * W_O) := rfl
private lemma rowLayerNorm_def {N d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (X : TokenMatrix N d) : rowLayerNorm (N := N) γ β ε X = rowMap (layerNorm γ β ε) X := rfl
private lemma rowMlp_def {N d n₁ n₂ : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin d) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (X : TokenMatrix N d) :
    rowMlp (N := N) σ W₁ W₂ X = rowMap (mlpBlock σ W₁ W₂) X := rfl
private lemma rowLinear_def {N d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (X : TokenMatrix N d) :
    rowLinear (N := N) W X = rowMap (linearBlock W) X := rfl
private lemma msa_def {N d K d_K d_V d_ff : ℕ} (p : TransformerWeights d K d_K d_V d_ff)
    (X : TokenMatrix N d) : p.msa X = multiHeadAttention p.wQ p.wK p.wV p.wO X := rfl
private lemma ln₁_def {N d K d_K d_V d_ff : ℕ} (p : TransformerWeights d K d_K d_V d_ff)
    (X : TokenMatrix N d) : p.ln₁ X = rowLayerNorm p.γ₁ p.β₁ p.ε₁ X := rfl
private lemma mlp_def {N d K d_K d_V d_ff : ℕ} (p : TransformerWeights d K d_K d_V d_ff)
    (X : TokenMatrix N d) : p.mlp X = rowMlp p.σ p.w₁ p.w₂ X := rfl
private lemma ln₂_def {N d K d_K d_V d_ff : ℕ} (p : TransformerWeights d K d_K d_V d_ff)
    (X : TokenMatrix N d) : p.ln₂ X = rowLayerNorm p.γ₂ p.β₂ p.ε₂ X := rfl

/-! ### 1. Examples 6 & 8 + Appendix A.2.3 (`\label{ex7}`, `\label{ex9}`, `\label{postlayernorm}`):
Post-LN Transformer & GPT-1 -/

section PostLNAndGPT1

/-- Concrete single-head Transformer weights on $d = 2$ witnessing global non-Lipschitzness of
`postLNTransformerBlock` and `gpt1Arch` (`\label{ex7}`, `\label{ex9}`, `\label{postlayernorm}`). -/
def postLNCounterexampleWeights : TransformerWeights 2 1 1 1 1 where
  wQ _ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1
  wK _ := Matrix.of fun _ _ ↦ (1 : ℝ)
  wV _ := Matrix.of fun _ _ ↦ (1 : ℝ)
  wO := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1
  γ₁ := WithLp.toLp 2 fun _ ↦ 1
  β₁ := 0
  ε₁ := 1
  σ := relu
  w₁ := 0
  w₂ := 0
  γ₂ := WithLp.toLp 2 fun _ ↦ 1
  β₂ := 0
  ε₂ := 1

private def antiVec (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then a else -a

private def twoAnti (a b : ℝ) : TokenMatrix 2 2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then antiVec a else antiVec b

private def postLNPhi (u : ℝ) : ℝ := u / Real.sqrt (2 * u ^ 2 + 1)

private lemma postLNPhi_zero : postLNPhi 0 = 0 := by simp [postLNPhi]

private lemma postLNPhi_pos {u : ℝ} (hu : 0 < u) : 0 < postLNPhi u :=
  div_pos hu (Real.sqrt_pos.mpr (by positivity))

private lemma postLNPhi_mono_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    postLNPhi u ≤ postLNPhi v := by
  have hv : 0 ≤ v := hu.trans huv
  have hdu : 0 < 2 * u ^ 2 + 1 := by positivity
  have hdv : 0 < 2 * v ^ 2 + 1 := by positivity
  refine (sq_le_sq₀ (div_nonneg hu (Real.sqrt_nonneg _))
    (div_nonneg hv (Real.sqrt_nonneg _))).mp ?_
  rw [div_pow, div_pow, Real.sq_sqrt hdu.le, Real.sq_sqrt hdv.le, div_le_div_iff₀ hdu hdv]
  nlinarith [pow_le_pow_left₀ hu huv 2]

private lemma postLNPhi_iterate_pos (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < postLNPhi^[k] u := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact postLNPhi_pos ih

private lemma postLNPhi_iterate_zero (k : ℕ) : postLNPhi^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, postLNPhi_zero]

private lemma postLNPhi_iterate_mono (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    postLNPhi^[k] u ≤ postLNPhi^[k] v := by
  induction k with
  | zero => exact huv
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hu_k : 0 ≤ postLNPhi^[k] u := by
      rcases eq_or_lt_of_le hu with rfl | hpos
      · rw [postLNPhi_iterate_zero]
      · exact (postLNPhi_iterate_pos k hpos).le
    exact postLNPhi_mono_nonneg hu_k ih

private lemma lnStd2_eq_antiVec (y : EuclideanSpace ℝ (Fin 2)) :
    layerNorm (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 0 1 y =
      antiVec (((y.ofLp 0 - y.ofLp 1) / 2) /
        Real.sqrt (((y.ofLp 0 - y.ofLp 1) / 2) ^ 2 + 1)) := by
  set δ := (y.ofLp 0 - y.ofLp 1) / 2
  have hm : layerNormMean y = (y.ofLp 0 + y.ofLp 1) / 2 := by
    rw [layerNormMean_def, Fin.sum_univ_two]; ring
  have hv : layerNormVar y = δ ^ 2 := by
    rw [layerNormVar_def, Fin.sum_univ_two, hm]; dsimp [δ]; ring
  have hs : layerNormStd 1 y = Real.sqrt (δ ^ 2 + 1) := by rw [layerNormStd_def, hv]
  ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [layerNorm_ofLp_apply, PiLp.zero_apply, one_mul, add_zero, layerNorm0_ofLp_apply,
      hm, hs, antiVec, Fin.isValue, ↓reduceIte]
    dsimp [δ]; congr 1; ring
  · simp only [layerNorm_ofLp_apply, PiLp.zero_apply, one_mul, add_zero, layerNorm0_ofLp_apply,
      hm, hs, antiVec, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [← neg_div]; dsimp [δ]; congr 1; ring

private lemma lnStd2_lnStd2_eq_antiVec (y : EuclideanSpace ℝ (Fin 2)) :
    let ln := layerNorm (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 0 1
    ln (ln y) = antiVec (postLNPhi ((y.ofLp 0 - y.ofLp 1) / 2)) := by
  intro ln
  set δ := (y.ofLp 0 - y.ofLp 1) / 2
  let b := δ / Real.sqrt (δ ^ 2 + 1)
  have h1 : ln y = antiVec b := lnStd2_eq_antiVec y
  have h2 : ln (antiVec b) = antiVec (b / Real.sqrt (b ^ 2 + 1)) := by
    have hd_anti : ((antiVec b).ofLp 0 - (antiVec b).ofLp 1) / 2 = b := by simp [antiVec]
    simpa [hd_anti] using lnStd2_eq_antiVec (antiVec b)
  rw [h1, h2]; congr 1
  have hd1 : 0 < δ ^ 2 + 1 := by positivity
  have hd2 : 0 < 2 * δ ^ 2 + 1 := by positivity
  have hb2 : b ^ 2 + 1 = (2 * δ ^ 2 + 1) / (δ ^ 2 + 1) := by
    dsimp [b]; rw [div_pow, Real.sq_sqrt hd1.le]; field_simp [hd1.ne']; ring
  rw [hb2, Real.sqrt_div hd2.le, postLNPhi]; dsimp [b]
  field_simp [(Real.sqrt_pos.mpr hd1).ne', (Real.sqrt_pos.mpr hd2).ne']

private lemma postLNCounterexample_apply (X : TokenMatrix 2 2) :
    let q : Fin 2 → ℝ := fun i ↦ X.ofLp i 0 - X.ofLp i 1
    let s : Fin 2 → ℝ := fun j ↦ X.ofLp j 0 + X.ofLp j 1
    let m : Fin 2 → ℝ := fun i ↦
      ∑ j : Fin 2, softmaxVec (fun r : Fin 2 ↦ (Real.sqrt 2)⁻¹ * (q i * s r)) j * s j
    postLNTransformerBlock postLNCounterexampleWeights X =
      twoAnti (postLNPhi (q 0 / 2 + m 0)) (postLNPhi (q 1 / 2 + m 1)) := by
  intro q s m
  let p := postLNCounterexampleWeights
  have hmlp_zero : ∀ Y : TokenMatrix 2 2, p.mlp Y = 0 := fun Y ↦ by
    ext i j; simp [mlp_def, rowMlp_def, linearBlock_def, p, postLNCounterexampleWeights]
  have hsc : ∀ i : Fin 2, attentionScores (p.wQ 0) (p.wK 0) X i =
      fun r : Fin 2 ↦ (Real.sqrt 2)⁻¹ * (q i * s r) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · ext r; revert r; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · rw [attentionScores_def]; simp only [Matrix.smul_apply, smul_eq_mul]
        congr 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
          tokenMatrixToMatrix_apply, p, postLNCounterexampleWeights, Matrix.of_apply, Fin.isValue,
          ↓reduceIte, one_ne_zero, q, s]
        ring
  have hmsa_row : ∀ i : Fin 2, (p.msa X).ofLp i = antiVec (m i) := fun i ↦ by
    have hsha : ∀ c : Fin 1, (singleHeadAttention (p.wQ 0) (p.wK 0) (p.wV 0) X).ofLp i c = m i :=
      fun c ↦ by
        fin_cases c; rw [singleHeadAttention_def]
        simp only [matrixToTokenMatrix_ofLp_apply, Matrix.mul_apply, attentionWeights_def,
          Matrix.of_apply, hsc i, Fin.sum_univ_two, tokenMatrixToMatrix_apply]
        dsimp [p, postLNCounterexampleWeights, m, s]; rw [Fin.sum_univ_two]; ring
    ext j; rw [msa_def, multiHeadAttention_def]; dsimp only
    simp only [matrixToTokenMatrix_ofLp_apply, Matrix.mul_apply, Matrix.of_apply]
    have hsum1 : ∀ f : Fin (1 * 1) → ℝ, ∑ idx : Fin (1 * 1), f idx = f 0 := Fin.sum_univ_one
    rw [hsum1]
    have h01 : (finProdFinEquiv.symm (0 : Fin (1 * 1))).1 = 0 := Subsingleton.elim _ _
    have h02 : (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 = 0 := Subsingleton.elim _ _
    have hval : ((singleHeadAttention (p.wQ (finProdFinEquiv.symm (0 : Fin (1 * 1))).1)
        (p.wK (finProdFinEquiv.symm (0 : Fin (1 * 1))).1)
        (p.wV (finProdFinEquiv.symm (0 : Fin (1 * 1))).1) X).ofLp i).ofLp
        (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 = m i := by
      rw [h01, h02, hsha]
    rw [hval]
    revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [p, postLNCounterexampleWeights, antiVec]
  ext i j
  rw [postLNTransformerBlock_apply, hmlp_zero, add_zero, ln₂_def, ln₁_def, rowLayerNorm_def,
    rowLayerNorm_def]
  simp only [rowMap_ofLp]
  have hln_eq : layerNorm p.γ₂ p.β₂ p.ε₂ (layerNorm p.γ₁ p.β₁ p.ε₁ ((X + p.msa X).ofLp i)) =
      antiVec (postLNPhi ((((X + p.msa X).ofLp i).ofLp 0 -
        ((X + p.msa X).ofLp i).ofLp 1) / 2)) :=
    lnStd2_lnStd2_eq_antiVec ((X + p.msa X).ofLp i)
  have hdiff_i : (((X + p.msa X).ofLp i).ofLp 0 - ((X + p.msa X).ofLp i).ofLp 1) / 2 =
      q i / 2 + m i := by
    simp only [PiLp.add_apply, hmsa_row i, antiVec, Fin.isValue, ↓reduceIte, one_ne_zero, q]; ring
  rw [hln_eq, hdiff_i]; fin_cases i <;> simp [twoAnti]

private lemma postLNCounterexample_iterate_twoAnti (k : ℕ) (a b : ℝ) :
    (postLNTransformerBlock postLNCounterexampleWeights)^[k] (twoAnti a b) =
      twoAnti (postLNPhi^[k] a) (postLNPhi^[k] b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, postLNCounterexample_apply]
    simp [twoAnti, antiVec]

private lemma not_isLipschitzOn_univ_iterate_postLN {L : ℕ} (hL : 0 < L) :
    ¬ IsLipschitzOn (univ : Set (TokenMatrix 2 2))
      ((postLNTransformerBlock postLNCounterexampleWeights)^[L]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [isLipschitzOn_iff_exists_real]; rintro ⟨K, hK_nn, hK⟩
  let θ : ℝ := (Real.exp 1 - Real.exp (-1)) / (Real.exp (-1) + Real.exp 1)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by positivity)
  let δL : ℝ := postLNPhi^[k + 1] (2 * θ)
  have hδL_pos : 0 < δL := postLNPhi_iterate_pos (k + 1) (by positivity)
  let t : ℝ := max 1 ((K + 1) / (2 * δL))
  have ht1 : (1 : ℝ) ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  let h : ℝ := (2 * Real.sqrt 2 * t)⁻¹
  have hh_pos : 0 < h := by positivity
  let baseX : TokenMatrix 2 2 :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then -t else t
  let pertX : TokenMatrix 2 2 :=
    WithLp.toLp 2 fun i ↦
      if i = 0 then WithLp.toLp 2 fun j ↦ if j = 0 then -t + h else -t - h
      else WithLp.toLp 2 fun _ ↦ t
  have hdist_in : dist pertX baseX = (2 * t)⁻¹ := by
    rw [dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, pertX, baseX, Fin.isValue, ↓reduceIte, one_ne_zero, sub_self]
    dsimp [h]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', ht_pos.ne']; rw [hsq2]; ring
  have hbase_step : postLNTransformerBlock postLNCounterexampleWeights baseX = twoAnti 0 0 := by
    rw [postLNCounterexample_apply]
    have hm0 : ∑ j : Fin 2, softmaxVec (fun _ : Fin 2 ↦ (0 : ℝ)) j *
        (if j = 0 then -t + -t else t + t) = 0 := by
      simp [softmaxVec_apply, Fin.sum_univ_two]; ring
    simpa [baseX, postLNPhi_zero] using congrArg₂ twoAnti
      (by simpa [baseX, postLNPhi_zero] using congrArg postLNPhi hm0)
      (by simpa [baseX, postLNPhi_zero] using congrArg postLNPhi hm0)
  have hbase_iter : (postLNTransformerBlock postLNCounterexampleWeights)^[k + 1] baseX = 0 := by
    rw [Function.iterate_succ_apply, hbase_step, postLNCounterexample_iterate_twoAnti,
      postLNPhi_iterate_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoAnti, antiVec]
  have hpert_sc : (fun r : Fin 2 ↦ (Real.sqrt 2)⁻¹ *
      ((pertX.ofLp 0 0 - pertX.ofLp 0 1) * (pertX.ofLp r 0 + pertX.ofLp r 1))) =
      fun r ↦ if r = 0 then (-1 : ℝ) else 1 := by
    have hq0 : pertX.ofLp 0 0 - pertX.ofLp 0 1 = 2 * h := by simp [pertX]; ring
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    ext r; revert r; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hs0 : pertX.ofLp 0 0 + pertX.ofLp 0 1 = -(2 * t) := by simp [pertX]; ring
      rw [hq0, hs0]; simp only [Fin.isValue, ↓reduceIte]
      dsimp [h]; field_simp [hs2_ne, ht_pos.ne']; rw [hsq2]
    · have hs1 : pertX.ofLp 1 0 + pertX.ofLp 1 1 = 2 * t := by simp [pertX]; ring
      rw [hq0, hs1]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      dsimp [h]; field_simp [hs2_ne, ht_pos.ne']; rw [hsq2]
  have hpert_m0 : ∑ j : Fin 2, softmaxVec (fun r : Fin 2 ↦
      (Real.sqrt 2)⁻¹ * ((pertX.ofLp 0 0 - pertX.ofLp 0 1) *
        (pertX.ofLp r 0 + pertX.ofLp r 1))) j * (pertX.ofLp j 0 + pertX.ofLp j 1) =
      2 * t * θ := by
    rw [hpert_sc, Fin.sum_univ_two]
    simp only [softmaxVec_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, pertX]
    dsimp [θ]; field_simp [(by positivity : (Real.exp (-1) + Real.exp 1) ≠ 0)]; ring
  have hpert_iter00 : δL ≤
      ((postLNTransformerBlock postLNCounterexampleWeights)^[k + 1] pertX).ofLp 0 0 := by
    rw [Function.iterate_succ_apply, postLNCounterexample_apply,
      postLNCounterexample_iterate_twoAnti]
    simp only [twoAnti, antiVec, Fin.isValue, ↓reduceIte]
    rw [← Function.iterate_succ_apply postLNPhi k]
    refine postLNPhi_iterate_mono (k + 1) (by positivity) ?_
    rw [hpert_m0]
    have hq0 : (pertX.ofLp 0 0 - pertX.ofLp 0 1) / 2 = h := by simp [pertX]
    rw [hq0]; nlinarith
  have hdist_out : δL ≤ dist
      ((postLNTransformerBlock postLNCounterexampleWeights)^[k + 1] pertX)
      ((postLNTransformerBlock postLNCounterexampleWeights)^[k + 1] baseX) := by
    rw [hbase_iter, dist_zero_right]
    set Z := (postLNTransformerBlock postLNCounterexampleWeights)^[k + 1] pertX
    refine hpert_iter00.trans ((le_abs_self (Z.ofLp 0 0)).trans
      ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg Z)).mp ?_))
    rw [sq_abs, tokenMatrix_norm_sq_entries, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg (Z.ofLp 0 1), sq_nonneg (Z.ofLp 1 0), sq_nonneg (Z.ofLp 1 1)]
  have hlip_bd := hK pertX (mem_univ pertX) baseX (mem_univ baseX)
  rw [hdist_in] at hlip_bd
  have hmul : 2 * δL * t ≤ K := by
    have := mul_le_mul_of_nonneg_right (hdist_out.trans hlip_bd) (by positivity : 0 ≤ 2 * t)
    have hcan : K * (2 * t)⁻¹ * (2 * t) = K := by field_simp [ht_pos.ne']
    linarith
  have ht_ge : (K + 1) / (2 * δL) ≤ t := le_max_right _ _
  have hgt : K + 1 ≤ 2 * δL * t := by
    have := mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ 2 * δL)
    have hcan : 2 * δL * ((K + 1) / (2 * δL)) = K + 1 := by field_simp [hδL_pos.ne']
    linarith
  linarith

/-- **Example 6 & Appendix A.2.3 (`\label{ex7}`, `\label{postlayernorm}`)**:
`postLNTransformerBlock postLNCounterexampleWeights` is not globally Lipschitz on
`TokenMatrix 2 2`. -/
theorem not_isLipschitzOn_univ_postLNTransformerBlock :
    ¬ IsLipschitzOn (univ : Set (TokenMatrix 2 2))
      (postLNTransformerBlock postLNCounterexampleWeights) := by
  simpa using not_isLipschitzOn_univ_iterate_postLN Nat.one_pos

/-- Existential form of Example 6 (`\label{ex7}`). -/
theorem exists_not_isLipschitzOn_univ_postLNTransformerBlock :
    ∃ p : TransformerWeights 2 1 1 1 1, 0 < p.ε₁ ∧ 0 < p.ε₂ ∧ LipschitzWith 1 p.σ ∧
      ¬ IsLipschitzOn (univ : Set (TokenMatrix 2 2)) (postLNTransformerBlock p) :=
  ⟨postLNCounterexampleWeights, zero_lt_one, zero_lt_one, lipschitzWith_one_relu,
    not_isLipschitzOn_univ_postLNTransformerBlock⟩

/-- **Example 8 (`\label{ex9}`)**: for every positive depth `L` (including `L = 12` for GPT-1),
`gpt1Arch id (fun _ ↦ postLNCounterexampleWeights) 1 L` is not globally Lipschitz on
`TokenMatrix 2 2`. -/
theorem not_isLipschitzOn_univ_gpt1Arch {L : ℕ} (hL : 0 < L) :
    ¬ IsLipschitzOn (univ : Set (TokenMatrix 2 2))
      (gpt1Arch id (fun _ ↦ postLNCounterexampleWeights) (1 : Matrix (Fin 2) (Fin 2) ℝ) L) := by
  have heq : gpt1Arch (id : TokenMatrix 2 2 → TokenMatrix 2 2)
      (fun _ ↦ postLNCounterexampleWeights) (1 : Matrix (Fin 2) (Fin 2) ℝ) L =
      (postLNTransformerBlock postLNCounterexampleWeights)^[L] := by
    ext X i j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · rw [gpt1Arch_apply, archIterate_const, rowLinear_def]
      simp [linearBlock_def]
  rw [heq]; exact not_isLipschitzOn_univ_iterate_postLN hL

/-- Existential form of Example 8 (`\label{ex9}`) at GPT-1 depth `L = 12` (and any `L > 0`). -/
theorem exists_not_isLipschitzOn_univ_gpt1Arch {L : ℕ} (hL : 0 < L) :
    ∃ (layers : ℕ → TransformerWeights 2 1 1 1 1) (W_pred : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, 0 < (layers i).ε₁ ∧ 0 < (layers i).ε₂ ∧ LipschitzWith 1 (layers i).σ) ∧
      ¬ IsLipschitzOn (univ : Set (TokenMatrix 2 2)) (gpt1Arch id layers W_pred L) :=
  ⟨fun _ ↦ postLNCounterexampleWeights, 1,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one, lipschitzWith_one_relu⟩,
    not_isLipschitzOn_univ_gpt1Arch hL⟩

end PostLNAndGPT1

/-! ### 2. Examples 7 & 9 + Appendix A.2.4 (`\label{ex8}`, `\label{ex10}`, `\label{prelayernorm}`):
Pre-LN Transformer & GPT-2 -/

section PreLNAndGPT2

/-- **Global Lipschitzness of `p.mlp ∘ p.ln₂`** (`\label{prelayernorm}`, lines 2380–2383). -/
theorem isLipschitzOn_univ_mlp_comp_ln {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (hε₂ : 0 < p.ε₂) {K_σ : ℝ≥0}
    (hσ : LipschitzWith K_σ p.σ) :
    IsLipschitzOn (univ : Set (TokenMatrix N d)) (p.mlp ∘ p.ln₂) :=
  ⟨_, ((lipschitzWith_rowMap (N := N) (lipschitzWith_mlpBlock hσ p.w₁ p.w₂)).comp
    (lipschitzWith_rowLayerNorm (N := N) p.γ₂ p.β₂ hε₂)).lipschitzOnWith⟩

/-- **Explicit LUB Lipschitz bound for `p.mlp ∘ p.ln₂`** (`\label{prelayernorm}`, line 2382). -/
theorem lubLip_univ_mlp_comp_ln_le {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (hε₂ : 0 < p.ε₂) {K_σ : ℝ≥0}
    (hσ : LipschitzWith K_σ p.σ) :
    lubLip (univ : Set (TokenMatrix N d)) (p.mlp ∘ p.ln₂) ≤
      (K_σ : ℝ) * matrixSpectralNorm p.w₂ * matrixSpectralNorm p.w₁ *
        (vecInfNorm p.γ₂ / Real.sqrt p.ε₂) := by
  have hln_nn : 0 ≤ vecInfNorm p.γ₂ / Real.sqrt p.ε₂ :=
    div_nonneg (vecInfNorm_nonneg p.γ₂) (Real.sqrt_nonneg p.ε₂)
  refine lubLip_le_of_forall
    (mul_nonneg (mul_nonneg (mul_nonneg K_σ.coe_nonneg (matrixSpectralNorm_nonneg p.w₂))
      (matrixSpectralNorm_nonneg p.w₁)) hln_nn) fun X _ Y _ ↦ ?_
  have hmlp := (lipschitzWith_rowMap (N := N)
    (lipschitzWith_mlpBlock hσ p.w₁ p.w₂)).dist_le_mul (p.ln₂ X) (p.ln₂ Y)
  have hln₂ := (lipschitzWith_rowLayerNorm (N := N) p.γ₂ p.β₂ hε₂).dist_le_mul X Y
  rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (matrixSpectralNorm_nonneg p.w₂),
    Real.coe_toNNReal _ (matrixSpectralNorm_nonneg p.w₁)] at hmlp
  rw [Real.coe_toNNReal _ hln_nn] at hln₂
  change dist (p.mlp (p.ln₂ X)) (p.mlp (p.ln₂ Y)) ≤ _
  exact hmlp.trans ((mul_le_mul_of_nonneg_left hln₂
    (mul_nonneg (mul_nonneg (matrixSpectralNorm_nonneg p.w₂) K_σ.coe_nonneg)
      (matrixSpectralNorm_nonneg p.w₁))).trans_eq (by ring))

/-- **Global Lipschitzness of `p.msa ∘ p.ln₁`** (`\label{prelayernorm}`, line 2384). -/
theorem isLipschitzOn_univ_msa_comp_ln {N d K d_K d_V d_ff : ℕ} (hd : 0 < d)
    (p : TransformerWeights d K d_K d_V d_ff) (hε₁ : 0 < p.ε₁) :
    IsLipschitzOn (univ : Set (TokenMatrix N d)) (p.msa ∘ p.ln₁) :=
  (isLipschitzOn_closedBall_multiHeadAttention hd p.wQ p.wK p.wV p.wO _).comp
    ⟨_, (lipschitzWith_rowLayerNorm p.γ₁ p.β₁ hε₁).lipschitzOnWith⟩
    (mapsTo_rowLayerNorm_closedBall p.γ₁ p.β₁ hε₁)

/-- **Explicit LUB Lipschitz bound for `p.msa ∘ p.ln₁`** on `TokenMatrix N d`. -/
theorem lubLip_univ_msa_comp_ln_le {N d K d_K d_V d_ff : ℕ} (hd : 0 < d)
    (p : TransformerWeights d K d_K d_V d_ff) (hε₁ : 0 < p.ε₁) :
    let B_LN := Real.sqrt (N : ℝ) * (vecInfNorm p.γ₁ * Real.sqrt (d : ℝ) + ‖p.β₁‖)
    lubLip (univ : Set (TokenMatrix N d)) (p.msa ∘ p.ln₁) ≤
      matrixSpectralNorm p.wO *
        Real.sqrt (∑ h : Fin K, (headClosedBallBound d (p.wQ h) (p.wK h) (p.wV h) B_LN) ^ 2) *
        (vecInfNorm p.γ₁ / Real.sqrt p.ε₁) := by
  intro B_LN
  have hB_nn : 0 ≤ B_LN := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg (vecInfNorm_nonneg p.γ₁) (Real.sqrt_nonneg _)) (norm_nonneg p.β₁))
  refine (lubLip_comp_le
    (isLipschitzOn_closedBall_multiHeadAttention hd p.wQ p.wK p.wV p.wO B_LN)
    ⟨_, (lipschitzWith_rowLayerNorm p.γ₁ p.β₁ hε₁).lipschitzOnWith⟩
    (mapsTo_rowLayerNorm_closedBall p.γ₁ p.β₁ hε₁)).trans ?_
  exact mul_le_mul (lubLip_multiHeadAttention_closedBall_le hd p.wQ p.wK p.wV p.wO hB_nn)
    (lubLip_univ_rowLayerNorm_le p.γ₁ p.β₁ hε₁) (lubLip_nonneg _ _)
    (mul_nonneg (matrixSpectralNorm_nonneg p.wO) (Real.sqrt_nonneg _))

private lemma isLipschitzOn_id_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (α : ℝ) {F : E → E} (hF : IsLipschitzOn D F) :
    IsLipschitzOn D (fun x ↦ x + α • F x) := by
  rw [isLipschitzOn_iff_exists_real] at hF ⊢
  obtain ⟨L, hL_nn, hL⟩ := hF
  refine ⟨1 + |α| * L, by positivity, fun x hx y hy ↦ ?_⟩
  have hsub : (x + α • F x) - (y + α • F y) = (x - y) + (α • F x - α • F y) := by abel
  rw [dist_eq_norm, dist_eq_norm, hsub, ← smul_sub]
  have hFxy := hL x hx y hy; rw [dist_eq_norm, dist_eq_norm] at hFxy
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left hFxy (abs_nonneg α)]

private lemma isLipschitzOn_id_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} (hF : IsLipschitzOn D F) : IsLipschitzOn D (fun x ↦ x + F x) := by
  simpa using isLipschitzOn_id_add_smul (1 : ℝ) hF

/-- **Global Lipschitzness of `preLNTransformerBlock p`** on all of `TokenMatrix N d`. -/
theorem isLipschitzOn_univ_preLNTransformerBlock {N d K d_K d_V d_ff : ℕ} (hd : 0 < d)
    (p : TransformerWeights d K d_K d_V d_ff) (hε₁ : 0 < p.ε₁) (hε₂ : 0 < p.ε₂)
    {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ p.σ) :
    IsLipschitzOn (univ : Set (TokenMatrix N d)) (preLNTransformerBlock p) :=
  (isLipschitzOn_id_add (isLipschitzOn_univ_mlp_comp_ln (N := N) p hε₂ hσ)).comp
    (isLipschitzOn_id_add (isLipschitzOn_univ_msa_comp_ln (N := N) hd p hε₁)) (mapsTo_univ _ _)

/-- **Example 7 (`\label{ex8}`) LUB Lipschitz bound**: when both Pre-LN residual sub-blocks satisfy
`lubLip univ Tᵢ ≤ 1`, `lubLip univ (preLNTransformerBlock p) ≤ 1`. -/
theorem lubLip_preLNTransformerBlock_le_one {N d K d_K d_V d_ff : ℕ} (hd : 0 < d)
    (p : TransformerWeights d K d_K d_V d_ff) (hε₁ : 0 < p.ε₁) (hε₂ : 0 < p.ε₂)
    {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ p.σ)
    (hT₁ : lubLip (univ : Set (TokenMatrix N d)) (fun X ↦ X + p.msa (p.ln₁ X)) ≤ 1)
    (hT₂ : lubLip (univ : Set (TokenMatrix N d)) (fun Y ↦ Y + p.mlp (p.ln₂ Y)) ≤ 1) :
    lubLip (univ : Set (TokenMatrix N d)) (preLNTransformerBlock p) ≤ 1 :=
  (lubLip_comp_le (isLipschitzOn_id_add (isLipschitzOn_univ_mlp_comp_ln (N := N) p hε₂ hσ))
    (isLipschitzOn_id_add (isLipschitzOn_univ_msa_comp_ln (N := N) hd p hε₁))
    (mapsTo_univ _ _)).trans
    ((mul_le_mul hT₂ hT₁ (lubLip_nonneg _ _) zero_le_one).trans_eq (one_mul 1))

/-- **Example 7 (`\label{ex8}`) Lip-number bound**: under nonexpansive Pre-LN residual sub-blocks,
`lipNumber univ (preLNTransformerBlock p) ≤ 1`. -/
theorem lipNumber_preLNTransformerBlock_le_one {N d K d_K d_V d_ff : ℕ} (hd : 0 < d)
    (p : TransformerWeights d K d_K d_V d_ff) (hε₁ : 0 < p.ε₁) (hε₂ : 0 < p.ε₂)
    {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ p.σ)
    (hT₁ : lubLip (univ : Set (TokenMatrix N d)) (fun X ↦ X + p.msa (p.ln₁ X)) ≤ 1)
    (hT₂ : lubLip (univ : Set (TokenMatrix N d)) (fun Y ↦ Y + p.mlp (p.ln₂ Y)) ≤ 1) :
    lipNumber (univ : Set (TokenMatrix N d)) (preLNTransformerBlock p) ≤ 1 :=
  (lipNumber_le_lubLip univ _).trans (lubLip_preLNTransformerBlock_le_one hd p hε₁ hε₂ hσ hT₁ hT₂)

/-- Residual weight scaling of `(wV, w₂)` by `(α₁, α₂)` (Appendix A.2.4 line 2390). -/
def scalePreLNWeights {d K d_K d_V d_ff : ℕ} (p : TransformerWeights d K d_K d_V d_ff)
    (α₁ α₂ : ℝ) : TransformerWeights d K d_K d_V d_ff :=
  { p with wV := fun h ↦ α₁ • p.wV h, w₂ := α₂ • p.w₂ }

/-- Sub-block decomposition of `preLNTransformerBlock (scalePreLNWeights p α₁ α₂)`. -/
theorem scalePreLNWeights_preLNTransformerBlock {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (α₁ α₂ : ℝ) (X : TokenMatrix N d) :
    preLNTransformerBlock (scalePreLNWeights p α₁ α₂) X =
      let Y := X + α₁ • p.msa (p.ln₁ X)
      Y + α₂ • p.mlp (p.ln₂ Y) := by
  have hmsa_sc : ∀ Z : TokenMatrix N d,
      (scalePreLNWeights p α₁ α₂).msa Z = α₁ • p.msa Z := fun Z ↦ by
    ext i j; rw [msa_def, msa_def, multiHeadAttention_def, multiHeadAttention_def]
    dsimp only [scalePreLNWeights]
    simp only [singleHeadAttention_def, Matrix.mul_smul, matrixToTokenMatrix_ofLp_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ ↦ by ring
  have hmlp_sc : ∀ Z : TokenMatrix N d,
      (scalePreLNWeights p α₁ α₂).mlp Z = α₂ • p.mlp Z := fun Z ↦ by
    ext i j; rw [mlp_def, mlp_def, rowMlp_def, rowMlp_def]
    simp only [scalePreLNWeights, rowMap_ofLp, mlpBlock_def, linearBlock_def, PiLp.smul_apply,
      smul_eq_mul, Matrix.smul_mulVec]; rfl
  have hln₁_sc : (scalePreLNWeights p α₁ α₂).ln₁ = p.ln₁ (N := N) := rfl
  have hln₂_sc : (scalePreLNWeights p α₁ α₂).ln₂ = p.ln₂ (N := N) := rfl
  rw [preLNTransformerBlock_apply, hln₁_sc, hln₂_sc, hmsa_sc, hmlp_sc]

private lemma layerNorm_add_const_row {d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) (ε c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    layerNorm γ β ε (x + WithLp.toLp 2 fun _ ↦ c) = layerNorm γ β ε x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i; exact Fin.elim0 i
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmean : layerNormMean (x + WithLp.toLp 2 fun _ ↦ c) = layerNormMean x + c := by
    simp only [layerNormMean_def, PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    congr 1; field_simp [hd_pos.ne']
  have hvar : layerNormVar (x + WithLp.toLp 2 fun _ ↦ c) = layerNormVar x := by
    simp only [layerNormVar_def, PiLp.add_apply, hmean]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring_nf
  have hstd : layerNormStd ε (x + WithLp.toLp 2 fun _ ↦ c) = layerNormStd ε x := by
    rw [layerNormStd_def, layerNormStd_def, hvar]
  ext i; simp only [layerNorm_ofLp_apply, layerNorm0_ofLp_apply, PiLp.add_apply, hmean, hstd]
  ring_nf

private lemma ln_constMatrix_eq_zero {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (c : ℝ) :
    let C : TokenMatrix N d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ c
    p.ln₁ C = p.ln₁ 0 ∧ p.ln₂ C = p.ln₂ 0 := by
  intro C
  have hl₁ : p.ln₁ C = p.ln₁ (0 : TokenMatrix N d) := by
    ext i j
    rw [ln₁_def, ln₁_def, rowLayerNorm_def, rowLayerNorm_def, rowMap_ofLp, rowMap_ofLp]
    have hrow : C.ofLp i = (0 : EuclideanSpace ℝ (Fin d)) + WithLp.toLp 2 fun _ ↦ c := by
      ext r; simp [C]
    rw [hrow, layerNorm_add_const_row]; rfl
  have hl₂ : p.ln₂ C = p.ln₂ (0 : TokenMatrix N d) := by
    ext i j
    rw [ln₂_def, ln₂_def, rowLayerNorm_def, rowLayerNorm_def, rowMap_ofLp, rowMap_ofLp]
    have hrow : C.ofLp i = (0 : EuclideanSpace ℝ (Fin d)) + WithLp.toLp 2 fun _ ↦ c := by
      ext r; simp [C]
    rw [hrow, layerNorm_add_const_row]; rfl
  exact ⟨hl₁, hl₂⟩

private lemma ln_add_constMatrix {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (Z : TokenMatrix N d) (c : ℝ) :
    let C : TokenMatrix N d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ c
    p.ln₁ (Z + C) = p.ln₁ Z ∧ p.ln₂ (Z + C) = p.ln₂ Z := by
  intro C
  have hl₁ : p.ln₁ (Z + C) = p.ln₁ Z := by
    ext i j
    rw [ln₁_def, ln₁_def, rowLayerNorm_def, rowLayerNorm_def, rowMap_ofLp, rowMap_ofLp]
    have hrow : (Z + C).ofLp i = Z.ofLp i + WithLp.toLp 2 fun _ ↦ c := rfl
    rw [hrow, layerNorm_add_const_row]
  have hl₂ : p.ln₂ (Z + C) = p.ln₂ Z := by
    ext i j
    rw [ln₂_def, ln₂_def, rowLayerNorm_def, rowLayerNorm_def, rowMap_ofLp, rowMap_ofLp]
    have hrow : (Z + C).ofLp i = Z.ofLp i + WithLp.toLp 2 fun _ ↦ c := rfl
    rw [hrow, layerNorm_add_const_row]
  exact ⟨hl₁, hl₂⟩

/-- Constant-row shift equivariance of `preLNTransformerBlock`: shifting every token row by a
constant vector preserves `preLNTransformerBlock` modulo the same shift. -/
theorem preLNTransformerBlock_add_constRow {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (Z : TokenMatrix N d) (c : ℝ) :
    let C : TokenMatrix N d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ c
    preLNTransformerBlock p (Z + C) = preLNTransformerBlock p Z + C := by
  intro C
  have h1 := (ln_add_constMatrix p Z c).1
  have h2 := (ln_add_constMatrix p (Z + p.msa (p.ln₁ Z)) c).2
  rw [preLNTransformerBlock_apply, preLNTransformerBlock_apply, h1]
  rw [show (Z + C) + p.msa (p.ln₁ Z) = (Z + p.msa (p.ln₁ Z)) + C by abel, h2]
  abel

/-- Because `rowLayerNorm` is invariant under constant-row shifts `X ↦ X + c • 1`, `-(p.msa ∘
p.ln₁)` can never have strictly positive Dahlquist number on `Set.univ` (`0 < N, 0 < d`). -/
theorem not_dahlquistNumber_pos_univ_msa_ln {N d K d_K d_V d_ff : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : TransformerWeights d K d_K d_V d_ff) (hε₁ : 0 < p.ε₁) :
    dahlquistNumber (univ : Set (TokenMatrix N d)) (-(p.msa ∘ p.ln₁)) ≤ 0 := by
  let E : TokenMatrix N d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hE_ne : E ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun Z : TokenMatrix N d ↦ Z.ofLp ⟨0, hN⟩ ⟨0, hd⟩) h
    norm_num [E] at h0
  have hE_pos : 0 < dist E 0 := dist_pos.mpr hE_ne
  have hln := (ln_constMatrix_eq_zero (N := N) p 1).1
  have hF_lip := isLipschitzOn_univ_msa_comp_ln (N := N) hd p hε₁
  refine csSup_le ⟨dahlquistQuotient univ (-(p.msa ∘ p.ln₁)) 1,
    ⟨1, mem_Ioi.mpr zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨h, hh : 0 < h, rfl⟩
  rw [dahlquistQuotient_neg]
  have hdiff : dist (E + h • (p.msa ∘ p.ln₁) E) (0 + h • (p.msa ∘ p.ln₁) 0) = dist E 0 := by
    dsimp only [Function.comp_apply]; rw [hln]; simp [dist_eq_norm]
  have hlub : 1 ≤ lubLip univ (fun X ↦ X + h • (p.msa ∘ p.ln₁) X) :=
    le_lubLip_of_mul_dist_le (isLipschitzOn_id_add_smul h hF_lip) (mem_univ E) (mem_univ 0)
      hE_pos (by rw [one_mul, hdiff])
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le

/-- Because `rowLayerNorm` is invariant under constant-row shifts `X ↦ X + c • 1`, `-(p.mlp ∘
p.ln₂)` can never have strictly positive Dahlquist number on `Set.univ` (`0 < N, 0 < d`). -/
theorem not_dahlquistNumber_pos_univ_mlp_ln {N d K d_K d_V d_ff : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : TransformerWeights d K d_K d_V d_ff) (hε₂ : 0 < p.ε₂)
    {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ p.σ) :
    dahlquistNumber (univ : Set (TokenMatrix N d)) (-(p.mlp ∘ p.ln₂)) ≤ 0 := by
  let E : TokenMatrix N d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hE_ne : E ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun Z : TokenMatrix N d ↦ Z.ofLp ⟨0, hN⟩ ⟨0, hd⟩) h
    norm_num [E] at h0
  have hE_pos : 0 < dist E 0 := dist_pos.mpr hE_ne
  have hln := (ln_constMatrix_eq_zero (N := N) p 1).2
  have hF_lip := isLipschitzOn_univ_mlp_comp_ln (N := N) p hε₂ hσ
  refine csSup_le ⟨dahlquistQuotient univ (-(p.mlp ∘ p.ln₂)) 1,
    ⟨1, mem_Ioi.mpr zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨h, hh : 0 < h, rfl⟩
  rw [dahlquistQuotient_neg]
  have hdiff : dist (E + h • (p.mlp ∘ p.ln₂) E) (0 + h • (p.mlp ∘ p.ln₂) 0) = dist E 0 := by
    dsimp only [Function.comp_apply]; rw [hln]; simp [dist_eq_norm]
  have hlub : 1 ≤ lubLip univ (fun X ↦ X + h • (p.mlp ∘ p.ln₂) X) :=
    le_lubLip_of_mul_dist_le (isLipschitzOn_id_add_smul h hF_lip) (mem_univ E) (mem_univ 0)
      hE_pos (by rw [one_mul, hdiff])
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le

/-- **Sharp Appendix A.2.4 (`\label{prelayernorm}`, lines 2390–2392) via strict accretivity** on
a non-shift-invariant invariant domain `D : Set (TokenMatrix N d)` preserved by small residual
steps. -/
theorem exists_scaled_preLNTransformerBlock_lipNumber_lt_one {N d K d_K d_V d_ff : ℕ}
    (hd : 0 < d) (p : TransformerWeights d K d_K d_V d_ff)
    (hε₁ : 0 < p.ε₁) (hε₂ : 0 < p.ε₂) {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ p.σ)
    {D : Set (TokenMatrix N d)} (hD_nt : D.Nontrivial)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hmaps₁ : ∀ α₁ ∈ Ioo (0 : ℝ) δ₀, MapsTo (fun X ↦ X + α₁ • p.msa (p.ln₁ X)) D D)
    (hmaps₂ : ∀ α₂ ∈ Ioo (0 : ℝ) δ₀, MapsTo (fun Y ↦ Y + α₂ • p.mlp (p.ln₂ Y)) D D)
    (hm₁ : 0 < dahlquistNumber D (-(p.msa ∘ p.ln₁)))
    (hm₂ : 0 < dahlquistNumber D (-(p.mlp ∘ p.ln₂))) :
    ∃ δ ∈ Ioc (0 : ℝ) δ₀, ∀ α₁ ∈ Ioo (0 : ℝ) δ, ∀ α₂ ∈ Ioo (0 : ℝ) δ,
      MapsTo (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) D D ∧
      lubLip D (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) < 1 ∧
      lipNumber D (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) < 1 := by
  obtain ⟨K₁, hK₁⟩ := isLipschitzOn_univ_msa_comp_ln (N := N) hd p hε₁
  obtain ⟨K₂, hK₂⟩ := isLipschitzOn_univ_mlp_comp_ln (N := N) p hε₂ hσ
  have hF₁ : IsLipschitzOn D (p.msa ∘ p.ln₁) := ⟨K₁, hK₁.mono (subset_univ D)⟩
  have hF₂ : IsLipschitzOn D (p.mlp ∘ p.ln₂) := ⟨K₂, hK₂.mono (subset_univ D)⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_residual_lubLip_lt_one_of_dahlquistNumber_pos hD_nt hF₁ hm₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_residual_lubLip_lt_one_of_dahlquistNumber_pos hD_nt hF₂ hm₂
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  refine ⟨δ, ⟨hδ_pos, min_le_left _ _⟩, fun α₁ hα₁ α₂ hα₂ ↦ ?_⟩
  have hlt₁ := (hb₁ α₁ ⟨hα₁.1, hα₁.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩).1
  have hlt₂ := (hb₂ α₂ ⟨hα₂.1, hα₂.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩).1
  have hsc_eq : preLNTransformerBlock (N := N) (scalePreLNWeights p α₁ α₂) =
      (fun Y ↦ Y + α₂ • (p.mlp ∘ p.ln₂) Y) ∘ (fun X ↦ X + α₁ • (p.msa ∘ p.ln₁) X) := by
    ext X i j; rw [scalePreLNWeights_preLNTransformerBlock]; rfl
  have hm1 := hmaps₁ α₁ ⟨hα₁.1, hα₁.2.trans_le (min_le_left _ _)⟩
  have hm2 := hmaps₂ α₂ ⟨hα₂.1, hα₂.2.trans_le (min_le_left _ _)⟩
  have hm_comp : MapsTo (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) D D := by
    rw [hsc_eq]; exact hm2.comp hm1
  have hlub_lt : lubLip D (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) < 1 := by
    rw [hsc_eq]
    exact (lubLip_comp_le (isLipschitzOn_id_add_smul α₂ hF₂) (isLipschitzOn_id_add_smul α₁ hF₁)
      hm1).trans_lt
      ((mul_lt_mul'' hlt₂ hlt₁ (lubLip_nonneg _ _) (lubLip_nonneg _ _)).trans_eq (one_mul 1))
  exact ⟨hm_comp, hlub_lt, (lipNumber_le_lubLip D _).trans_lt hlub_lt⟩

/-- Concrete ReLU Transformer weights on `N = 1, d = 2` witnessing strict accretivity on
bounded constant-row-sum slices `rowSumSlice12 c (1 / 2)`. -/
def strictAccretivePreLNWeights : TransformerWeights 2 1 1 2 2 where
  wQ := 0
  wK := 0
  wV := fun _ ↦ -1
  wO := Matrix.of fun idx r ↦ if idx.val = r.val then (1 : ℝ) else 0
  γ₁ := WithLp.toLp 2 fun _ ↦ 1
  β₁ := 0
  ε₁ := 1
  σ := relu
  w₁ := 1
  w₂ := !![(-1 : ℝ), 1; 1, -1]
  γ₂ := WithLp.toLp 2 fun _ ↦ 1
  β₂ := 0
  ε₂ := 1

/-- Constant-row token matrix `(c/2, c/2)` in `TokenMatrix 1 2`. -/
def constToken12 (c : ℝ) : TokenMatrix 1 2 :=
  WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ c / 2

/-- Entry accessor for `constToken12`. -/
@[simp, grind =] theorem constToken12_ofLp (c : ℝ) (i : Fin 1) (j : Fin 2) :
    (constToken12 c).ofLp i j = c / 2 := rfl

/-- Bounded affine constant-row-sum slice `{ X | X₀₀ + X₀₁ = c ∧ ‖X - constToken12 c‖ ≤ R }`. -/
def rowSumSlice12 (c R : ℝ) : Set (TokenMatrix 1 2) :=
  { X | X.ofLp 0 0 + X.ofLp 0 1 = c ∧ ‖X - constToken12 c‖ ≤ R }

/-- Antisymmetric token `(1, -1)` in `TokenMatrix 1 2`, orthogonal to `constToken12 c`. -/
def antiToken12 : TokenMatrix 1 2 :=
  WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1, -1]

/-- Entry accessor for `antiToken12`. -/
@[simp, grind =] theorem antiToken12_ofLp (i : Fin 1) (j : Fin 2) :
    antiToken12.ofLp i j = (![1, -1] : Fin 2 → ℝ) j := rfl

/-- Scalar half-step contraction `t ↦ t - t / (2 √(t² + 1))` along `antiToken12`. -/
def strictAccretiveHalfStep (t : ℝ) : ℝ :=
  t - t / (2 * Real.sqrt (t ^ 2 + 1))

private lemma strictAccretive_phi_mvt {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    ∃ s ∈ Icc (16 / 25 : ℝ) 1,
      u / Real.sqrt (u ^ 2 + 1) - v / Real.sqrt (v ^ 2 + 1) = s * (u - v) := by
  let φ : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + 1)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((1 : ℝ) / ((t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1))) t := by
    intro t
    have hd_num : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have hd_rad : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
    have hpos : 0 < t ^ 2 + 1 := by positivity
    have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 1))
        ((2 * t) / (2 * Real.sqrt (t ^ 2 + 1))) t := hd_rad.sqrt hpos.ne'
    have hsq_pos : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr hpos
    refine (hd_num.div hd_sqrt hsq_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt hpos.le
    field_simp [hsq_pos.ne']; rw [hsq]; ring
  have hbound : ∀ ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ((1 : ℝ) / ((ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1))) ∈ Icc (16 / 25 : ℝ) 1 := by
    intro ξ hξ
    have hξ_sq : ξ ^ 2 ≤ 1 / 4 := by nlinarith [hξ.1, hξ.2]
    have h1 : 1 ≤ ξ ^ 2 + 1 := by linarith [sq_nonneg ξ]
    have h2 : ξ ^ 2 + 1 ≤ 5 / 4 := by linarith
    have hs1 : 1 ≤ Real.sqrt (ξ ^ 2 + 1) := by simpa using Real.sqrt_le_sqrt h1
    have hs2 : Real.sqrt (ξ ^ 2 + 1) ≤ 5 / 4 := by
      calc Real.sqrt (ξ ^ 2 + 1) ≤ Real.sqrt ((5 / 4 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 5 / 4 := Real.sqrt_sq (by norm_num)
    have hden_ge : 1 ≤ (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1) :=
      one_le_mul_of_one_le_of_one_le h1 hs1
    have hden_le : (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1) ≤ 25 / 16 := by nlinarith
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
      div_le_one_of_le₀ hden_ge (by positivity)⟩
  rcases lt_trichotomy u v with huv | rfl | huv
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ _ huv
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      fun x _ ↦ hderiv x
    have hξ_icc : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [abs_le] at hu hv; exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
    have hslope : φ v - φ u = (1 / ((ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1))) * (v - u) :=
      (div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hξ_eq.symm
    exact ⟨_, hbound ξ hξ_icc, by dsimp [φ] at hslope; linarith⟩
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ _ huv
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      fun x _ ↦ hderiv x
    have hξ_icc : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [abs_le] at hu hv; exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
    have hslope : φ u - φ v = (1 / ((ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1))) * (u - v) :=
      (div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hξ_eq.symm
    exact ⟨_, hbound ξ hξ_icc, hslope⟩

private lemma strictAccretive_eval (X : TokenMatrix 1 2) :
    let t := (X.ofLp 0 0 - X.ofLp 0 1) / 2
    let out : TokenMatrix 1 2 :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-t / Real.sqrt (t ^ 2 + 1), t / Real.sqrt (t ^ 2 + 1)]
    strictAccretivePreLNWeights.msa (strictAccretivePreLNWeights.ln₁ X) = out ∧
      strictAccretivePreLNWeights.mlp (strictAccretivePreLNWeights.ln₂ X) = out := by
  intro t out
  set r := t / Real.sqrt (t ^ 2 + 1)
  have hln_eq : ∀ Z : TokenMatrix 1 2,
      rowLayerNorm (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 0 1 Z =
        WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![((Z.ofLp 0 0 - Z.ofLp 0 1) / 2) /
          Real.sqrt (((Z.ofLp 0 0 - Z.ofLp 0 1) / 2) ^ 2 + 1),
          -((Z.ofLp 0 0 - Z.ofLp 0 1) / 2) /
          Real.sqrt (((Z.ofLp 0 0 - Z.ofLp 0 1) / 2) ^ 2 + 1)] := fun Z ↦ by
    ext i j; fin_cases i
    · have hln0 := lnStd2_eq_antiVec (Z.ofLp 0)
      rw [rowLayerNorm_def, rowMap_ofLp]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp j) hln0
      fin_cases j
      · simpa [antiVec] using h0
      · simpa [antiVec, neg_div] using h0
  have hln₁ : strictAccretivePreLNWeights.ln₁ X =
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![r, -r] := by
    rw [ln₁_def]; simpa [strictAccretivePreLNWeights, r, t, neg_div] using hln_eq X
  have hln₂ : strictAccretivePreLNWeights.ln₂ X =
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![r, -r] := by
    rw [ln₂_def]; simpa [strictAccretivePreLNWeights, r, t, neg_div] using hln_eq X
  have hmsa : strictAccretivePreLNWeights.msa (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![r, -r]) =
      out := by
    ext i j; fin_cases i
    rw [msa_def, multiHeadAttention_def]
    simp only [Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, Fin.sum_univ_two,
      singleHeadAttention_def, matrixToTokenMatrix_ofLp_apply, Matrix.mul_apply,
      attentionWeights_def, Matrix.of_apply, tokenMatrixToMatrix_apply, strictAccretivePreLNWeights]
    have hsm : softmaxVec (attentionScores (0 : Matrix (Fin 2) (Fin 1) ℝ) 0
        (WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 ![r, -r]) 0) 0 = 1 := by
      simp [softmaxVec_apply]
    have hfp0 : (finProdFinEquiv.symm (0 : Fin (1 * 2))) = (0, 0) := by decide
    have hfp1 : (finProdFinEquiv.symm (1 : Fin (1 * 2))) = (0, 1) := by decide
    fin_cases j <;> simp [hsm, hfp0, hfp1, Matrix.one_apply, out, r, neg_div]
  have hmlp : strictAccretivePreLNWeights.mlp (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![r, -r]) =
      out := by
    ext i j; fin_cases i
    rw [mlp_def, rowMlp_def, rowMap_ofLp, mlpBlock_def, linearBlock_def, linearBlock_def,
      elemAct_def]
    simp only [strictAccretivePreLNWeights, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
      Fin.isValue, zero_ne_one, one_ne_zero, one_mul]
    fin_cases j
    · simp only [Fin.isValue, out, neg_div]
      rcases le_total 0 r with hr | hr <;> simp [relu_def, hr, r]
    · simp only [Fin.isValue, out]
      rcases le_total 0 r with hr | hr <;> simp [relu_def, hr, r]
  exact ⟨hln₁ ▸ hmsa, hln₂ ▸ hmlp⟩

/-- Explicit contraction, invariance, and Dahlquist lower bound (`≥ 16/25`) on every bounded
constant-row-sum slice `rowSumSlice12 c (1 / 2)` for `strictAccretivePreLNWeights`. -/
theorem rowSumSlice12_strictAccretive_props (c : ℝ) :
    let D := rowSumSlice12 c (1 / 2)
    let p := strictAccretivePreLNWeights
    constToken12 c ∈ D ∧
      IsClosed D ∧
      Convex ℝ D ∧
      Bornology.IsBounded D ∧
      D.Nontrivial ∧
      (∀ α ∈ Ioo (0 : ℝ) 1,
        MapsTo (fun X ↦ X + α • p.msa (p.ln₁ X)) D D ∧
        MapsTo (fun X ↦ X + α • p.mlp (p.ln₂ X)) D D ∧
        (∀ X ∈ D, ∀ Y ∈ D,
          ‖(X + α • p.msa (p.ln₁ X)) - (Y + α • p.msa (p.ln₁ Y))‖ ≤
            (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖) ∧
        (∀ X ∈ D, ∀ Y ∈ D,
          ‖(X + α • p.mlp (p.ln₂ X)) - (Y + α • p.mlp (p.ln₂ Y))‖ ≤
            (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖)) ∧
      (16 / 25 : ℝ) ≤ dahlquistNumber D (-(p.msa ∘ p.ln₁)) ∧
      (16 / 25 : ℝ) ≤ dahlquistNumber D (-(p.mlp ∘ p.ln₂)) := by
  intro D p
  have hmem_c : constToken12 c ∈ D := ⟨by simp [constToken12], by simp⟩
  have hclosed : IsClosed D := by
    have heq : D = { X : TokenMatrix 1 2 | X.ofLp 0 0 + X.ofLp 0 1 = c } ∩
        closedBall (constToken12 c) (1 / 2) := by
      ext X; simp [D, rowSumSlice12, mem_closedBall, dist_eq_norm]
    rw [heq]
    have hcont0 : Continuous fun X : TokenMatrix 1 2 ↦ X.ofLp 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) 0
    have hcont : Continuous fun X : TokenMatrix 1 2 ↦ X.ofLp 0 0 + X.ofLp 0 1 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hcont0).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hcont0)
    exact (isClosed_eq hcont continuous_const).inter isClosed_closedBall
  have hconv : Convex ℝ D := by
    have heq : D = { X : TokenMatrix 1 2 | X.ofLp 0 0 + X.ofLp 0 1 = c } ∩
        closedBall (constToken12 c) (1 / 2) := by
      ext X; simp [D, rowSumSlice12, mem_closedBall, dist_eq_norm]
    rw [heq]
    refine Convex.inter ?_ (convex_closedBall _ _)
    intro X hX Y hY a b _ _ hab
    change (a • X + b • Y).ofLp 0 0 + (a • X + b • Y).ofLp 0 1 = c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * X.ofLp 0 0 + b * Y.ofLp 0 0 + (a * X.ofLp 0 1 + b * Y.ofLp 0 1)
        = a * (X.ofLp 0 0 + X.ofLp 0 1) + b * (Y.ofLp 0 0 + Y.ofLp 0 1) := by ring
      _ = a * c + b * c := by rw [hX, hY]
      _ = c := by rw [← add_mul, hab, one_mul]
  have hbdd : Bornology.IsBounded D :=
    isBounded_closedBall.subset fun X hX ↦ by simpa [mem_closedBall, dist_eq_norm] using hX.2
  have hnt : D.Nontrivial := by
    let Q : TokenMatrix 1 2 := constToken12 c +
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1 / 4, -1 / 4]
    have hQ_mem : Q ∈ D := by
      refine ⟨?_, ?_⟩
      · simp [Q, constToken12]; ring
      · have hsub : ‖Q - constToken12 c‖ ^ 2 = 1 / 8 := by
          rw [add_sub_cancel_left, tokenMatrix_norm_sq_entries, Fin.sum_univ_one, Fin.sum_univ_two]
          norm_num
        refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
        rw [hsub]; norm_num
    refine ⟨Q, hQ_mem, constToken12 c, hmem_c, fun h ↦ ?_⟩
    have h0 := congrArg (fun Z : TokenMatrix 1 2 ↦ Z.ofLp 0 0) h
    simp [Q, constToken12] at h0
  have ht_abs : ∀ {X : TokenMatrix 1 2}, X ∈ D → |((X.ofLp 0 0 - X.ofLp 0 1) / 2)| ≤ 1 / 2 := by
    intro X hX
    have hsq : 2 * ((X.ofLp 0 0 - X.ofLp 0 1) / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h1 : ‖X - constToken12 c‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hX.2 2
      have heq : ‖X - constToken12 c‖ ^ 2 = 2 * ((X.ofLp 0 0 - X.ofLp 0 1) / 2) ^ 2 := by
        rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_one, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, constToken12]
        have hsum : X.ofLp 0 0 + X.ofLp 0 1 = c := hX.1
        linarith [sq (X.ofLp 0 0 - c / 2), sq (X.ofLp 0 1 - c / 2),
          show (X.ofLp 0 0 - c / 2) ^ 2 + (X.ofLp 0 1 - c / 2) ^ 2 =
            2 * ((X.ofLp 0 0 - X.ofLp 0 1) / 2) ^ 2 by rw [← hsum]; ring]
      exact heq ▸ h1
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hnorm_diff : ∀ {X Y : TokenMatrix 1 2}, X.ofLp 0 0 + X.ofLp 0 1 = c →
      Y.ofLp 0 0 + Y.ofLp 0 1 = c →
      ‖X - Y‖ ^ 2 = 2 * ((X.ofLp 0 0 - X.ofLp 0 1) / 2 - (Y.ofLp 0 0 - Y.ofLp 0 1) / 2) ^ 2 := by
    intro X Y hX hY
    rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
    have hd : X.ofLp 0 0 - Y.ofLp 0 0 =
        ((X.ofLp 0 0 - X.ofLp 0 1) / 2 - (Y.ofLp 0 0 - Y.ofLp 0 1) / 2) := by linarith
    have hd1 : X.ofLp 0 1 - Y.ofLp 0 1 =
        -(((X.ofLp 0 0 - X.ofLp 0 1) / 2 - (Y.ofLp 0 0 - Y.ofLp 0 1) / 2)) := by linarith
    rw [hd, hd1]; ring
  have hstep_contr : ∀ (α : ℝ), α ∈ Ioo (0 : ℝ) 1 → ∀ X ∈ D, ∀ Y ∈ D,
      (X + α • p.msa (p.ln₁ X)).ofLp 0 0 + (X + α • p.msa (p.ln₁ X)).ofLp 0 1 = c ∧
      (X + α • p.mlp (p.ln₂ X)).ofLp 0 0 + (X + α • p.mlp (p.ln₂ X)).ofLp 0 1 = c ∧
      ‖(X + α • p.msa (p.ln₁ X)) - (Y + α • p.msa (p.ln₁ Y))‖ ≤
        (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖ ∧
      ‖(X + α • p.mlp (p.ln₂ X)) - (Y + α • p.mlp (p.ln₂ Y))‖ ≤
        (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖ := by
    intro α hα X hX Y hY
    set tX := (X.ofLp 0 0 - X.ofLp 0 1) / 2
    set tY := (Y.ofLp 0 0 - Y.ofLp 0 1) / 2
    have hevX := strictAccretive_eval X
    have hevY := strictAccretive_eval Y
    have hsum_msa : (X + α • p.msa (p.ln₁ X)).ofLp 0 0 +
        (X + α • p.msa (p.ln₁ X)).ofLp 0 1 = c := by
      rw [hevX.1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_div]
      linarith [hX.1]
    have hsum_mlp : (X + α • p.mlp (p.ln₂ X)).ofLp 0 0 +
        (X + α • p.mlp (p.ln₂ X)).ofLp 0 1 = c := by
      rw [hevX.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_div]
      linarith [hX.1]
    obtain ⟨s, hs_icc, hs_eq⟩ := strictAccretive_phi_mvt (ht_abs hX) (ht_abs hY)
    have hcoeff_nn : 0 ≤ 1 - α * s := by nlinarith [hα.1, hα.2, hs_icc.1, hs_icc.2]
    have hcoeff_le : 1 - α * s ≤ 1 - (16 / 25 : ℝ) * α := by
      nlinarith [hα.1, hα.2, hs_icc.1]
    have hdiff_msa :
        ((X + α • p.msa (p.ln₁ X)).ofLp 0 0 - (X + α • p.msa (p.ln₁ X)).ofLp 0 1) / 2 -
        ((Y + α • p.msa (p.ln₁ Y)).ofLp 0 0 - (Y + α • p.msa (p.ln₁ Y)).ofLp 0 1) / 2 =
        (1 - α * s) * (tX - tY) := by
      rw [hevX.1, hevY.1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_div]
      calc (X.ofLp 0 0 + α * -(tX / Real.sqrt (tX ^ 2 + 1)) -
              (X.ofLp 0 1 + α * (tX / Real.sqrt (tX ^ 2 + 1)))) / 2 -
            (Y.ofLp 0 0 + α * -(tY / Real.sqrt (tY ^ 2 + 1)) -
              (Y.ofLp 0 1 + α * (tY / Real.sqrt (tY ^ 2 + 1)))) / 2
          = (tX - tY) - α * (tX / Real.sqrt (tX ^ 2 + 1) - tY / Real.sqrt (tY ^ 2 + 1)) := by
            dsimp [tX, tY]; ring
        _ = (tX - tY) - α * (s * (tX - tY)) := by rw [hs_eq]
        _ = (1 - α * s) * (tX - tY) := by ring
    have hYsum_msa : (Y + α • p.msa (p.ln₁ Y)).ofLp 0 0 +
        (Y + α • p.msa (p.ln₁ Y)).ofLp 0 1 = c := by
      rw [hevY.1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_div]
      linarith [hY.1]
    have hYsum_mlp : (Y + α • p.mlp (p.ln₂ Y)).ofLp 0 0 +
        (Y + α • p.mlp (p.ln₂ Y)).ofLp 0 1 = c := by
      rw [hevY.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_div]
      linarith [hY.1]
    have hbd_msa : ‖(X + α • p.msa (p.ln₁ X)) - (Y + α • p.msa (p.ln₁ Y))‖ ≤
        (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖ := by
      have hsq : ‖(X + α • p.msa (p.ln₁ X)) - (Y + α • p.msa (p.ln₁ Y))‖ ^ 2 =
          (1 - α * s) ^ 2 * ‖X - Y‖ ^ 2 := by
        rw [hnorm_diff hsum_msa hYsum_msa, hdiff_msa, hnorm_diff hX.1 hY.1]; ring
      have hsq' : ‖(X + α • p.msa (p.ln₁ X)) - (Y + α • p.msa (p.ln₁ Y))‖ ^ 2 ≤
          ((1 - (16 / 25 : ℝ) * α) * ‖X - Y‖) ^ 2 := by
        rw [hsq, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hcoeff_nn hcoeff_le 2) (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (hcoeff_nn.trans hcoeff_le) (norm_nonneg _))).mp hsq'
    have hbd_mlp : ‖(X + α • p.mlp (p.ln₂ X)) - (Y + α • p.mlp (p.ln₂ Y))‖ ≤
        (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖ := by
      have hsq : ‖(X + α • p.mlp (p.ln₂ X)) - (Y + α • p.mlp (p.ln₂ Y))‖ ^ 2 =
          (1 - α * s) ^ 2 * ‖X - Y‖ ^ 2 := by
        have hdiff_mlp :
            ((X + α • p.mlp (p.ln₂ X)).ofLp 0 0 - (X + α • p.mlp (p.ln₂ X)).ofLp 0 1) / 2 -
            ((Y + α • p.mlp (p.ln₂ Y)).ofLp 0 0 - (Y + α • p.mlp (p.ln₂ Y)).ofLp 0 1) / 2 =
            (1 - α * s) * (tX - tY) := by
          rw [hevX.2, hevY.2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, neg_div]
          calc (X.ofLp 0 0 + α * -(tX / Real.sqrt (tX ^ 2 + 1)) -
                  (X.ofLp 0 1 + α * (tX / Real.sqrt (tX ^ 2 + 1)))) / 2 -
                (Y.ofLp 0 0 + α * -(tY / Real.sqrt (tY ^ 2 + 1)) -
                  (Y.ofLp 0 1 + α * (tY / Real.sqrt (tY ^ 2 + 1)))) / 2
              = (tX - tY) - α * (tX / Real.sqrt (tX ^ 2 + 1) - tY / Real.sqrt (tY ^ 2 + 1)) := by
                dsimp [tX, tY]; ring
            _ = (tX - tY) - α * (s * (tX - tY)) := by rw [hs_eq]
            _ = (1 - α * s) * (tX - tY) := by ring
        rw [hnorm_diff hsum_mlp hYsum_mlp, hdiff_mlp, hnorm_diff hX.1 hY.1]; ring
      have hsq' : ‖(X + α • p.mlp (p.ln₂ X)) - (Y + α • p.mlp (p.ln₂ Y))‖ ^ 2 ≤
          ((1 - (16 / 25 : ℝ) * α) * ‖X - Y‖) ^ 2 := by
        rw [hsq, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hcoeff_nn hcoeff_le 2) (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (hcoeff_nn.trans hcoeff_le) (norm_nonneg _))).mp hsq'
    exact ⟨hsum_msa, hsum_mlp, hbd_msa, hbd_mlp⟩
  have hfix_c : p.msa (p.ln₁ (constToken12 c)) = 0 ∧ p.mlp (p.ln₂ (constToken12 c)) = 0 := by
    have hev := strictAccretive_eval (constToken12 c)
    have ht0 : ((constToken12 c).ofLp 0 0 - (constToken12 c).ofLp 0 1) / 2 = 0 := by
      simp [constToken12]
    have hout0 : (WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2
        ![-(0 : ℝ) / Real.sqrt ((0 : ℝ) ^ 2 + 1), (0 : ℝ) / Real.sqrt ((0 : ℝ) ^ 2 + 1)]) = 0 := by
      ext i j; fin_cases i; fin_cases j <;> simp
    rw [ht0] at hev
    exact ⟨hev.1.trans hout0, hev.2.trans hout0⟩
  have hmaps_all : ∀ α ∈ Ioo (0 : ℝ) 1,
      MapsTo (fun X ↦ X + α • p.msa (p.ln₁ X)) D D ∧
      MapsTo (fun X ↦ X + α • p.mlp (p.ln₂ X)) D D ∧
      (∀ X ∈ D, ∀ Y ∈ D,
        ‖(X + α • p.msa (p.ln₁ X)) - (Y + α • p.msa (p.ln₁ Y))‖ ≤
          (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖) ∧
      (∀ X ∈ D, ∀ Y ∈ D,
        ‖(X + α • p.mlp (p.ln₂ X)) - (Y + α • p.mlp (p.ln₂ Y))‖ ≤
          (1 - (16 / 25 : ℝ) * α) * ‖X - Y‖) := fun α hα ↦ by
    refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_,
      fun X hX Y hY ↦ (hstep_contr α hα X hX Y hY).2.2.1,
      fun X hX Y hY ↦ (hstep_contr α hα X hX Y hY).2.2.2⟩
    · have hs := hstep_contr α hα X hX (constToken12 c) hmem_c
      refine ⟨hs.1, ?_⟩
      have hsub : (X + α • p.msa (p.ln₁ X)) - constToken12 c =
          (X + α • p.msa (p.ln₁ X)) - (constToken12 c + α • p.msa (p.ln₁ (constToken12 c))) := by
        rw [hfix_c.1, smul_zero, add_zero]
      rw [hsub]
      exact hs.2.2.1.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hα.1]))
        |>.trans hX.2
    · have hs := hstep_contr α hα X hX (constToken12 c) hmem_c
      refine ⟨hs.2.1, ?_⟩
      have hsub : (X + α • p.mlp (p.ln₂ X)) - constToken12 c =
          (X + α • p.mlp (p.ln₂ X)) - (constToken12 c + α • p.mlp (p.ln₂ (constToken12 c))) := by
        rw [hfix_c.2, smul_zero, add_zero]
      rw [hsub]
      exact hs.2.2.2.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hα.1]))
        |>.trans hX.2
  have hm₁ : (16 / 25 : ℝ) ≤ dahlquistNumber D (-(p.msa ∘ p.ln₁)) := by
    obtain ⟨K₁, hK₁⟩ := isLipschitzOn_univ_msa_comp_ln (N := 1) (by decide : 0 < 2) p zero_lt_one
    have hF₁ : IsLipschitzOn D (-(p.msa ∘ p.ln₁)) := ⟨K₁, by
      intro x _ y _
      simpa only [Pi.neg_apply, edist_neg_neg] using hK₁ (mem_univ x) (mem_univ y)⟩
    have hquot : (16 / 25 : ℝ) ≤ dahlquistQuotient D (-(p.msa ∘ p.ln₁)) (1 / 2) := by
      rw [dahlquistQuotient_neg]
      have hlub : lubLip D (fun X ↦ X + (1 / 2 : ℝ) • (p.msa ∘ p.ln₁) X) ≤
          1 - (16 / 25 : ℝ) * (1 / 2) :=
        lubLip_le_of_forall (by norm_num) fun X hX Y hY ↦ by
          dsimp only [Function.comp_apply]
          simpa only [dist_eq_norm] using (hmaps_all (1 / 2) (by norm_num)).2.2.1 X hX Y hY
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    exact hquot.trans (dahlquistQuotient_le_dahlquistNumber hnt hF₁ (by norm_num))
  have hm₂ : (16 / 25 : ℝ) ≤ dahlquistNumber D (-(p.mlp ∘ p.ln₂)) := by
    obtain ⟨K₂, hK₂⟩ := isLipschitzOn_univ_mlp_comp_ln (N := 1) p zero_lt_one
      lipschitzWith_one_relu
    have hF₂ : IsLipschitzOn D (-(p.mlp ∘ p.ln₂)) := ⟨K₂, by
      intro x _ y _
      simpa only [Pi.neg_apply, edist_neg_neg] using hK₂ (mem_univ x) (mem_univ y)⟩
    have hquot : (16 / 25 : ℝ) ≤ dahlquistQuotient D (-(p.mlp ∘ p.ln₂)) (1 / 2) := by
      rw [dahlquistQuotient_neg]
      have hlub : lubLip D (fun X ↦ X + (1 / 2 : ℝ) • (p.mlp ∘ p.ln₂) X) ≤
          1 - (16 / 25 : ℝ) * (1 / 2) :=
        lubLip_le_of_forall (by norm_num) fun X hX Y hY ↦ by
          dsimp only [Function.comp_apply]
          simpa only [dist_eq_norm] using (hmaps_all (1 / 2) (by norm_num)).2.2.2 X hX Y hY
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    exact hquot.trans (dahlquistQuotient_le_dahlquistNumber hnt hF₂ (by norm_num))
  exact ⟨hmem_c, hclosed, hconv, hbdd, hnt, hmaps_all, hm₁, hm₂⟩

/-- **Joint non-vacuity witness for `exists_scaled_preLNTransformerBlock_lipNumber_lt_one`**:
all hypotheses hold simultaneously for `strictAccretivePreLNWeights` on `rowSumSlice12 0 (1/2)`. -/
theorem strictAccretivePreLNWeights_nonvacuous :
    let D := rowSumSlice12 0 (1 / 2)
    let p := strictAccretivePreLNWeights
    0 < p.ε₁ ∧ 0 < p.ε₂ ∧ LipschitzWith 1 p.σ ∧ D.Nontrivial ∧
      (∀ α₁ ∈ Ioo (0 : ℝ) 1, MapsTo (fun X ↦ X + α₁ • p.msa (p.ln₁ X)) D D) ∧
      (∀ α₂ ∈ Ioo (0 : ℝ) 1, MapsTo (fun Y ↦ Y + α₂ • p.mlp (p.ln₂ Y)) D D) ∧
      0 < dahlquistNumber D (-(p.msa ∘ p.ln₁)) ∧
      0 < dahlquistNumber D (-(p.mlp ∘ p.ln₂)) ∧
      ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ α₁ ∈ Ioo (0 : ℝ) δ, ∀ α₂ ∈ Ioo (0 : ℝ) δ,
        MapsTo (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) D D ∧
        lubLip D (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) < 1 ∧
        lipNumber D (preLNTransformerBlock (scalePreLNWeights p α₁ α₂)) < 1 := by
  have hpr := rowSumSlice12_strictAccretive_props 0
  have hm₁ : 0 < dahlquistNumber (rowSumSlice12 0 (1 / 2))
      (-(strictAccretivePreLNWeights.msa ∘ strictAccretivePreLNWeights.ln₁)) := by
    linarith [hpr.2.2.2.2.2.2.1]
  have hm₂ : 0 < dahlquistNumber (rowSumSlice12 0 (1 / 2))
      (-(strictAccretivePreLNWeights.mlp ∘ strictAccretivePreLNWeights.ln₂)) := by
    linarith [hpr.2.2.2.2.2.2.2]
  exact ⟨zero_lt_one, zero_lt_one, lipschitzWith_one_relu, hpr.2.2.2.2.1,
    fun α hα ↦ (hpr.2.2.2.2.2.1 α hα).1, fun α hα ↦ (hpr.2.2.2.2.2.1 α hα).2.1, hm₁, hm₂,
    exists_scaled_preLNTransformerBlock_lipNumber_lt_one (by decide : 0 < 2)
      strictAccretivePreLNWeights zero_lt_one zero_lt_one lipschitzWith_one_relu
      hpr.2.2.2.2.1 zero_lt_one (fun α hα ↦ (hpr.2.2.2.2.2.1 α hα).1)
      (fun α hα ↦ (hpr.2.2.2.2.2.1 α hα).2.1) hm₁ hm₂⟩

/-- Every scalar half-step strictly nonexpansively shrinks magnitude: `|strictAccretiveHalfStep t| ≤
|t|`. -/
theorem abs_strictAccretiveHalfStep_le (t : ℝ) : |strictAccretiveHalfStep t| ≤ |t| := by
  have hsq : 1 ≤ Real.sqrt (t ^ 2 + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ t ^ 2 + 1 by linarith [sq_nonneg t])
  have hinv_le : (2 * Real.sqrt (t ^ 2 + 1))⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ zero_lt_two (by linarith : 2 ≤ 2 * Real.sqrt (t ^ 2 + 1))
  have hinv_nn : 0 ≤ (2 * Real.sqrt (t ^ 2 + 1))⁻¹ := by positivity
  have hfac : |1 - (2 * Real.sqrt (t ^ 2 + 1))⁻¹| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [strictAccretiveHalfStep,
    show t - t / (2 * Real.sqrt (t ^ 2 + 1)) = t * (1 - (2 * Real.sqrt (t ^ 2 + 1))⁻¹) by ring,
    abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg t) hfac

/-- Combined slice invariance, `(289 / 625)`-contraction, fixed-point property, and closed-form
update along `constToken12 c + t • antiToken12` for the `(1 / 2, 1 / 2)`-scaled Pre-LN block. -/
theorem rowSumSlice12_preLN_half_props (c : ℝ) :
    let D := rowSumSlice12 c (1 / 2)
    let p_half := scalePreLNWeights strictAccretivePreLNWeights (1 / 2) (1 / 2)
    MapsTo (preLNTransformerBlock p_half) D D ∧
      (∀ X ∈ D, ∀ Y ∈ D,
        ‖preLNTransformerBlock p_half X - preLNTransformerBlock p_half Y‖ ≤
          (289 / 625 : ℝ) * ‖X - Y‖) ∧
      preLNTransformerBlock p_half (constToken12 c) = constToken12 c ∧
      ∀ t : ℝ, preLNTransformerBlock p_half (constToken12 c + t • antiToken12) =
        constToken12 c + strictAccretiveHalfStep (strictAccretiveHalfStep t) • antiToken12 := by
  intro D p_half
  have hpr := rowSumSlice12_strictAccretive_props c
  have h12 := hpr.2.2.2.2.2.1 (1 / 2) (by norm_num)
  have hmaps : MapsTo (preLNTransformerBlock p_half) D D := fun X hX ↦ by
    rw [scalePreLNWeights_preLNTransformerBlock]
    exact h12.2.1 (h12.1 hX)
  have hcontr : ∀ X ∈ D, ∀ Y ∈ D,
      ‖preLNTransformerBlock p_half X - preLNTransformerBlock p_half Y‖ ≤
        (289 / 625 : ℝ) * ‖X - Y‖ := fun X hX Y hY ↦ by
    rw [scalePreLNWeights_preLNTransformerBlock, scalePreLNWeights_preLNTransformerBlock]
    dsimp only
    have hX1 := h12.1 hX
    have hY1 := h12.1 hY
    have hm1 : ‖(X + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
          (strictAccretivePreLNWeights.ln₁ X)) -
        (Y + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
          (strictAccretivePreLNWeights.ln₁ Y))‖ ≤ (17 / 25 : ℝ) * ‖X - Y‖ :=
      (h12.2.2.1 X hX Y hY).trans_eq (by ring)
    have hm2 : ‖((X + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
          (strictAccretivePreLNWeights.ln₁ X)) + (1 / 2 : ℝ) • strictAccretivePreLNWeights.mlp
            (strictAccretivePreLNWeights.ln₂ (X + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
              (strictAccretivePreLNWeights.ln₁ X)))) -
        ((Y + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
          (strictAccretivePreLNWeights.ln₁ Y)) + (1 / 2 : ℝ) • strictAccretivePreLNWeights.mlp
            (strictAccretivePreLNWeights.ln₂ (Y + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
              (strictAccretivePreLNWeights.ln₁ Y))))‖ ≤
        (17 / 25 : ℝ) * ‖(X + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
          (strictAccretivePreLNWeights.ln₁ X)) -
        (Y + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa
          (strictAccretivePreLNWeights.ln₁ Y))‖ :=
      (h12.2.2.2 _ hX1 _ hY1).trans_eq (by ring)
    exact hm2.trans ((mul_le_mul_of_nonneg_left hm1 (by norm_num)).trans_eq (by ring))
  have hev_line : ∀ s : ℝ,
      let Z := constToken12 c + s • antiToken12
      Z + (1 / 2 : ℝ) • strictAccretivePreLNWeights.msa (strictAccretivePreLNWeights.ln₁ Z) =
        constToken12 c + strictAccretiveHalfStep s • antiToken12 ∧
      Z + (1 / 2 : ℝ) • strictAccretivePreLNWeights.mlp (strictAccretivePreLNWeights.ln₂ Z) =
        constToken12 c + strictAccretiveHalfStep s • antiToken12 := fun s ↦ by
    intro Z
    have ht : (Z.ofLp 0 0 - Z.ofLp 0 1) / 2 = s := by
      simp [Z, constToken12, antiToken12]
    have hev := strictAccretive_eval Z
    rw [ht] at hev
    refine ⟨?_, ?_⟩
    · rw [hev.1]; ext i j; fin_cases i; fin_cases j <;>
      · simp [Z, strictAccretiveHalfStep, antiToken12, constToken12]; ring
    · rw [hev.2]; ext i j; fin_cases i; fin_cases j <;>
      · simp [Z, strictAccretiveHalfStep, antiToken12, constToken12]; ring
  have hline : ∀ t : ℝ, preLNTransformerBlock p_half (constToken12 c + t • antiToken12) =
      constToken12 c + strictAccretiveHalfStep (strictAccretiveHalfStep t) • antiToken12 := by
    intro t
    rw [scalePreLNWeights_preLNTransformerBlock, (hev_line t).1,
      (hev_line (strictAccretiveHalfStep t)).2]
  have hfix : preLNTransformerBlock p_half (constToken12 c) = constToken12 c := by
    have h0 := hline 0
    have hs0 : strictAccretiveHalfStep 0 = 0 := by simp [strictAccretiveHalfStep]
    simpa [hs0] using h0
  exact ⟨hmaps, hcontr, hfix, hline⟩

/-- **Example 9 (`\label{ex10}`) depth-independent `LipschitzWith` bound for `gpt2Arch`**. -/
theorem lipschitzWith_gpt2Arch_le_spectralNorm {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {N d K d_K d_V d_ff d_out L : ℕ}
    {f₀ : 𝒳 → TokenMatrix N d} {K₀ : ℝ≥0} (hf₀ : LipschitzWith K₀ f₀)
    {layers : ℕ → TransformerWeights d K d_K d_V d_ff}
    (hlip : ∀ i < L, IsLipschitzOn (univ : Set (TokenMatrix N d))
      (preLNTransformerBlock (layers i)))
    (hle : ∀ i < L, lubLip (univ : Set (TokenMatrix N d))
      (preLNTransformerBlock (layers i)) ≤ 1)
    (W_pred : Matrix (Fin d_out) (Fin d) ℝ) :
    LipschitzWith (Real.toNNReal (matrixSpectralNorm W_pred) * K₀)
      (gpt2Arch f₀ layers W_pred L) := by
  refine lipschitzWith_gpt2Arch_of_nonexpansive hf₀ (fun i hi ↦ ?_)
    (lipschitzWith_linearBlock W_pred)
  refine LipschitzWith.of_dist_le_mul fun U V ↦ ?_
  rw [NNReal.coe_one]
  exact (dist_le_lubLip_mul_dist (hlip i hi) (mem_univ U) (mem_univ V)).trans
    (mul_le_mul_of_nonneg_right (hle i hi) dist_nonneg)

/-- `gpt2Arch` is globally Lipschitz whenever `f₀` is Lipschitz and each Pre-LN layer has valid
normalization/activation parameters (`0 < d`, `0 < ε₁`, `0 < ε₂`, Lipschitz `σ`). -/
theorem isLipschitzOn_univ_gpt2Arch {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {N d K d_K d_V d_ff d_out L : ℕ} (hd : 0 < d)
    {f₀ : 𝒳 → TokenMatrix N d} {K₀ : ℝ≥0} (hf₀ : LipschitzWith K₀ f₀)
    {layers : ℕ → TransformerWeights d K d_K d_V d_ff}
    (hε₁ : ∀ i < L, 0 < (layers i).ε₁) (hε₂ : ∀ i < L, 0 < (layers i).ε₂)
    {K_σ : ℕ → ℝ≥0} (hσ : ∀ i < L, LipschitzWith (K_σ i) (layers i).σ)
    (W_pred : Matrix (Fin d_out) (Fin d) ℝ) :
    IsLipschitzOn (univ : Set 𝒳) (gpt2Arch f₀ layers W_pred L) := by
  have hiter : ∀ m ≤ L, IsLipschitzOn (univ : Set (TokenMatrix N d))
      (archIterate (fun i ↦ preLNTransformerBlock (layers i)) m) := by
    intro m hm; induction m with
    | zero => exact ⟨1, LipschitzWith.id.lipschitzOnWith⟩
    | succ m ih =>
      have hm_lt : m < L := Nat.lt_of_succ_le hm
      exact (isLipschitzOn_univ_preLNTransformerBlock (N := N) hd (layers m)
        (hε₁ m hm_lt) (hε₂ m hm_lt) (hσ m hm_lt)).comp (ih (Nat.le_of_succ_le hm))
        (mapsTo_univ _ _)
  have hpred : IsLipschitzOn (univ : Set (TokenMatrix N d)) (rowLinear W_pred) :=
    ⟨_, (lipschitzWith_rowMap (lipschitzWith_linearBlock W_pred)).lipschitzOnWith⟩
  exact (hpred.comp (hiter L le_rfl) (mapsTo_univ _ _)).comp
    ⟨K₀, hf₀.lipschitzOnWith⟩ (mapsTo_univ _ _)

/-- **Example 9 (`\label{ex10}`) LUB Lipschitz bound for `gpt2Arch`** (depth-independent for all
`L`, including `L = 48`). -/
theorem lubLip_univ_gpt2Arch_le {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {N d K d_K d_V d_ff d_out L : ℕ}
    {f₀ : 𝒳 → TokenMatrix N d} {K₀ : ℝ≥0} (hf₀ : LipschitzWith K₀ f₀)
    {layers : ℕ → TransformerWeights d K d_K d_V d_ff}
    (hlip : ∀ i < L, IsLipschitzOn (univ : Set (TokenMatrix N d))
      (preLNTransformerBlock (layers i)))
    (hle : ∀ i < L, lubLip (univ : Set (TokenMatrix N d))
      (preLNTransformerBlock (layers i)) ≤ 1)
    (W_pred : Matrix (Fin d_out) (Fin d) ℝ) :
    lubLip (univ : Set 𝒳) (gpt2Arch f₀ layers W_pred L) ≤
      matrixSpectralNorm W_pred * (K₀ : ℝ) := by
  refine lubLip_le_of_forall
    (mul_nonneg (matrixSpectralNorm_nonneg W_pred) K₀.coe_nonneg) fun x _ y _ ↦ ?_
  have h := (lipschitzWith_gpt2Arch_le_spectralNorm hf₀ hlip hle W_pred).dist_le_mul x y
  simpa [NNReal.coe_mul, Real.coe_toNNReal _ (matrixSpectralNorm_nonneg W_pred)] using h

/-- **Example 9 (`\label{ex10}`) Lip-number bound for self-map `gpt2Arch`** (`f₀ = id`,
`d_out = d`, arbitrary depth `L`, including `L = 48`). -/
theorem lipNumber_univ_gpt2Arch_le {N d K d_K d_V d_ff L : ℕ}
    {layers : ℕ → TransformerWeights d K d_K d_V d_ff}
    (hlip : ∀ i < L, IsLipschitzOn (univ : Set (TokenMatrix N d))
      (preLNTransformerBlock (layers i)))
    (hle : ∀ i < L, lubLip (univ : Set (TokenMatrix N d))
      (preLNTransformerBlock (layers i)) ≤ 1)
    (W_pred : Matrix (Fin d) (Fin d) ℝ) :
    lipNumber (univ : Set (TokenMatrix N d)) (gpt2Arch id layers W_pred L) ≤
      matrixSpectralNorm W_pred :=
  (lipNumber_le_lubLip univ _).trans
    ((lubLip_univ_gpt2Arch_le LipschitzWith.id hlip hle W_pred).trans_eq (by simp))

end PreLNAndGPT2

end Papers.arxiv_2604_24037
