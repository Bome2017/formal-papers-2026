module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.FirstOrder.BanachSmoothness
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2603_09952.NeuralNet
public import Papers.arxiv_2603_09952.RowColNorm

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transformer Scaling Rules, Excess Risk, and Norm-Selection Trade-offs (`arXiv:2603.09952v1`)

Formalization of Transformer scaling (`\label{section:adaptation}`, `template.tex:3008-3309`) and
norm selection, excess risk, stronger norms, and weight scales (`template.tex:3642-3935`) under
standard Lean axioms.

## Main declarations

- `mulVec_single_one`, `norm_toLp_single_one`, `signEntrywise_embed_steepest_descent`,
  `embedScaledColDir`, `lpToMeanOpNorm_embedScaledColDir_le`, `embedScaledColDir_steepest_ascent`,
  `neg_embedScaledColDir_steepest_descent`, `norm_toMeanLp_le_one_of_top_le_one`,
  `signVec_steepest_descent_top`, `meanOpNorm_diagonal_neg_signVec_le`,
  `layerNorm_diagonal_steepest_descent`.
- `scaledAttentionHead`, `norm_scaledAttentionHead_row_le`, `abs_attentionLogit_rowNorm_le`,
  `abs_attentionLogit_colNorm_le`, `attentionScale_colNorm_top`,
  `abs_attentionLogit_colNorm_top_le`.
- `netHypothesisClass`, `excess_risk_le_approx_opt_gen`, `excess_risk_le_sInf_displayed`,
  `excess_risk_le_of_erm`, `gen_sup_le_and_approx_sInf_ge_of_subset`, `IsStrongerNorm`,
  `isStrongerNorm_seminorm_iff`, `norm_map_le_of_isStrongerNorm`,
  `image_closedBall_subset_of_isStrongerNorm`, `lipschitz_comp_of_isStrongerNorm`,
  `isLSmoothOn_comp_of_isStrongerNorm`, `isStrongerNorm_meanOpNorm`, `netWeightsCast`,
  `isStrongerNorm_netWeightsCast`, `netHypothesisClass_subset_of_le`.
- `meanOpNorm_muon_square_eq`, `meanOpNorm_colNorm_square_le_one_iff`,
  `meanOpNorm_rowNorm_square_le_one_iff`, `row_vs_col_exponent_le`, `row_vs_col_exponent_lt_iff`,
  `col_scale_le_row_scale`, `col_scale_lt_row_scale`.

## Source correspondence

- `\label{section:adaptation}` (`template.tex:3008-3309`): `mulVec_single_one` through
  `abs_attentionLogit_colNorm_top_le`.
- `template.tex:3642-3935`: `netHypothesisClass` through `col_scale_lt_row_scale`.

## Formalization Notes

At `p = q = 2`, `1 / p` and `(q - 1) / q` both equal `1 / 2`; `row_vs_col_exponent_le` proves
`1 / p ≤ 1 / 2 ≤ (q - 1) / q` for `p, q ≥ 2`, and `row_vs_col_exponent_lt_iff` proves strictness
holds iff `2 < p ∨ 2 < q` (see `README.md#formalization-notes`).
-/

public section

open Filter Finset Matrix
open scoped ENNReal

namespace Papers.arxiv_2603_09952

/-! ### Transformer embedding layer (`\label{section:adaptation}`, `template.tex:3030-3115`) -/

section EmbeddingLayer

/-- Applying an embedding matrix `W` to the one-hot vector at token `c` extracts column `c`. -/
theorem mulVec_single_one {dOut vocab : ℕ} (W : Matrix (Fin dOut) (Fin vocab) ℝ) (c : Fin vocab) :
    W *ᵥ (Pi.single c (1 : ℝ)) = fun r ↦ W r c := by
  ext r; simp [Matrix.mulVec_single]

/-- Every one-hot basis vector `Pi.single c 1` has unit `ℓ_p` norm for all `1 ≤ p ≤ ∞`. -/
theorem norm_toLp_single_one {p : ℝ≥0∞} (hp : 1 ≤ p) {vocab : ℕ} (c : Fin vocab) :
    ‖WithLp.toLp p (Pi.single c (1 : ℝ) : Fin vocab → ℝ)‖ = 1 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Nonempty (Fin vocab) := ⟨c⟩
  rcases eq_or_ne p ⊤ with rfl | hpTop
  · rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · by_cases hic : i = c
      · subst hic; simp
      · simp [Pi.single_eq_of_ne hic]
    · simpa using le_ciSup (Finite.bddAbove_range fun i ↦
        ‖(WithLp.toLp (p := ⊤) (Pi.single c (1 : ℝ) : Fin vocab → ℝ)).ofLp i‖) c
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpTop
    rw [PiLp.norm_eq_sum hp_pos, Finset.sum_eq_single c]
    · simp
    · intro k _ hkc; simp [Pi.single_eq_of_ne hkc, hp_pos.ne']
    · simp

/-- SignSGD steepest-descent optimality on an embedding matrix under `‖·‖_{1 → (∞, mean)}`. -/
theorem signEntrywise_embed_steepest_descent {dOut vocab : ℕ}
    (G D : Matrix (Fin dOut) (Fin vocab) ℝ) (hD : lpToMeanOpNorm 1 ⊤ D ≤ 1) :
    Matrix.frobInner G (-signEntrywise G) ≤ Matrix.frobInner G D := by
  refine signEntrywise_steepest_descent G D
    ((opNorm_le_of_forall 1 ⊤ D (lpToMeanOpNorm_nonneg 1 ⊤ D) fun x ↦ ?_).trans hD)
  simpa [norm_toMeanLp_top] using lpToMeanOpNorm_mul_vec_le 1 ⊤ D x

/-- Scaled column-normalization direction `dOut^{1/q} • colnorm q G` under `1 → (q, mean)`. -/
noncomputable def embedScaledColDir (q : ℝ) {dOut vocab : ℕ}
    (G : Matrix (Fin dOut) (Fin vocab) ℝ) : Matrix (Fin dOut) (Fin vocab) ℝ :=
  (dOut : ℝ) ^ (1 / q) • colnorm q G

/-- Definitional equation for `embedScaledColDir`. -/
theorem embedScaledColDir_def (q : ℝ) {dOut vocab : ℕ} (G : Matrix (Fin dOut) (Fin vocab) ℝ) :
    embedScaledColDir q G = (dOut : ℝ) ^ (1 / q) • colnorm q G := by rfl

/-- Entrywise evaluation of `embedScaledColDir`. -/
@[simp]
theorem embedScaledColDir_apply (q : ℝ) {dOut vocab : ℕ}
    (G : Matrix (Fin dOut) (Fin vocab) ℝ) (r : Fin dOut) (c : Fin vocab) :
    embedScaledColDir q G r c = (dOut : ℝ) ^ (1 / q) * colnorm q G r c := by rfl

/-- Unit-ball bound `‖embedScaledColDir q G‖_{1 → (q, mean)} ≤ 1` for `1 < q`. -/
theorem lpToMeanOpNorm_embedScaledColDir_le {q : ℝ} (hq : 1 < q)
    {dOut vocab : ℕ} [NeZero dOut] (G : Matrix (Fin dOut) (Fin vocab) ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    lpToMeanOpNorm 1 (ENNReal.ofReal q) (embedScaledColDir q G) ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  dsimp only
  have hd : (0 : ℝ) < dOut := Nat.cast_pos.mpr (NeZero.pos dOut)
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (zero_lt_one.trans hq).le
  rw [embedScaledColDir_def, lpToMeanOpNorm_def, lpToMeanCLM_smul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hd (1 / q)).le, ← lpToMeanOpNorm_def,
    lpToMeanOpNorm_eq_rpow_mul_opNorm, hq_real, ← mul_assoc, ← Real.rpow_add hd,
    one_div, add_neg_cancel, Real.rpow_zero, one_mul]
  exact opNorm_one_q_colnorm_le hq G

/-- Steepest-ascent optimality of `embedScaledColDir q G` over the `1 → (q, mean)` unit ball. -/
theorem embedScaledColDir_steepest_ascent (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    {dOut vocab : ℕ} [NeZero dOut] (G D : Matrix (Fin dOut) (Fin vocab) ℝ)
    (hD : lpToMeanOpNorm 1 (ENNReal.ofReal q) D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (embedScaledColDir q G) := by
  have hd : (0 : ℝ) < dOut := Nat.cast_pos.mpr (NeZero.pos dOut)
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (zero_lt_one.trans hq).le
  set α : ℝ := (dOut : ℝ) ^ (-q⁻¹)
  have hD_scaled : opNorm 1 (ENNReal.ofReal q) (α • D) ≤ 1 := by
    rw [opNorm_def, toLpCLM_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hd _).le,
      ← opNorm_def]
    simpa [lpToMeanOpNorm_eq_rpow_mul_opNorm, hq_real, α] using hD
  have hmul := mul_le_mul_of_nonneg_left
    ((Matrix.frobInner_smul_right α G D) ▸ colnorm_steepest_ascent q hq G (α • D) hD_scaled)
    (Real.rpow_nonneg hd.le (1 / q))
  have hprod : (dOut : ℝ) ^ (1 / q) * α = 1 := by
    rw [← Real.rpow_add hd, one_div, add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, hprod, one_mul] at hmul
  simpa [embedScaledColDir_def, Matrix.frobInner_smul_right] using hmul

/-- Steepest-descent optimality of `-embedScaledColDir q G` over the `1 → (q, mean)` unit ball. -/
theorem neg_embedScaledColDir_steepest_descent (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) {dOut vocab : ℕ} [NeZero dOut]
    (G D : Matrix (Fin dOut) (Fin vocab) ℝ) (hD : lpToMeanOpNorm 1 (ENNReal.ofReal q) D ≤ 1) :
    Matrix.frobInner G (-embedScaledColDir q G) ≤ Matrix.frobInner G D := by
  have hneg : lpToMeanOpNorm 1 (ENNReal.ofReal q) (-D) ≤ 1 := by
    rw [lpToMeanOpNorm_def, lpToMeanCLM_neg, norm_neg, ← lpToMeanOpNorm_def]; exact hD
  have h1 := embedScaledColDir_steepest_ascent q hq G (-D) hneg
  rw [Matrix.frobInner_neg_right] at h1 ⊢; linarith

end EmbeddingLayer

/-! ### Biases and LayerNorm (`\label{section:adaptation}`, `template.tex:3119-3132`) -/

section BiasesAndLayerNorm

private theorem mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos]

/-- Every vector in the `ℓ_∞` unit ball lies in the `(q, mean)` unit ball for all `1 ≤ q ≤ ∞`. -/
theorem norm_toMeanLp_le_one_of_top_le_one {q : ℝ≥0∞} (hq : 1 ≤ q) {dModel : ℕ}
    {b : Fin dModel → ℝ} (hb : ‖WithLp.toLp ⊤ b‖ ≤ 1) : ‖toMeanLp q b‖ ≤ 1 :=
  (norm_toMeanLp_le_top hq b).trans hb

private theorem norm_toLp_top_neg_signVec_le {dModel : ℕ} (g : Fin dModel → ℝ) :
    ‖WithLp.toLp ⊤ (-signVec g)‖ ≤ 1 := by
  rcases eq_or_ne dModel 0 with rfl | hd
  · rw [Subsingleton.elim (WithLp.toLp (p := ⊤) (-signVec g)) 0, norm_zero]; exact zero_le_one
  · have : Nonempty (Fin dModel) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    rw [WithLp.ofLp_toLp, Pi.neg_apply, signVec_apply, Real.norm_eq_abs, abs_neg]
    exact abs_sign_le_one (g i)

/-- SignSGD steepest-descent optimality for vector parameters over the `ℓ_∞` unit ball. -/
theorem signVec_steepest_descent_top {dModel : ℕ} (g b : Fin dModel → ℝ)
    (hb : ‖WithLp.toLp ⊤ b‖ ≤ 1) : dotProduct g (-signVec g) ≤ dotProduct g b := by
  simp only [dotProduct, Pi.neg_apply, signVec_apply, mul_neg, Finset.sum_neg_distrib]
  rw [neg_le_iff_add_nonneg, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hbi : |b i| ≤ 1 :=
    (by simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) b) i : |b i| ≤ _).trans hb
  have hprod : -(g i * b i) ≤ |g i| := (neg_le_abs _).trans
    ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hbi (abs_nonneg _)).trans_eq (mul_one _)))
  rw [mul_sign_self]; linarith

private theorem frobInner_diagonal {dModel : ℕ} (u v : Fin dModel → ℝ) :
    Matrix.frobInner (Matrix.diagonal u) (Matrix.diagonal v) = dotProduct u v := by
  rw [Matrix.frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne' _ hji]
  · simp

/-- LayerNorm diagonal SignSGD direction `Matrix.diagonal (-signVec g)` lies in the
`(q, mean) → (q, mean)` unit ball for all `1 ≤ q ≤ ∞`. -/
theorem meanOpNorm_diagonal_neg_signVec_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {dModel : ℕ}
    (g : Fin dModel → ℝ) : meanOpNorm q q (Matrix.diagonal (-signVec g)) ≤ 1 := by
  rw [meanOpNorm_diagonal_eq_top (Fact.out : 1 ≤ q)]; exact norm_toLp_top_neg_signVec_le g

/-- LayerNorm diagonal steepest-descent optimality over the `(q, mean) → (q, mean)` unit ball. -/
theorem layerNorm_diagonal_steepest_descent {q : ℝ≥0∞} [Fact (1 ≤ q)] {dModel : ℕ}
    (g d : Fin dModel → ℝ) (hd : meanOpNorm q q (Matrix.diagonal d) ≤ 1) :
    Matrix.frobInner (Matrix.diagonal g) (Matrix.diagonal (-signVec g)) ≤
      Matrix.frobInner (Matrix.diagonal g) (Matrix.diagonal d) := by
  rw [meanOpNorm_diagonal_eq_top (Fact.out : 1 ≤ q)] at hd
  rw [frobInner_diagonal, frobInner_diagonal]
  exact signVec_steepest_descent_top g d hd

end BiasesAndLayerNorm

/-! ### Self-attention and width-independent logit scaling (`template.tex:3140-3267`) -/

section SelfAttention

/-- Single-head scaled dot-product attention `softmax(scale • (Q Kᵀ)) V` via `Finset.softmax`. -/
noncomputable def scaledAttentionHead (scale : ℝ) {ctx dv : ℕ}
    (Q K V : Matrix (Fin ctx) (Fin dv) ℝ) : Matrix (Fin ctx) (Fin dv) ℝ :=
  Matrix.of fun i r ↦ ∑ j : Fin ctx,
    Finset.univ.softmax (fun k : Fin ctx ↦ scale * dotProduct (Q i) (K k)) j * V j r

/-- Definitional equation for `scaledAttentionHead`. -/
theorem scaledAttentionHead_def (scale : ℝ) {ctx dv : ℕ} (Q K V : Matrix (Fin ctx) (Fin dv) ℝ) :
    scaledAttentionHead scale Q K V = Matrix.of fun i r ↦ ∑ j : Fin ctx,
      Finset.univ.softmax (fun k : Fin ctx ↦ scale * dotProduct (Q i) (K k)) j * V j r := by rfl

/-- Entrywise evaluation of `scaledAttentionHead`. -/
@[simp]
theorem scaledAttentionHead_apply (scale : ℝ) {ctx dv : ℕ}
    (Q K V : Matrix (Fin ctx) (Fin dv) ℝ) (i : Fin ctx) (r : Fin dv) :
    scaledAttentionHead scale Q K V i r = ∑ j : Fin ctx,
      Finset.univ.softmax (fun k : Fin ctx ↦ scale * dotProduct (Q i) (K k)) j * V j r := by rfl

/-- Convex-hull row bound: every output row of `scaledAttentionHead` is bounded in `ℓ_∞` by the
maximum `ℓ_∞` norm among the value rows `V j`. -/
theorem norm_scaledAttentionHead_row_le {ctx dv : ℕ} [NeZero ctx] (scale : ℝ)
    (Q K V : Matrix (Fin ctx) (Fin dv) ℝ) (i : Fin ctx) :
    ‖WithLp.toLp ⊤ (scaledAttentionHead scale Q K V i)‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin ctx ↦ ‖WithLp.toLp ⊤ (V j)‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin ctx ↦ ‖WithLp.toLp ⊤ (V j)‖)
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans
    (Finset.le_sup' (fun j : Fin ctx ↦ ‖WithLp.toLp ⊤ (V j)‖)
      (Finset.mem_univ ⟨0, NeZero.pos ctx⟩))
  rcases eq_or_ne dv 0 with rfl | hdv
  · rw [Subsingleton.elim (WithLp.toLp (p := ⊤) (scaledAttentionHead scale Q K V i)) 0, norm_zero]
    exact hM_nonneg
  · have : Nonempty (Fin dv) := ⟨⟨0, Nat.pos_of_ne_zero hdv⟩⟩
    set w := Finset.univ.softmax (fun k : Fin ctx ↦ scale * dotProduct (Q i) (K k))
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun r ↦ ?_
    have hval : ∀ j : Fin ctx, |V j r| ≤ M := fun j ↦
      (by simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) (V j)) r : |V j r| ≤ _).trans
        (Finset.le_sup' (fun k : Fin ctx ↦ ‖WithLp.toLp ⊤ (V k)‖) (Finset.mem_univ j))
    calc ‖(WithLp.toLp (p := ⊤) (scaledAttentionHead scale Q K V i)).ofLp r‖
        = |∑ j : Fin ctx, w j * V j r| := by simp [w]
      _ ≤ ∑ j : Fin ctx, |w j * V j r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin ctx, w j * |V j r| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ j)]
      _ ≤ ∑ j : Fin ctx, w j * M := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hval j) (Finset.softmax_nonneg _ _ j)
      _ = (∑ j : Fin ctx, w j) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [Finset.sum_softmax Finset.univ_nonempty, one_mul]

/-- Width-independent `1 / dv` attention logit bound under row normalization (`(p, mean) → ∞`). -/
theorem abs_attentionLogit_rowNorm_le {dv : ℕ} [NeZero dv] (qVec kVec : Fin dv → ℝ) :
    |dotProduct qVec kVec / (dv : ℝ)| ≤ ‖WithLp.toLp ⊤ qVec‖ * ‖WithLp.toLp ⊤ kVec‖ := by
  have hdv : (0 : ℝ) < dv := Nat.cast_pos.mpr (NeZero.pos dv)
  rw [abs_div, abs_of_pos hdv, div_le_iff₀ hdv]
  calc |dotProduct qVec kVec|
      ≤ ∑ r : Fin dv, |qVec r * kVec r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin dv, ‖WithLp.toLp ⊤ qVec‖ * ‖WithLp.toLp ⊤ kVec‖ := by
        refine Finset.sum_le_sum fun r _ ↦ (abs_mul _ _).trans_le
          (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _))
        · simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) qVec) r
        · simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) kVec) r
    _ = ‖WithLp.toLp ⊤ qVec‖ * ‖WithLp.toLp ⊤ kVec‖ * (dv : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Width-independent `dv^{-max(1, 2/q)}` attention logit bound under column normalization. -/
theorem abs_attentionLogit_colNorm_le {q : ℝ≥0∞} (hq : 1 ≤ q) {dv : ℕ} [NeZero dv]
    (qVec kVec : Fin dv → ℝ) :
    |dotProduct qVec kVec / (dv : ℝ) ^ max (1 : ℝ) (2 / q.toReal)| ≤
      ‖toMeanLp q qVec‖ * ‖toMeanLp q kVec‖ := by
  have hscale : 0 < (dv : ℝ) ^ max (1 : ℝ) (2 / q.toReal) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos dv)) _
  rw [abs_div, abs_of_pos hscale, div_le_iff₀ hscale, dotProduct]
  have hhol := abs_sum_mul_le_meanLp hq hq qVec kVec
  rw [show 1 / q.toReal + 1 / q.toReal = 2 / q.toReal by ring] at hhol
  exact hhol.trans_eq (by ring)

/-- At `q = ∞`, `dv ^ max(1, 2/q)` collapses to `dv`, recovering `1 / dv` `μP` scaling. -/
theorem attentionScale_colNorm_top (dv : ℕ) :
    (dv : ℝ) ^ max (1 : ℝ) (2 / (⊤ : ℝ≥0∞).toReal) = (dv : ℝ) := by simp

/-- Specialization of `abs_attentionLogit_colNorm_le` at `q = ∞` recovering `1 / dv` scaling. -/
theorem abs_attentionLogit_colNorm_top_le {dv : ℕ} [NeZero dv] (qVec kVec : Fin dv → ℝ) :
    |dotProduct qVec kVec / (dv : ℝ)| ≤ ‖WithLp.toLp ⊤ qVec‖ * ‖WithLp.toLp ⊤ kVec‖ := by
  simpa using abs_attentionLogit_colNorm_le (q := ⊤) le_top qVec kVec

end SelfAttention

/-! ### Induced predictor class and excess risk (`template.tex:3653-3733`) -/

section ExcessRisk

/-- Predictor hypothesis class induced by evaluating the neural network over `weightBall`. -/
noncomputable def netHypothesisClass (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h d w : ℕ) (σ : ℝ → ℝ) (C : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  (fun Θ x ↦ evalNet σ x Θ) '' weightBall p q h d w C

/-- Definitional equation for `netHypothesisClass`. -/
theorem netHypothesisClass_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h d w : ℕ) (σ : ℝ → ℝ) (C : ℝ) :
    netHypothesisClass p q h d w σ C = (fun Θ x ↦ evalNet σ x Θ) '' weightBall p q h d w C := by
  rfl

/-- Membership characterization for `netHypothesisClass`. -/
@[simp, grind =]
theorem mem_netHypothesisClass_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {h d w : ℕ} {σ : ℝ → ℝ} {C : ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ netHypothesisClass p q h d w σ C ↔
      ∃ Θ ∈ weightBall p q h d w C, (fun x ↦ evalNet σ x Θ) = f := by rfl

/-- For `0 ≤ C`, `netHypothesisClass p q h d w σ C` is nonempty (witnessed by zero weights). -/
theorem netHypothesisClass_nonempty {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h d w : ℕ) (σ : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (netHypothesisClass p q h d w σ C).Nonempty :=
  ⟨fun x ↦ evalNet σ x (0 : NetWeights p q h d w), 0, by simp [hC], rfl⟩

/-- Monotonicity of `netHypothesisClass` with respect to the parameter-ball radius `C₁ ≤ C₂`. -/
theorem netHypothesisClass_mono_radius {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h d w : ℕ) (σ : ℝ → ℝ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    netHypothesisClass p q h d w σ C₁ ⊆ netHypothesisClass p q h d w σ C₂ := by
  rw [netHypothesisClass_def, netHypothesisClass_def, weightBall_def, weightBall_def]
  exact Set.image_mono (Metric.closedBall_subset_closedBall hC)

/-- Supervised excess-risk decomposition into approximation, optimization, and generalization. -/
theorem excess_risk_le_approx_opt_gen {H : Type*} {F : Set H}
    (popRisk empRisk : H → ℝ) (hStar hHat hStarF : H) (hhHat : hHat ∈ F) (hhStarF : hStarF ∈ F)
    (hBddAbove : BddAbove ((fun f ↦ |empRisk f - popRisk f|) '' F)) :
    popRisk hHat - popRisk hStar ≤ (popRisk hStarF - popRisk hStar) +
      (empRisk hHat - empRisk hStarF) + 2 * sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) := by
  have h1 : popRisk hHat - empRisk hHat ≤ sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) := by
    refine (?_ : popRisk hHat - empRisk hHat ≤ |empRisk hHat - popRisk hHat|).trans
      (le_csSup hBddAbove ⟨hHat, hhHat, rfl⟩)
    rw [abs_sub_comm]; exact le_abs_self _
  have h2 : empRisk hStarF - popRisk hStarF ≤ sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) :=
    (le_abs_self _).trans (le_csSup hBddAbove ⟨hStarF, hhStarF, rfl⟩)
  linarith

/-- Supervised excess-risk bound matching the literal displayed Equation (9)
(`template.tex:3680–3707`) with `empRisk hHat - popRisk hStarF` under
`popRisk hStarF = sInf (popRisk '' F)`. -/
theorem excess_risk_le_sInf_displayed {H : Type*} {F : Set H}
    (popRisk empRisk : H → ℝ) (hStar hHat hStarF : H) (hhHat : hHat ∈ F)
    (hAttain : popRisk hStarF = sInf (popRisk '' F))
    (hBddAbove : BddAbove ((fun f ↦ |empRisk f - popRisk f|) '' F)) :
    popRisk hHat - popRisk hStar ≤ (sInf (popRisk '' F) - popRisk hStar) +
      (empRisk hHat - popRisk hStarF) + 2 * sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) := by
  rw [← hAttain]
  have hsup : |empRisk hHat - popRisk hHat| ≤ sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) :=
    le_csSup hBddAbove ⟨hHat, hhHat, rfl⟩
  have h0 : 0 ≤ sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) :=
    (abs_nonneg _).trans hsup
  have h1 : popRisk hHat - empRisk hHat ≤ sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) := by
    refine (?_ : popRisk hHat - empRisk hHat ≤ |empRisk hHat - popRisk hHat|).trans hsup
    rw [abs_sub_comm]; exact le_abs_self _
  linarith

/-- Empirical-risk-minimizer excess-risk bound without requiring `sInf` to be attained. -/
theorem excess_risk_le_of_erm {H : Type*} {F : Set H}
    (popRisk empRisk : H → ℝ) (hStar hHat : H) (hhHat : hHat ∈ F)
    (hERM : ∀ f ∈ F, empRisk hHat ≤ empRisk f)
    (hBddAbove : BddAbove ((fun f ↦ |empRisk f - popRisk f|) '' F)) :
    popRisk hHat - popRisk hStar ≤ (sInf (popRisk '' F) - popRisk hStar) +
      2 * sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) := by
  have hle : popRisk hHat - 2 * sSup ((fun f ↦ |empRisk f - popRisk f|) '' F) ≤
      sInf (popRisk '' F) :=
    le_csInf ⟨popRisk hHat, hHat, hhHat, rfl⟩ fun _ ⟨f, hf, hEq⟩ ↦ by
      subst hEq
      linarith [excess_risk_le_approx_opt_gen popRisk empRisk hStar hHat f hhHat hf hBddAbove,
        hERM f hf]
  linarith

/-- Restricting `F₁ ⊆ F₂` reduces uniform generalization error while enlarging infimal risk. -/
theorem gen_sup_le_and_approx_sInf_ge_of_subset {H : Type*} {F₁ F₂ : Set H}
    (popRisk empRisk : H → ℝ) (hF₁ : F₁.Nonempty) (hsub : F₁ ⊆ F₂)
    (hBddBelow : BddBelow (popRisk '' F₂))
    (hBddAbove : BddAbove ((fun f ↦ |empRisk f - popRisk f|) '' F₂)) :
    sSup ((fun f ↦ |empRisk f - popRisk f|) '' F₁) ≤
        sSup ((fun f ↦ |empRisk f - popRisk f|) '' F₂) ∧
      sInf (popRisk '' F₂) ≤ sInf (popRisk '' F₁) :=
  ⟨csSup_le_csSup hBddAbove (hF₁.image _) (Set.image_mono hsub),
    csInf_le_csInf hBddBelow (hF₁.image _) (Set.image_mono hsub)⟩

end ExcessRisk

/-! ### Stronger norms and optimization–approximation trade-offs (`template.tex:3764-3806`) -/

section StrongerNorm

/-- `normA` is stronger than `normB` if `{x | normA x ≤ 1} ⊆ {x | normB x ≤ 1}`. -/
def IsStrongerNorm {V : Type*} (normA normB : V → ℝ) : Prop :=
  {x : V | normA x ≤ 1} ⊆ {x : V | normB x ≤ 1}

/-- Definitional equation for `IsStrongerNorm`. -/
theorem isStrongerNorm_def {V : Type*} (normA normB : V → ℝ) :
    IsStrongerNorm normA normB = ({x : V | normA x ≤ 1} ⊆ {x : V | normB x ≤ 1}) := by rfl

/-- Pointwise unit-ball characterization of `IsStrongerNorm`. -/
@[simp, grind =]
theorem isStrongerNorm_iff {V : Type*} {normA normB : V → ℝ} :
    IsStrongerNorm normA normB ↔ ∀ x : V, normA x ≤ 1 → normB x ≤ 1 := by rfl

/-- For real seminorms `pA, pB` with definite `pA`, `IsStrongerNorm pA pB` is equivalent to
`∀ x, pB x ≤ pA x`. -/
theorem isStrongerNorm_seminorm_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {pA pB : Seminorm ℝ V} (hpA : ∀ x, pA x = 0 → x = 0) :
    IsStrongerNorm pA pB ↔ ∀ x, pB x ≤ pA x := by
  rw [isStrongerNorm_iff]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ (h x).trans hx⟩
  rcases eq_or_lt_of_le (apply_nonneg pA x) with h0 | hpos
  · rw [hpA x h0.symm, map_zero, map_zero]
  · have hy : pA ((pA x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hBy := h ((pA x)⁻¹ • x) hy
    rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos,
      mul_one] at hBy

/-- Pointwise norm dominance induced by `IsStrongerNorm` across a linear equivalence. -/
theorem norm_map_le_of_isStrongerNorm {E_A E_B : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [NormedAddCommGroup E_B] [NormedSpace ℝ E_B]
    {e : E_A ≃ₗ[ℝ] E_B}
    (he : IsStrongerNorm (fun x : E_A ↦ ‖x‖) (fun x : E_A ↦ ‖e x‖)) (x : E_A) :
    ‖e x‖ ≤ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy : ‖(‖x‖)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hBy := isStrongerNorm_iff.mp he ((‖x‖)⁻¹ • x) hy
    rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos,
      mul_one] at hBy

/-- Closed-ball contraction under a stronger norm: `e '' closedBall 0 C ⊆ closedBall 0 C`. -/
theorem image_closedBall_subset_of_isStrongerNorm {E_A E_B : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [NormedAddCommGroup E_B] [NormedSpace ℝ E_B]
    {e : E_A ≃ₗ[ℝ] E_B}
    (he : IsStrongerNorm (fun x : E_A ↦ ‖x‖) (fun x : E_A ↦ ‖e x‖)) (C : ℝ) :
    e '' Metric.closedBall 0 C ⊆ Metric.closedBall 0 C := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact (norm_map_le_of_isStrongerNorm he x).trans hx

/-- `M`-Lipschitz preservation on `e ⁻¹' s` under a stronger norm (`0 ≤ M`). -/
theorem lipschitz_comp_of_isStrongerNorm {E_A E_B : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [NormedAddCommGroup E_B] [NormedSpace ℝ E_B]
    {e : E_A ≃ₗ[ℝ] E_B} (he : IsStrongerNorm (fun x : E_A ↦ ‖x‖) (fun x : E_A ↦ ‖e x‖))
    {s : Set E_B} {M : ℝ} (hM : 0 ≤ M) {f : E_B → ℝ}
    (hf : ∀ u ∈ s, ∀ v ∈ s, |f u - f v| ≤ M * ‖u - v‖) :
    ∀ x ∈ e ⁻¹' s, ∀ y ∈ e ⁻¹' s, |(f ∘ e) x - (f ∘ e) y| ≤ M * ‖x - y‖ := fun x hx y hy ↦
  (hf (e x) hx (e y) hy).trans
    (map_sub e x y ▸ mul_le_mul_of_nonneg_left (norm_map_le_of_isStrongerNorm he (x - y)) hM)

/-- `L`-smoothness (`Optimization.IsLSmoothOn`) preservation under a stronger norm (`0 ≤ L`). -/
theorem isLSmoothOn_comp_of_isStrongerNorm {E_A E_B : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [NormedAddCommGroup E_B] [NormedSpace ℝ E_B]
    {e : E_A ≃ₗ[ℝ] E_B} (he : IsStrongerNorm (fun x : E_A ↦ ‖x‖) (fun x : E_A ↦ ‖e x‖))
    {s : Set E_B} {L : ℝ} (hL : 0 ≤ L) {f : E_B → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : Optimization.IsLSmoothOn s L f) :
    Optimization.IsLSmoothOn (e ⁻¹' s) L (f ∘ e) := by
  let eCLM : E_A →L[ℝ] E_B := (e : E_A →ₗ[ℝ] E_B).mkContinuous 1 fun x ↦ by
    rw [one_mul]; exact norm_map_le_of_isStrongerNorm he x
  have heCLM_norm : ‖eCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hcomp_fderiv : ∀ u : E_A, fderiv ℝ (f ∘ e) u = (fderiv ℝ f (e u)).comp eCLM := fun u ↦ by
    have hfun : f ∘ (e : E_A → E_B) = f ∘ (eCLM : E_A → E_B) := rfl
    rw [hfun, fderiv_comp u (hf_diff (eCLM u)) eCLM.differentiableAt, eCLM.fderiv]; rfl
  intro x hx y hy
  rw [hcomp_fderiv x, hcomp_fderiv y, ← ContinuousLinearMap.sub_comp]
  calc ‖(fderiv ℝ f (e x) - fderiv ℝ f (e y)).comp eCLM‖
      ≤ ‖fderiv ℝ f (e x) - fderiv ℝ f (e y)‖ * ‖eCLM‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (L * ‖e x - e y‖) * 1 := mul_le_mul (hf (e x) hx (e y) hy) heCLM_norm (norm_nonneg _)
        (mul_nonneg hL (norm_nonneg _))
    _ = L * ‖e (x - y)‖ := by rw [mul_one, ← map_sub]
    _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left (norm_map_le_of_isStrongerNorm he (x - y)) hL

/-- Matrix operator-norm comparison: for `1 ≤ p₁ ≤ p₂` and `1 ≤ q₁ ≤ q₂`, `meanOpNorm p₁ q₂` is
stronger than `meanOpNorm p₂ q₁`. -/
theorem isStrongerNorm_meanOpNorm {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (m n : ℕ) :
    IsStrongerNorm (meanOpNorm p₁ q₂ (m := m) (n := n))
      (meanOpNorm p₂ q₁ (m := m) (n := n)) :=
  isStrongerNorm_iff.mpr fun D hD ↦
    (meanOpNorm_mono_left_right (Fact.out : 1 ≤ p₁) hp (Fact.out : 1 ≤ q₁) hq D).trans hD

private theorem netWeights_ext {p q : ℝ≥0∞} {h d w : ℕ} {A B : NetWeights p q h d w}
    (hw₁ : A.w₁ = B.w₁) (hwMid : A.wMid = B.wMid) (hwLast : A.wLast = B.wLast)
    (hb₁ : A.b₁ = B.b₁) (hbMid : A.bMid = B.bMid) (hbLast : A.bLast = B.bLast) : A = B := by
  rw [← NetWeights.mkRaw_eta A, ← NetWeights.mkRaw_eta B, hw₁, hwMid, hwLast, hb₁, hbMid, hbLast]

/-- Canonical linear equivalence identifying neural-network parameter tuples across geometries. -/
def netWeightsCast (p₁ q₁ p₂ q₂ : ℝ≥0∞) (h d w : ℕ) :
    NetWeights p₁ q₁ h d w ≃ₗ[ℝ] NetWeights p₂ q₂ h d w where
  toFun Θ := NetWeights.mkRaw Θ.w₁ Θ.wMid Θ.wLast Θ.b₁ Θ.bMid Θ.bLast
  invFun Θ := NetWeights.mkRaw Θ.w₁ Θ.wMid Θ.wLast Θ.b₁ Θ.bMid Θ.bLast
  left_inv _ := netWeights_ext (by simp) (funext fun _ ↦ by simp) (by simp)
    (by simp) (funext fun _ ↦ by simp) (by simp)
  right_inv _ := netWeights_ext (by simp) (funext fun _ ↦ by simp) (by simp)
    (by simp) (funext fun _ ↦ by simp) (by simp)
  map_add' _ _ := netWeights_ext (by simp) (funext fun _ ↦ by simp) (by simp)
    (by simp) (funext fun _ ↦ by simp) (by simp)
  map_smul' _ _ := netWeights_ext (by simp) (funext fun _ ↦ by simp) (by simp)
    (by simp) (funext fun _ ↦ by simp) (by simp)

/-- Pointwise evaluation of `netWeightsCast`. -/
@[simp]
theorem netWeightsCast_apply (p₁ q₁ p₂ q₂ : ℝ≥0∞) (h d w : ℕ) (Θ : NetWeights p₁ q₁ h d w) :
    netWeightsCast p₁ q₁ p₂ q₂ h d w Θ =
      NetWeights.mkRaw Θ.w₁ Θ.wMid Θ.wLast Θ.b₁ Θ.bMid Θ.bLast := by rfl

private theorem actHidden_netWeightsCast {p₁ q₁ p₂ q₂ : ℝ≥0∞} {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (Θ : NetWeights p₁ q₁ h d w) :
    ∀ (k : ℕ) (hk : k ≤ h),
      actHidden σ x (netWeightsCast p₁ q₁ p₂ q₂ h d w Θ) k hk = actHidden σ x Θ k hk
  | 0, _ => by
      ext r; rw [actHidden_eq_comp_preAct, actHidden_eq_comp_preAct, preActHidden_zero,
        preActHidden_zero]; simp
  | k + 1, hk => by
      ext r; rw [actHidden_eq_comp_preAct, actHidden_eq_comp_preAct, preActHidden_succ,
        preActHidden_succ, actHidden_netWeightsCast σ x Θ k (Nat.le_of_succ_le hk)]; simp

/-- Network evaluation `evalNet` is invariant under `netWeightsCast`. -/
theorem evalNet_netWeightsCast {p₁ q₁ p₂ q₂ : ℝ≥0∞} {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (Θ : NetWeights p₁ q₁ h d w) :
    evalNet σ x (netWeightsCast p₁ q₁ p₂ q₂ h d w Θ) = evalNet σ x Θ := by
  rw [evalNet_apply, evalNet_apply, preActLast_apply, preActLast_apply,
    actHidden_netWeightsCast σ x Θ h le_rfl]; simp

/-- For `1 ≤ p₁ ≤ p₂` and `1 ≤ q₁ ≤ q₂`, the block parameter norm on `NetWeights p₁ q₂ h d w` is
stronger than the block parameter norm on `NetWeights p₂ q₁ h d w`. -/
theorem isStrongerNorm_netWeightsCast {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (h d w : ℕ) :
    IsStrongerNorm (fun Θ : NetWeights p₁ q₂ h d w ↦ ‖Θ‖)
      (fun Θ : NetWeights p₁ q₂ h d w ↦ ‖netWeightsCast p₁ q₂ p₂ q₁ h d w Θ‖) := by
  have hp₁ : 1 ≤ p₁ := Fact.out
  have hq₁ : 1 ≤ q₁ := Fact.out
  rw [isStrongerNorm_iff]; intro Θ hΘ
  rw [norm_netWeights_le_iff zero_le_one] at hΘ ⊢
  simp only [netWeightsCast_apply, NetWeights.w₁_mkRaw, NetWeights.wMid_mkRaw,
    NetWeights.wLast_mkRaw, NetWeights.b₁_mkRaw, NetWeights.bMid_mkRaw, NetWeights.bLast_mkRaw]
  refine ⟨?_, fun i ↦ (meanOpNorm_mono_left_right hp₁ hp hq₁ hq (Θ.wMid i)).trans (hΘ.2.1 i),
    (meanOpNorm_mono_left_right hp₁ hp le_top le_rfl Θ.wLast).trans hΘ.2.2.1,
    hΘ.2.2.2.1, fun i ↦ hΘ.2.2.2.2.1 i, hΘ.2.2.2.2.2⟩
  refine (lpToMeanOpNorm_le_of_forall 1 q₁ _ (lpToMeanOpNorm_nonneg 1 q₂ Θ.w₁) fun x ↦ ?_).trans
    hΘ.1
  exact (norm_toMeanLp_mono hq₁ hq _).trans (lpToMeanOpNorm_mul_vec_le 1 q₂ Θ.w₁ x)

/-- Stronger parameter geometry `(p₁, q₂)` (`p₁ ≤ p₂`, `q₁ ≤ q₂`) induces a smaller neural
predictor hypothesis class than `(p₂, q₁)`. -/
theorem netHypothesisClass_subset_of_le {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (h d w : ℕ) (σ : ℝ → ℝ) (C : ℝ) :
    netHypothesisClass p₁ q₂ h d w σ C ⊆ netHypothesisClass p₂ q₁ h d w σ C := by
  rintro _ ⟨Θ, hΘ, rfl⟩
  refine ⟨netWeightsCast p₁ q₂ p₂ q₁ h d w Θ, ?_, funext fun x ↦ evalNet_netWeightsCast σ x Θ⟩
  rw [weightBall_def] at hΘ ⊢
  exact image_closedBall_subset_of_isStrongerNorm
    (isStrongerNorm_netWeightsCast hp hq h d w) C ⟨Θ, hΘ, rfl⟩

end StrongerNorm

/-! ### Square-matrix admissible weight scaling (`template.tex:3829-3917`) -/

section WeightScaleComparison

private theorem meanOpNorm_square_eq_rpow_mul_opNorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {w : ℕ} [NeZero w] (W : Matrix (Fin w) (Fin w) ℝ) :
    meanOpNorm p q W = (w : ℝ) ^ (1 / p.toReal - 1 / q.toReal) * opNorm p q W := by
  have hw : (0 : ℝ) < w := Nat.cast_pos.mpr (NeZero.pos w)
  set c : ℝ := (w : ℝ) ^ (1 / p.toReal - 1 / q.toReal)
  have hc : 0 < c := Real.rpow_pos_of_pos hw _
  have hexp : (w : ℝ) ^ (-(q.toReal)⁻¹) = c * (w : ℝ) ^ (-(p.toReal)⁻¹) := by
    dsimp [c]; rw [← Real.rpow_add hw]; congr 1; simp only [one_div]; ring
  refine le_antisymm
    (meanOpNorm_le_of_forall p q W (mul_nonneg hc.le (opNorm_nonneg p q W)) fun x ↦ ?_) ?_
  · rw [norm_toMeanLp_eq_mul_piLp q, norm_toMeanLp_eq_mul_piLp p, hexp]
    exact (mul_le_mul_of_nonneg_left (opNorm_mul_vec_le p q W x)
      (mul_nonneg hc.le (Real.rpow_nonneg hw.le (-(p.toReal)⁻¹)))).trans_eq (by ring)
  · rw [← le_div_iff₀' hc]
    refine opNorm_le_of_forall p q W (div_nonneg (meanOpNorm_nonneg p q W) hc.le) fun x ↦ ?_
    have hx := meanOpNorm_mul_vec_le p q W x
    rw [norm_toMeanLp_eq_mul_piLp q, norm_toMeanLp_eq_mul_piLp p, hexp] at hx
    rw [← mul_le_mul_iff_right₀ (mul_pos hc (Real.rpow_pos_of_pos hw (-(p.toReal)⁻¹)))]
    exact hx.trans_eq (by field_simp [hc.ne'])

/-- Under Muon `(2, mean) → (2, mean)` geometry on a square `w × w` matrix, `meanOpNorm 2 2 W`
equals the classical spectral norm `opNorm 2 2 W` (`O(1)` admissible weight scale). -/
theorem meanOpNorm_muon_square_eq {w : ℕ} [NeZero w] (W : Matrix (Fin w) (Fin w) ℝ) :
    meanOpNorm 2 2 W = opNorm 2 2 W := by
  rw [meanOpNorm_square_eq_rpow_mul_opNorm 2 2 W, sub_self, Real.rpow_zero, one_mul]

/-- Under column normalization `(1, mean) → (q, mean)` (`1 ≤ q < ∞`) on a `w × w` matrix,
the unit ball scales as `opNorm 1 q W ≤ w^{-(q - 1)/q}`. -/
theorem meanOpNorm_colNorm_square_le_one_iff {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqTop : q ≠ ⊤)
    {w : ℕ} [NeZero w] (W : Matrix (Fin w) (Fin w) ℝ) :
    meanOpNorm 1 q W ≤ 1 ↔ opNorm 1 q W ≤ (w : ℝ) ^ (-((q.toReal - 1) / q.toReal)) := by
  have hw : (0 : ℝ) < w := Nat.cast_pos.mpr (NeZero.pos w)
  have hq0 : q.toReal ≠ 0 :=
    (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hqTop).ne'
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal = (q.toReal - 1) / q.toReal := by
    simp only [ENNReal.toReal_one, div_one]; field_simp [hq0]
  rw [meanOpNorm_square_eq_rpow_mul_opNorm 1 q W, hexp,
    ← le_div_iff₀' (Real.rpow_pos_of_pos hw _), one_div, ← Real.rpow_neg hw.le]

/-- Under row normalization `(p, mean) → ∞` (`1 ≤ p ≤ ∞`) on a `w × w` matrix,
the unit ball scales as `opNorm p ⊤ W ≤ w^{-1/p}`. -/
theorem meanOpNorm_rowNorm_square_le_one_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℕ} [NeZero w] (W : Matrix (Fin w) (Fin w) ℝ) :
    meanOpNorm p ⊤ W ≤ 1 ↔ opNorm p ⊤ W ≤ (w : ℝ) ^ (-(1 / p.toReal)) := by
  have hw : (0 : ℝ) < w := Nat.cast_pos.mpr (NeZero.pos w)
  rw [meanOpNorm_square_eq_rpow_mul_opNorm p ⊤ W]
  simp only [ENNReal.toReal_top, div_zero, sub_zero]
  rw [← le_div_iff₀' (Real.rpow_pos_of_pos hw (1 / p.toReal)),
    one_div (a := (w : ℝ) ^ (1 / p.toReal)), ← Real.rpow_neg hw.le]

/-- Non-strict exponent sandwich `1 / p ≤ 1 / 2 ≤ (q - 1) / q` for all `2 ≤ p` and `2 ≤ q`. -/
theorem row_vs_col_exponent_le {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    1 / p ≤ 1 / 2 ∧ 1 / 2 ≤ (q - 1) / q :=
  ⟨one_div_le_one_div_of_le zero_lt_two hp,
    (div_le_div_iff₀ zero_lt_two (zero_lt_two.trans_le hq)).mpr (by linarith)⟩

/-- Sharp strict-inequality characterization: for `2 ≤ p` and `2 ≤ q`,
`1 / p < (q - 1) / q` holds if and only if `2 < p ∨ 2 < q`. -/
theorem row_vs_col_exponent_lt_iff {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    1 / p < (q - 1) / q ↔ 2 < p ∨ 2 < q := by
  have hsand := row_vs_col_exponent_le hp hq
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rw [le_antisymm hnot.1 hp, le_antisymm hnot.2 hq] at hlt
    norm_num at hlt
  · rintro (hp_gt | hq_gt)
    · exact (one_div_lt_one_div_of_lt zero_lt_two hp_gt).trans_le hsand.2
    · exact hsand.1.trans_lt
        ((div_lt_div_iff₀ zero_lt_two (zero_lt_two.trans_le hq)).mpr (by linarith))

/-- Non-strict width-scale dominance `w^{-(q-1)/q} ≤ w^{-1/p}` for `1 ≤ w`, `2 ≤ p`, `2 ≤ q`. -/
theorem col_scale_le_row_scale {w : ℝ} (hw : 1 ≤ w) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    w ^ (-((q - 1) / q)) ≤ w ^ (-(1 / p)) := by
  have hsand := row_vs_col_exponent_le hp hq
  exact Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg (hsand.1.trans hsand.2))

/-- Strict width-scale separation `w^{-(q-1)/q} < w^{-1/p}` for `1 < w`, `2 ≤ p`, `2 ≤ q`, and
`2 < p ∨ 2 < q`: column normalization shrinks admissible weights faster than row normalization. -/
theorem col_scale_lt_row_scale {w : ℝ} (hw : 1 < w) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hstrict : 2 < p ∨ 2 < q) :
    w ^ (-((q - 1) / q)) < w ^ (-(1 / p)) :=
  Real.rpow_lt_rpow_of_exponent_lt hw
    (neg_lt_neg ((row_vs_col_exponent_lt_iff hp hq).mpr hstrict))

end WeightScaleComparison

end Papers.arxiv_2603_09952
