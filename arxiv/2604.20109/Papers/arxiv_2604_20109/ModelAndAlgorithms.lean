module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Pan, Ruisong Zhou, Haijun Zou,
   Tianyou Li, Zaiwen Wen, "Learning to Solve the Quadratic Assignment Problem with Warm-Started
   MCMC Finetuning", arXiv:2604.20109 (v1), https://arxiv.org/abs/2604.20109. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20109.QAP
public import Papers.arxiv_2604_20109.GradientEstimator
public import PaperLib.Analysis.Matrix.SinkhornScaling.Taylor
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import TauCeti.Data.Matrix.Sinkhorn.Log
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Cross-Graph Attention Network, Sinkhorn Heatmaps, and Pretraining / Finetuning Algorithms

Formalization under standard Lean axioms of the neural heatmap architecture and training
procedures from `arXiv:2604.20109`:
- Initial node features (`cganInitFeatures`, `cganInitEmbed`, `block_cganInitEmbed_eq`),
  edge-centered graph convolution layers (`matMean`, `centeredMat`, `gcnLayer`, `cganGcnStack`,
  `blockDiag_gcn_eq`), cross-graph attention layers (`Matrix.rowSoftmax`, `crossAttnLayer`,
  `cganAttnStack`, `blockOffDiag_crossAttn_eq`), log-domain Sinkhorn normalization
  (`Finset.logSumExp`, `logSinkhornRowStep`, `logSinkhornColStep`, `logSinkhorn`, and the bridge
  `logSinkhorn_succ_eq_transpose_logSinkhornPlan` to `TauCeti`'s `Matrix.logSinkhornPlan`), full
  forward heatmap (`cganHeatmap`, `cganForward`, `abs_cganForwardLogits_lt`,
  `sum_exp_col_cganForward_succ`), and direct BM heatmap (`bmDirectHeatmap`).
- Pushforward training losses (`ebmPushforwardLoss`, `ebmPushforwardLoss_eq`,
  `plmaPushforwardLoss`, `plmaPushforwardLoss_eq`), batched pretraining gradient estimation
  (`pretrainBatchGradEst`, `pretrainBatchGradEst_unbiased`,
  `pretrainBatchGradEst_pushforward_unbiased`), warm-started MCMC finetuning gradient estimation
  (`finetuneBatchGradEst`, `finetuneBatchGradEst_unbiased_of_iid`), and within-group best
  retention (`withinGroupBest`, `cost_withinGroupBest_le`, `withinGroupBest_localImprove_le`).
- Concrete `Fin 2` witnesses.
-/

public section

namespace Papers.arxiv_2604_20109

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix Function Papers.arxiv_2604_20109

/-! ### Cross-graph attention network and log-domain Sinkhorn heatmaps -/

section CrossGraphAttention

/-- Mean of all entries of an `ι × ι` real matrix. -/
noncomputable def matMean {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  (∑ i, ∑ j, A i j) / ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ)

/-- Function-level definition of `matMean`. -/
theorem matMean_def {ι : Type*} [Fintype ι] :
    matMean (ι := ι) =
      fun A ↦ (∑ i, ∑ j, A i j) / ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by rfl

/-- Evaluation formula for `matMean`. -/
@[simp, grind =]
theorem matMean_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    matMean A = (∑ i, ∑ j, A i j) / ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by rfl

/-- Mean-centered matrix $A - \bar{a}\mathbf{1}\mathbf{1}^{\mathsf{T}}$. -/
noncomputable def centeredMat {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A - Matrix.of (fun _ _ ↦ matMean A)

/-- Function-level definition of `centeredMat`. -/
theorem centeredMat_def {ι : Type*} [Fintype ι] :
    centeredMat (ι := ι) = fun A ↦ A - Matrix.of (fun _ _ ↦ matMean A) := by rfl

/-- Entrywise evaluation formula for `centeredMat`. -/
@[simp, grind =]
theorem centeredMat_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    centeredMat A i j = A i j - matMean A := by rfl

/-- Entries of `centeredMat A` sum to `0` on any nonempty finite index type. -/
theorem sum_centeredMat_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∑ i : ι, ∑ j : ι, centeredMat A i j = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [centeredMat_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, matMean_apply, Nat.cast_mul]
  field_simp; ring

private lemma fromBlocks_mul_elim {ι : Type*} [Fintype ι] {d : ℕ}
    (A B C D : Matrix ι ι ℝ) (X Y : Matrix ι (Fin d) ℝ) :
    (Matrix.fromBlocks A B C D * Matrix.of (Sum.elim X Y)).submatrix Sum.inl id =
        A * X + B * Y ∧
      (Matrix.fromBlocks A B C D * Matrix.of (Sum.elim X Y)).submatrix Sum.inr id =
        C * X + D * Y := by
  constructor <;> (ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply]; rfl)

/-- One edge-centered GCN message-passing layer updating `(H_D, H_F)` (`eq:gcn`). -/
noncomputable def gcnLayer {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ) (D F : Matrix ι ι ℝ)
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_D W_F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix ι (Fin d) ℝ × Matrix ι (Fin d) ℝ :=
  (((centeredMat D) * (H_D * W_D)).map σ, ((centeredMat F) * (H_F * W_F)).map σ)

/-- Function-level definition of `gcnLayer`. -/
theorem gcnLayer_def {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ) (D F : Matrix ι ι ℝ)
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_D : Matrix (Fin d) (Fin d) ℝ) :
    gcnLayer σ D F H_D H_F W_D = fun W_F ↦
      (((centeredMat D) * (H_D * W_D)).map σ, ((centeredMat F) * (H_F * W_F)).map σ) := by rfl

/-- Evaluation formula for `gcnLayer`. -/
@[simp, grind =]
theorem gcnLayer_apply {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ) (D F : Matrix ι ι ℝ)
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_D W_F : Matrix (Fin d) (Fin d) ℝ) :
    gcnLayer σ D F H_D H_F W_D W_F =
      (((centeredMat D) * (H_D * W_D)).map σ, ((centeredMat F) * (H_F * W_F)).map σ) := by rfl

/-- Block-diagonal product identity for the pre-activation matrix of `gcnLayer` (`eq:gcn`). -/
theorem blockDiag_gcn_eq {ι : Type*} [Fintype ι] {d : ℕ} (D F : Matrix ι ι ℝ)
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_D W_F : Matrix (Fin d) (Fin d) ℝ) :
    let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
      Matrix.fromBlocks (centeredMat D) 0 0 (centeredMat F)
    let V : Matrix (ι ⊕ ι) (Fin d) ℝ := Matrix.of (Sum.elim (H_D * W_D) (H_F * W_F))
    (B * V).submatrix Sum.inl id = centeredMat D * (H_D * W_D) ∧
      (B * V).submatrix Sum.inr id = centeredMat F * (H_F * W_F) := by
  intro B V
  simpa [B, V] using
    fromBlocks_mul_elim (centeredMat D) 0 0 (centeredMat F) (H_D * W_D) (H_F * W_F)

/-- Every row of `Matrix.rowSoftmax A` sums to `1` on any nonempty finite index type. -/
theorem rowSoftmax_mulVec_one {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    Matrix.rowSoftmax A *ᵥ 1 = 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  exact Matrix.sum_rowSoftmax A i

/-- Cross-graph attention layer updating `(H_D, H_F)` with residual and `mlp` (`eq:att`). -/
noncomputable def crossAttnLayer {ι : Type*} [Fintype ι] {d : ℕ}
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_Dq W_Dk W_Fq W_Fk : Matrix (Fin d) (Fin d) ℝ)
    (mlp : Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) :
    Matrix ι (Fin d) ℝ × Matrix ι (Fin d) ℝ :=
  (H_D + mlp (Matrix.rowSoftmax (H_D * W_Dq * (H_F * W_Dk)ᵀ) * (H_F * W_Fk)),
    H_F + mlp (Matrix.rowSoftmax (H_F * W_Fq * (H_D * W_Fk)ᵀ) * (H_D * W_Dk)))

/-- Function-level definition of `crossAttnLayer`. -/
theorem crossAttnLayer_def {ι : Type*} [Fintype ι] {d : ℕ}
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_Dq W_Dk W_Fq W_Fk : Matrix (Fin d) (Fin d) ℝ) :
    crossAttnLayer H_D H_F W_Dq W_Dk W_Fq W_Fk = fun mlp ↦
      (H_D + mlp (Matrix.rowSoftmax (H_D * W_Dq * (H_F * W_Dk)ᵀ) * (H_F * W_Fk)),
        H_F + mlp (Matrix.rowSoftmax (H_F * W_Fq * (H_D * W_Fk)ᵀ) * (H_D * W_Dk))) := by rfl

/-- Evaluation formula for `crossAttnLayer`. -/
@[simp, grind =]
theorem crossAttnLayer_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_Dq W_Dk W_Fq W_Fk : Matrix (Fin d) (Fin d) ℝ)
    (mlp : Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) :
    crossAttnLayer H_D H_F W_Dq W_Dk W_Fq W_Fk mlp =
      (H_D + mlp (Matrix.rowSoftmax (H_D * W_Dq * (H_F * W_Dk)ᵀ) * (H_F * W_Fk)),
        H_F + mlp (Matrix.rowSoftmax (H_F * W_Fq * (H_D * W_Fk)ᵀ) * (H_D * W_Dk))) := by rfl

/-- Block off-diagonal aggregation identity inside `crossAttnLayer` (`eq:att`). -/
theorem blockOffDiag_crossAttn_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (H_D H_F : Matrix ι (Fin d) ℝ) (W_Dq W_Dk W_Fq W_Fk : Matrix (Fin d) (Fin d) ℝ) :
    let E_D := Matrix.rowSoftmax (H_D * W_Dq * (H_F * W_Dk)ᵀ)
    let E_F := Matrix.rowSoftmax (H_F * W_Fq * (H_D * W_Fk)ᵀ)
    let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 0 E_D E_F 0
    let V : Matrix (ι ⊕ ι) (Fin d) ℝ := Matrix.of (Sum.elim (H_D * W_Dk) (H_F * W_Fk))
    (B * V).submatrix Sum.inl id = E_D * (H_F * W_Fk) ∧
      (B * V).submatrix Sum.inr id = E_F * (H_D * W_Dk) := by
  intro E_D E_F B V
  simpa [B, V, E_D, E_F] using fromBlocks_mul_elim 0 E_D E_F 0 (H_D * W_Dk) (H_F * W_Fk)

/-- One log-domain Sinkhorn row-normalization step subtracting row `Finset.logSumExp`. -/
noncomputable def logSinkhornRowStep {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ X i j - Finset.univ.logSumExp (fun k ↦ X i k)

/-- Function-level definition of `logSinkhornRowStep`. -/
theorem logSinkhornRowStep_def {ι : Type*} [Fintype ι] :
    logSinkhornRowStep (ι := ι) =
      fun X ↦ Matrix.of fun i j ↦ X i j - Finset.univ.logSumExp (fun k ↦ X i k) := by rfl

/-- Entrywise evaluation formula for `logSinkhornRowStep`. -/
@[simp, grind =]
theorem logSinkhornRowStep_apply {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (i j : ι) :
    logSinkhornRowStep X i j = X i j - Finset.univ.logSumExp (fun k ↦ X i k) := by rfl

/-- After `logSinkhornRowStep`, the exponentials of each row sum to `1`. -/
theorem sum_exp_logSinkhornRowStep {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (i : ι) :
    ∑ j : ι, Real.exp (logSinkhornRowStep X i j) = 1 := by
  have hi : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hpos : 0 < ∑ k : ι, Real.exp (X i k) := Finset.sum_exp_pos hi _
  simp_rw [logSinkhornRowStep_apply, Real.exp_sub, Finset.exp_logSumExp hi, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- One log-domain Sinkhorn column-normalization step subtracting column `Finset.logSumExp`. -/
noncomputable def logSinkhornColStep {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ X i j - Finset.univ.logSumExp (fun k ↦ X k j)

/-- Function-level definition of `logSinkhornColStep`. -/
theorem logSinkhornColStep_def {ι : Type*} [Fintype ι] :
    logSinkhornColStep (ι := ι) =
      fun X ↦ Matrix.of fun i j ↦ X i j - Finset.univ.logSumExp (fun k ↦ X k j) := by rfl

/-- Entrywise evaluation formula for `logSinkhornColStep`. -/
@[simp, grind =]
theorem logSinkhornColStep_apply {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (i j : ι) :
    logSinkhornColStep X i j = X i j - Finset.univ.logSumExp (fun k ↦ X k j) := by rfl

/-- After `logSinkhornColStep`, the exponentials of each column sum to `1`. -/
theorem sum_exp_logSinkhornColStep {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (j : ι) :
    ∑ i : ι, Real.exp (logSinkhornColStep X i j) = 1 := by
  have hj : (Finset.univ : Finset ι).Nonempty := ⟨j, Finset.mem_univ j⟩
  have hpos : 0 < ∑ k : ι, Real.exp (X k j) := Finset.sum_exp_pos hj _
  simp_rw [logSinkhornColStep_apply, Real.exp_sub, Finset.exp_logSumExp hj, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- `iters` iterations of alternating row-then-column log-domain Sinkhorn normalization. -/
noncomputable def logSinkhorn {ι : Type*} [Fintype ι] (iters : ℕ) (X : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Nat.rec X (fun _ cur ↦ logSinkhornColStep (logSinkhornRowStep cur)) iters

/-- Function-level definition of `logSinkhorn`. -/
theorem logSinkhorn_def {ι : Type*} [Fintype ι] (iters : ℕ) :
    logSinkhorn (ι := ι) iters =
      fun X ↦ Nat.rec X (fun _ cur ↦ logSinkhornColStep (logSinkhornRowStep cur)) iters := by rfl

/-- Evaluation formula for `logSinkhorn`. -/
theorem logSinkhorn_apply {ι : Type*} [Fintype ι] (iters : ℕ) (X : Matrix ι ι ℝ) :
    logSinkhorn iters X =
      Nat.rec X (fun _ cur ↦ logSinkhornColStep (logSinkhornRowStep cur)) iters := by rfl

/-- Zero iterations of `logSinkhorn` return the input matrix unchanged. -/
@[simp, grind =]
theorem logSinkhorn_zero {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) :
    logSinkhorn 0 X = X := by rfl

/-- Successor step of `logSinkhorn` applies row normalization followed by column normalization. -/
@[simp, grind =]
theorem logSinkhorn_succ {ι : Type*} [Fintype ι] (iters : ℕ) (X : Matrix ι ι ℝ) :
    logSinkhorn (iters + 1) X =
      logSinkhornColStep (logSinkhornRowStep (logSinkhorn iters X)) := by rfl

/-- After at least one iteration of `logSinkhorn`, the exponentials of each column sum to `1`. -/
theorem sum_exp_col_logSinkhorn_succ {ι : Type*} [Fintype ι] (iters : ℕ)
    (X : Matrix ι ι ℝ) (j : ι) :
    ∑ i : ι, Real.exp (logSinkhorn (iters + 1) X i j) = 1 := by
  rw [logSinkhorn_succ]; exact sum_exp_logSinkhornColStep _ j

private lemma logSinkhornRowStep_add_pot {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : Matrix ι ι ℝ) (a b : ι → ℝ) :
    logSinkhornRowStep (Matrix.of fun i j ↦ X i j + a i + b j) =
      Matrix.of fun i j ↦ X i j + X.logSinkhornUpdate 1 b i + b j := by
  ext i j
  rw [logSinkhornRowStep_apply]
  simp only [Matrix.of_apply]
  rw [Matrix.logSinkhornUpdate_apply]
  simp only [Pi.one_apply, Real.log_one, zero_sub, ← Finset.logSumExp_def]
  have hshift : Finset.univ.logSumExp (fun k ↦ X i k + a i + b k) =
      Finset.univ.logSumExp (fun k ↦ X i k + b k) + a i := by
    simp_rw [add_right_comm (X i _) (a i) (b _)]
    exact Finset.logSumExp_add_const Finset.univ_nonempty (fun k ↦ X i k + b k) (a i)
  rw [hshift]
  ring

private lemma logSinkhornColStep_add_pot {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : Matrix ι ι ℝ) (a b : ι → ℝ) :
    logSinkhornColStep (Matrix.of fun i j ↦ X i j + a i + b j) =
      Matrix.of fun i j ↦ X i j + a i + Xᵀ.logSinkhornUpdate 1 a j := by
  ext i j
  rw [logSinkhornColStep_apply]
  simp only [Matrix.of_apply]
  rw [Matrix.logSinkhornUpdate_apply]
  simp only [Pi.one_apply, Real.log_one, zero_sub, ← Finset.logSumExp_def]
  have hshift : Finset.univ.logSumExp (fun k ↦ X k j + a k + b j) =
      Finset.univ.logSumExp (fun k ↦ Xᵀ j k + a k) + b j :=
    Finset.logSumExp_add_const Finset.univ_nonempty (fun k ↦ X k j + a k) (b j)
  rw [hshift]
  ring

/-- For `n + 1` iterations on a nonempty finite index type, `logSinkhorn (n + 1) X` agrees
with the transpose of `TauCeti`'s stabilized log-domain Sinkhorn plan
`(Xᵀ.logSinkhornPlan 1 1 ((Xᵀ.logSinkhornStep 1 1)^[n] 0))ᵀ`. -/
theorem logSinkhorn_succ_eq_transpose_logSinkhornPlan {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (X : Matrix ι ι ℝ) :
    logSinkhorn (n + 1) X =
      (Xᵀ.logSinkhornPlan 1 1 ((Xᵀ.logSinkhornStep 1 1)^[n] 0))ᵀ := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id_eq, logSinkhorn_succ, logSinkhorn_zero]
    have hX : X = Matrix.of fun i j ↦ X i j + (0 : ι → ℝ) i + (0 : ι → ℝ) j := by
      ext i j; simp
    conv_lhs => rw [hX, logSinkhornRowStep_add_pot, logSinkhornColStep_add_pot]
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.logSinkhornPlan_apply,
      Matrix.logSinkhornStep_def, Matrix.transpose_transpose]
    ring
  | succ n ih =>
    rw [logSinkhorn_succ, ih]
    have hplan :
        (Xᵀ.logSinkhornPlan 1 1 ((Xᵀ.logSinkhornStep 1 1)^[n] 0))ᵀ =
          Matrix.of fun i j ↦
            X i j + X.logSinkhornUpdate 1 ((Xᵀ.logSinkhornStep 1 1)^[n] 0) i +
              (Xᵀ.logSinkhornStep 1 1 ((Xᵀ.logSinkhornStep 1 1)^[n] 0)) j := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.logSinkhornPlan_apply,
        Matrix.transpose_transpose, Matrix.of_apply]
      ring
    rw [hplan, logSinkhornRowStep_add_pot, logSinkhornColStep_add_pot]
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.logSinkhornPlan_apply,
      Matrix.transpose_transpose]
    have houter : ∀ v : ι → ℝ,
        Xᵀ.logSinkhornStep 1 1 v = Xᵀ.logSinkhornUpdate 1 (X.logSinkhornUpdate 1 v) := fun v ↦ by
      rw [Matrix.logSinkhornStep_def, Matrix.transpose_transpose]
    rw [← Function.iterate_succ_apply' (Xᵀ.logSinkhornStep 1 1) n 0, houter]
    ring

/-- Cross-graph attention heatmap constructed by scaled dot-product, `tanh` clipping, and
log-Sinkhorn normalization. -/
noncomputable def cganHeatmap {ι : Type*} [Fintype ι] (C : ℝ) (d iters : ℕ)
    (H_D H_F : Matrix ι (Fin d) ℝ) : Matrix ι ι ℝ :=
  logSinkhorn iters (Matrix.of fun i j ↦ C * Real.tanh (((H_F * H_Dᵀ) i j) / Real.sqrt (d : ℝ)))

/-- Function-level definition of `cganHeatmap`. -/
theorem cganHeatmap_def {ι : Type*} [Fintype ι] (C : ℝ) (d iters : ℕ)
    (H_D : Matrix ι (Fin d) ℝ) :
    cganHeatmap C d iters H_D = fun H_F ↦ logSinkhorn iters
      (Matrix.of fun i j ↦ C * Real.tanh (((H_F * H_Dᵀ) i j) / Real.sqrt (d : ℝ))) := by rfl

/-- Evaluation formula for `cganHeatmap`. -/
@[simp, grind =]
theorem cganHeatmap_apply {ι : Type*} [Fintype ι] (C : ℝ) (d iters : ℕ)
    (H_D H_F : Matrix ι (Fin d) ℝ) :
    cganHeatmap C d iters H_D H_F = logSinkhorn iters
      (Matrix.of fun i j ↦ C * Real.tanh (((H_F * H_Dᵀ) i j) / Real.sqrt (d : ℝ))) := by rfl

/-- For `0 < C`, every pre-Sinkhorn `tanh`-clipped logit in `cganHeatmap` lies strictly in
`(-C, C)`. -/
theorem abs_cganLogits_lt {ι : Type*} {d : ℕ} {C : ℝ} (hC : 0 < C)
    (H_D H_F : Matrix ι (Fin d) ℝ) (i j : ι) :
    |C * Real.tanh (((H_F * H_Dᵀ) i j) / Real.sqrt (d : ℝ))| < C := by
  rw [abs_mul, abs_of_pos hC]
  exact mul_lt_of_lt_one_right hC (Real.abs_tanh_lt_one _)

/-- Direct BM heatmap parameterization $\mathrm{log\text{-}Sinkhorn}(C \theta)$. -/
noncomputable def bmDirectHeatmap {ι : Type*} [Fintype ι] (C : ℝ) (iters : ℕ)
    (θ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  logSinkhorn iters (C • θ)

/-- Function-level definition of `bmDirectHeatmap`. -/
theorem bmDirectHeatmap_def {ι : Type*} [Fintype ι] (C : ℝ) (iters : ℕ) :
    bmDirectHeatmap (ι := ι) C iters = fun θ ↦ logSinkhorn iters (C • θ) := by rfl

/-- Evaluation formula for `bmDirectHeatmap`. -/
@[simp, grind =]
theorem bmDirectHeatmap_apply {ι : Type*} [Fintype ι] (C : ℝ) (iters : ℕ)
    (θ : Matrix ι ι ℝ) :
    bmDirectHeatmap C iters θ = logSinkhorn iters (C • θ) := by rfl

/-- After at least one iteration, column exponentials of `bmDirectHeatmap` sum to `1`. -/
theorem sum_exp_col_bmDirectHeatmap_succ {ι : Type*} [Fintype ι] (C : ℝ) (iters : ℕ)
    (θ : Matrix ι ι ℝ) (j : ι) :
    ∑ i : ι, Real.exp (bmDirectHeatmap C (iters + 1) θ i j) = 1 := by
  rw [bmDirectHeatmap_apply]; exact sum_exp_col_logSinkhorn_succ iters (C • θ) j

/-- Initial node feature matrix $\mathbf{X}^0 = \mathbf{1}\mathbf{h}_{\mathrm{ini}}^{\mathsf{T}}$
with constant rows `h_ini`. -/
def cganInitFeatures {ι : Type*} {d_in : ℕ} (h_ini : Fin d_in → ℝ) :
    Matrix (ι ⊕ ι) (Fin d_in) ℝ := Matrix.of fun _ j ↦ h_ini j

/-- Function-level definition of `cganInitFeatures`. -/
theorem cganInitFeatures_def {ι : Type*} {d_in : ℕ} :
    cganInitFeatures (ι := ι) (d_in := d_in) = fun h_ini ↦ Matrix.of fun _ j ↦ h_ini j := by rfl

/-- Entrywise evaluation formula for `cganInitFeatures`. -/
@[simp, grind =]
theorem cganInitFeatures_apply {ι : Type*} {d_in : ℕ} (h_ini : Fin d_in → ℝ) (x : ι ⊕ ι)
    (j : Fin d_in) : cganInitFeatures h_ini x j = h_ini j := by rfl

/-- Linear projection $\mathbf{H}^{(0)} = \mathbf{X}^0 \mathbf{W}_{\mathrm{proj}}$ split into
the symmetric `(H_D^(0), H_F^(0))` pair. -/
def cganInitEmbed {ι : Type*} {d_in d : ℕ} (h_ini : Fin d_in → ℝ)
    (W_proj : Matrix (Fin d_in) (Fin d) ℝ) : Matrix ι (Fin d) ℝ × Matrix ι (Fin d) ℝ :=
  (Matrix.of (fun (_ : ι) ↦ h_ini) * W_proj, Matrix.of (fun (_ : ι) ↦ h_ini) * W_proj)

/-- Function-level definition of `cganInitEmbed`. -/
theorem cganInitEmbed_def {ι : Type*} {d_in d : ℕ} (h_ini : Fin d_in → ℝ) :
    cganInitEmbed (ι := ι) (d := d) h_ini = fun W_proj ↦
      (Matrix.of (fun _ ↦ h_ini) * W_proj, Matrix.of (fun _ ↦ h_ini) * W_proj) := by rfl

/-- Evaluation formula for `cganInitEmbed`. -/
@[simp, grind =]
theorem cganInitEmbed_apply {ι : Type*} {d_in d : ℕ} (h_ini : Fin d_in → ℝ)
    (W_proj : Matrix (Fin d_in) (Fin d) ℝ) : cganInitEmbed (ι := ι) h_ini W_proj =
      (Matrix.of (fun _ ↦ h_ini) * W_proj, Matrix.of (fun _ ↦ h_ini) * W_proj) := by rfl

/-- Block row decomposition of $\mathbf{X}^0 \mathbf{W}_{\mathrm{proj}}$ matching
`cganInitEmbed`. -/
theorem block_cganInitEmbed_eq {ι : Type*} {d_in d : ℕ} (h_ini : Fin d_in → ℝ)
    (W_proj : Matrix (Fin d_in) (Fin d) ℝ) :
    (cganInitFeatures (ι := ι) h_ini * W_proj).submatrix Sum.inl id =
        (cganInitEmbed h_ini W_proj).1 ∧
      (cganInitFeatures (ι := ι) h_ini * W_proj).submatrix Sum.inr id =
        (cganInitEmbed h_ini W_proj).2 := by constructor <;> ext i j <;> rfl

/-- `l₁` stacked residual edge-centered GCN layers with layer-wise normalization (`eq:gcn`). -/
noncomputable def cganGcnStack {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ)
    (W_D W_F : ℕ → Matrix (Fin d) (Fin d) ℝ) (l₁ : ℕ) (H_D H_F : Matrix ι (Fin d) ℝ) :
    Matrix ι (Fin d) ℝ × Matrix ι (Fin d) ℝ :=
  Nat.rec (H_D, H_F) (fun l cur ↦ let next := gcnLayer σ D F cur.1 cur.2 (W_D l) (W_F l)
    (norm l (cur.1 + next.1), norm l (cur.2 + next.2))) l₁

/-- Function-level definition of `cganGcnStack`. -/
theorem cganGcnStack_def {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ)
    (W_D W_F : ℕ → Matrix (Fin d) (Fin d) ℝ) (l₁ : ℕ) (H_D : Matrix ι (Fin d) ℝ) :
    cganGcnStack σ norm D F W_D W_F l₁ H_D = fun H_F ↦ Nat.rec (H_D, H_F) (fun l cur ↦
      let next := gcnLayer σ D F cur.1 cur.2 (W_D l) (W_F l)
      (norm l (cur.1 + next.1), norm l (cur.2 + next.2))) l₁ := by rfl

/-- Evaluation formula for `cganGcnStack`. -/
theorem cganGcnStack_apply {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ)
    (W_D W_F : ℕ → Matrix (Fin d) (Fin d) ℝ) (l₁ : ℕ) (H_D H_F : Matrix ι (Fin d) ℝ) :
    cganGcnStack σ norm D F W_D W_F l₁ H_D H_F = Nat.rec (H_D, H_F) (fun l cur ↦
      let next := gcnLayer σ D F cur.1 cur.2 (W_D l) (W_F l)
      (norm l (cur.1 + next.1), norm l (cur.2 + next.2))) l₁ := by rfl

/-- Zero layers of `cganGcnStack` return `(H_D, H_F)` unchanged. -/
@[simp, grind =]
theorem cganGcnStack_zero {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ)
    (W_D W_F : ℕ → Matrix (Fin d) (Fin d) ℝ) (H_D H_F : Matrix ι (Fin d) ℝ) :
    cganGcnStack σ norm D F W_D W_F 0 H_D H_F = (H_D, H_F) := by rfl

/-- Step relation for `cganGcnStack` at `l₁ + 1`. -/
@[simp, grind =]
theorem cganGcnStack_succ {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ)
    (W_D W_F : ℕ → Matrix (Fin d) (Fin d) ℝ) (l₁ : ℕ) (H_D H_F : Matrix ι (Fin d) ℝ) :
    cganGcnStack σ norm D F W_D W_F (l₁ + 1) H_D H_F =
      let cur := cganGcnStack σ norm D F W_D W_F l₁ H_D H_F
      let next := gcnLayer σ D F cur.1 cur.2 (W_D l₁) (W_F l₁)
      (norm l₁ (cur.1 + next.1), norm l₁ (cur.2 + next.2)) := by rfl

/-- `l₂` stacked cross-graph attention layers (`eq:att`). -/
noncomputable def cganAttnStack {ι : Type*} [Fintype ι] {d : ℕ}
    (W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (l₂ : ℕ)
    (H_D H_F : Matrix ι (Fin d) ℝ) : Matrix ι (Fin d) ℝ × Matrix ι (Fin d) ℝ :=
  Nat.rec (H_D, H_F) (fun r cur ↦
    crossAttnLayer cur.1 cur.2 (W_Dq r) (W_Dk r) (W_Fq r) (W_Fk r) (mlp r)) l₂

/-- Function-level definition of `cganAttnStack`. -/
theorem cganAttnStack_def {ι : Type*} [Fintype ι] {d : ℕ}
    (W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (l₂ : ℕ) (H_D : Matrix ι (Fin d) ℝ) :
    cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp l₂ H_D = fun H_F ↦ Nat.rec (H_D, H_F) (fun r cur ↦
      crossAttnLayer cur.1 cur.2 (W_Dq r) (W_Dk r) (W_Fq r) (W_Fk r) (mlp r)) l₂ := by rfl

/-- Evaluation formula for `cganAttnStack`. -/
theorem cganAttnStack_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (l₂ : ℕ)
    (H_D H_F : Matrix ι (Fin d) ℝ) :
    cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp l₂ H_D H_F = Nat.rec (H_D, H_F) (fun r cur ↦
      crossAttnLayer cur.1 cur.2 (W_Dq r) (W_Dk r) (W_Fq r) (W_Fk r) (mlp r)) l₂ := by rfl

/-- Zero layers of `cganAttnStack` return `(H_D, H_F)` unchanged. -/
@[simp, grind =]
theorem cganAttnStack_zero {ι : Type*} [Fintype ι] {d : ℕ}
    (W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (H_D H_F : Matrix ι (Fin d) ℝ) :
    cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp 0 H_D H_F = (H_D, H_F) := by rfl

/-- Step relation for `cganAttnStack` at `l₂ + 1`. -/
@[simp, grind =]
theorem cganAttnStack_succ {ι : Type*} [Fintype ι] {d : ℕ}
    (W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (l₂ : ℕ)
    (H_D H_F : Matrix ι (Fin d) ℝ) :
    cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp (l₂ + 1) H_D H_F =
      let cur := cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp l₂ H_D H_F
      crossAttnLayer cur.1 cur.2 (W_Dq l₂) (W_Dk l₂) (W_Fq l₂) (W_Fk l₂) (mlp l₂) := by rfl

/-- Full forward pass of the cross-graph attention network producing the log-Sinkhorn heatmap
$\phi(\theta, \mathcal{P})$. -/
noncomputable def cganForward {ι : Type*} [Fintype ι] {d_in d : ℕ} (C : ℝ)
    (iters l₁ l₂ : ℕ) (h_ini : Fin d_in → ℝ) (W_proj : Matrix (Fin d_in) (Fin d) ℝ) (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ)
    (W_D W_F W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let H0 := cganInitEmbed h_ini W_proj; let H1 := cganGcnStack σ norm D F W_D W_F l₁ H0.1 H0.2
  let H2 := cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp l₂ H1.1 H1.2; cganHeatmap C d iters H2.1 H2.2

/-- Function-level definition of `cganForward`. -/
theorem cganForward_def {ι : Type*} [Fintype ι] {d_in d : ℕ} (C : ℝ)
    (iters l₁ l₂ : ℕ) (h_ini : Fin d_in → ℝ) (W_proj : Matrix (Fin d_in) (Fin d) ℝ) (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ)
    (W_D W_F W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D : Matrix ι ι ℝ) :
    cganForward C iters l₁ l₂ h_ini W_proj σ norm W_D W_F W_Dq W_Dk W_Fq W_Fk mlp D = fun F ↦
      let H0 := cganInitEmbed h_ini W_proj; let H1 := cganGcnStack σ norm D F W_D W_F l₁ H0.1 H0.2
      let H2 := cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp l₂ H1.1 H1.2
      cganHeatmap C d iters H2.1 H2.2 := by rfl

/-- Evaluation formula for `cganForward`. -/
@[simp, grind =]
theorem cganForward_apply {ι : Type*} [Fintype ι] {d_in d : ℕ} (C : ℝ)
    (iters l₁ l₂ : ℕ) (h_ini : Fin d_in → ℝ) (W_proj : Matrix (Fin d_in) (Fin d) ℝ) (σ : ℝ → ℝ)
    (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ)
    (W_D W_F W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ) :
    cganForward C iters l₁ l₂ h_ini W_proj σ norm W_D W_F W_Dq W_Dk W_Fq W_Fk mlp D F =
      let H0 := cganInitEmbed h_ini W_proj; let H1 := cganGcnStack σ norm D F W_D W_F l₁ H0.1 H0.2
      let H2 := cganAttnStack W_Dq W_Dk W_Fq W_Fk mlp l₂ H1.1 H1.2
      cganHeatmap C d iters H2.1 H2.2 := by rfl

/-- Pre-Sinkhorn (`iters = 0`) logits of `cganForward` lie strictly in `(-C, C)` for `0 < C`. -/
theorem abs_cganForwardLogits_lt {ι : Type*} [Fintype ι] {d_in d : ℕ} {C : ℝ}
    (hC : 0 < C) (l₁ l₂ : ℕ) (h_ini : Fin d_in → ℝ) (W_proj : Matrix (Fin d_in) (Fin d) ℝ)
    (σ : ℝ → ℝ) (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ)
    (W_D W_F W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ) (i j : ι) :
    |cganForward C 0 l₁ l₂ h_ini W_proj σ norm W_D W_F W_Dq W_Dk W_Fq W_Fk mlp D F i j| < C := by
  rw [cganForward_apply, cganHeatmap_apply, logSinkhorn_zero]; exact abs_cganLogits_lt hC _ _ i j

/-- After at least one Sinkhorn iteration, column exponentials of `cganForward` sum to `1`. -/
theorem sum_exp_col_cganForward_succ {ι : Type*} [Fintype ι] {d_in d : ℕ} (C : ℝ)
    (iters l₁ l₂ : ℕ) (h_ini : Fin d_in → ℝ) (W_proj : Matrix (Fin d_in) (Fin d) ℝ)
    (σ : ℝ → ℝ) (norm : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ)
    (W_D W_F W_Dq W_Dk W_Fq W_Fk : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (mlp : ℕ → Matrix ι (Fin d) ℝ → Matrix ι (Fin d) ℝ) (D F : Matrix ι ι ℝ) (j : ι) :
    ∑ i : ι, Real.exp (cganForward C (iters + 1) l₁ l₂ h_ini W_proj σ norm
      W_D W_F W_Dq W_Dk W_Fq W_Fk mlp D F i j) = 1 := by
  rw [cganForward_apply, cganHeatmap_apply]; exact sum_exp_col_logSinkhorn_succ iters _ j

end CrossGraphAttention

/-! ### Pretraining and warm-started MCMC finetuning algorithms -/

section TrainingAlgorithms

/-- Pushforward loss $\mathbb{E}_{\sigma \sim \mathcal{T}_\# p_\varphi}[f(\sigma)]$ for a single
instance (`eq:pushforward-obj`). -/
noncomputable def ebmPushforwardLoss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (f : Equiv.Perm ι → ℝ) (T : Equiv.Perm ι → Equiv.Perm ι) : ℝ :=
  pmfExpectedCost f ((ebmPMF φ).map T)

/-- Function-level definition of `ebmPushforwardLoss`. -/
theorem ebmPushforwardLoss_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (f : Equiv.Perm ι → ℝ) :
    ebmPushforwardLoss φ f = fun T ↦ pmfExpectedCost f ((ebmPMF φ).map T) := by rfl

/-- Evaluation formula for `ebmPushforwardLoss`. -/
@[simp, grind =]
theorem ebmPushforwardLoss_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (f : Equiv.Perm ι → ℝ) (T : Equiv.Perm ι → Equiv.Perm ι) :
    ebmPushforwardLoss φ f T = pmfExpectedCost f ((ebmPMF φ).map T) := by rfl

/-- Change-of-variables identity for `ebmPushforwardLoss` (`eq:pushforward-obj`). -/
theorem ebmPushforwardLoss_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (f : Equiv.Perm ι → ℝ) (T : Equiv.Perm ι → Equiv.Perm ι) :
    ebmPushforwardLoss φ f T = ebmExpectation φ (f ∘ T) := by
  rw [ebmPushforwardLoss_apply, pmfExpectedCost_map, ebmExpectation_eq_pmfExpectedCost]

/-- Local search improvement does not increase expected Koopmans–Beckmann cost. -/
theorem ebmPushforwardLoss_localImproveMap_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι)) (T_ls : ℕ) : ebmPushforwardLoss φ
      (QuadraticAssignment.koopmansBeckmannCost F D) (localImproveMap F D sched T_ls) ≤
      ebmExpectation φ (QuadraticAssignment.koopmansBeckmannCost F D) := by
  rw [ebmPushforwardLoss_apply, ebmExpectation_eq_pmfExpectedCost]
  exact pmfExpectedCost_map_localImproveMap_le F D sched T_ls (ebmPMF φ)

/-- Population pushforward objective $\mathcal{L} = \mathbb{E}_{\mathcal{P} \sim \Gamma}
\mathbb{E}_{\sigma \sim \mathcal{T}_\# p(\cdot \mid \mathcal{P})}[f(\sigma; \mathcal{P})]$
(`eq:pushforward-obj`). -/
noncomputable def plmaPushforwardLoss {ι ΩP : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ΩP] (Γ : Measure ΩP) (φ : ΩP → Matrix ι ι ℝ)
    (f : ΩP → Equiv.Perm ι → ℝ) (T : ΩP → Equiv.Perm ι → Equiv.Perm ι) : ℝ :=
  ∫ P, pmfExpectedCost (f P) ((ebmPMF (φ P)).map (T P)) ∂Γ

/-- Function-level definition of `plmaPushforwardLoss`. -/
theorem plmaPushforwardLoss_def {ι ΩP : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ΩP] (Γ : Measure ΩP) (φ : ΩP → Matrix ι ι ℝ)
    (f : ΩP → Equiv.Perm ι → ℝ) : plmaPushforwardLoss (ι := ι) Γ φ f = fun T ↦
      ∫ P, pmfExpectedCost (f P) ((ebmPMF (φ P)).map (T P)) ∂Γ := by rfl

/-- Evaluation formula for `plmaPushforwardLoss`. -/
@[simp, grind =]
theorem plmaPushforwardLoss_apply {ι ΩP : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ΩP] (Γ : Measure ΩP) (φ : ΩP → Matrix ι ι ℝ)
    (f : ΩP → Equiv.Perm ι → ℝ) (T : ΩP → Equiv.Perm ι → Equiv.Perm ι) :
    plmaPushforwardLoss Γ φ f T =
      ∫ P, pmfExpectedCost (f P) ((ebmPMF (φ P)).map (T P)) ∂Γ := by rfl

/-- Pushforward change-of-variables identity for `plmaPushforwardLoss` (`eq:pushforward-obj`). -/
theorem plmaPushforwardLoss_eq {ι ΩP : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ΩP] (Γ : Measure ΩP) (φ : ΩP → Matrix ι ι ℝ)
    (f : ΩP → Equiv.Perm ι → ℝ) (T : ΩP → Equiv.Perm ι → Equiv.Perm ι) :
    plmaPushforwardLoss Γ φ f T = ∫ P, ebmExpectation (φ P) (fun π ↦ f P (T P π)) ∂Γ := by
  rw [plmaPushforwardLoss_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
  simpa only [ebmPushforwardLoss_apply, Function.comp_def] using ebmPushforwardLoss_eq _ _ _

/-- Batched pretraining gradient estimator (`alg:pretrain`) averaging leave-mean-out policy
gradients over `B` instances with `N` samples each. -/
noncomputable def pretrainBatchGradEst {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (f : Fin B → Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ)
    (samples : Fin B → ℕ → Equiv.Perm ι) : Θ :=
  (((B : ℝ) * ((N : ℝ) - 1))⁻¹) • ∑ i : Fin B, ∑ k ∈ Finset.range N,
    (f i (samples i k) - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f i (samples i j)) •
      gradient (fun θ' ↦ ebmScore (φ θ' i) (samples i k)) θ

/-- Function-level definition of `pretrainBatchGradEst`. -/
theorem pretrainBatchGradEst_def {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (f : Fin B → Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ) :
    pretrainBatchGradEst φ f θ N = fun samples ↦
      (((B : ℝ) * ((N : ℝ) - 1))⁻¹) • ∑ i : Fin B, ∑ k ∈ Finset.range N,
        (f i (samples i k) - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f i (samples i j)) •
          gradient (fun θ' ↦ ebmScore (φ θ' i) (samples i k)) θ := by rfl

/-- Evaluation formula for `pretrainBatchGradEst`. -/
@[simp, grind =]
theorem pretrainBatchGradEst_apply {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (f : Fin B → Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ)
    (samples : Fin B → ℕ → Equiv.Perm ι) : pretrainBatchGradEst φ f θ N samples =
      (((B : ℝ) * ((N : ℝ) - 1))⁻¹) • ∑ i : Fin B, ∑ k ∈ Finset.range N,
        (f i (samples i k) - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f i (samples i j)) •
          gradient (fun θ' ↦ ebmScore (φ θ' i) (samples i k)) θ := by rfl

/-- `pretrainBatchGradEst` equals the batch average of per-instance `gradientEstimator`s. -/
theorem pretrainBatchGradEst_eq_mean_gradientEstimator {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (f : Fin B → Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ)
    (samples : Fin B → ℕ → Equiv.Perm ι) : pretrainBatchGradEst φ f θ N samples =
      (B : ℝ)⁻¹ • ∑ i : Fin B, gradientEstimator (fun θ' ↦ φ θ' i) (f i) θ N (samples i) := by
  rw [pretrainBatchGradEst_apply]
  simp_rw [gradientEstimator_apply, ← Finset.smul_sum, smul_smul, mul_inv]

/-- Unbiasedness of `pretrainBatchGradEst` (`alg:pretrain`) whenever `2 ≤ N` and each batch
coordinate draws i.i.d. samples from `ebmPMF (φ θ i)`. -/
theorem pretrainBatchGradEst_unbiased {ι Θ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Ω] {μ : Measure Ω} {B : ℕ}
    {φ : Θ → Fin B → Matrix ι ι ℝ} (f : Fin B → Equiv.Perm ι → ℝ) {θ : Θ}
    {X : Fin B → ℕ → Ω → Equiv.Perm ι} (hX_meas : ∀ i k, Measurable (X i k))
    (hX_indep : ∀ i, Pairwise ((· ⟂ᵢ[μ] ·) on X i))
    (hX_law : ∀ i k, μ.map (X i k) = (ebmPMF (φ θ i)).toMeasure)
    (hφ : ∀ i (π : Equiv.Perm ι), DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ' i) π) θ)
    {N : ℕ} (hN : 2 ≤ N) :
    ∫ ω, pretrainBatchGradEst φ f θ N (fun i k ↦ X i k ω) ∂μ =
      (B : ℝ)⁻¹ • ∑ i : Fin B, gradient (ebmExpectedObjective (fun θ' ↦ φ θ' i) (f i)) θ := by
  simp_rw [pretrainBatchGradEst_eq_mean_gradientEstimator]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin B)), Integrable
      (fun ω ↦ gradientEstimator (fun θ' ↦ φ θ' i) (f i) θ N (fun k ↦ X i k ω)) μ := by
    intro i _
    have hfin : IsFiniteMeasure μ := ⟨by
      rw [← Set.preimage_univ (f := X i 0), ← Measure.map_apply (hX_meas i 0) MeasurableSet.univ,
        hX_law i 0, measure_univ]; exact ENNReal.one_lt_top⟩
    let gradPhi : Equiv.Perm ι → Θ := fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ' i) π) θ
    let C : ℝ := ∑ π : Equiv.Perm ι, |f i π| * ∑ σ : Equiv.Perm ι, ‖gradPhi σ‖
    have hint_term : ∀ j k : ℕ, Integrable (fun ω ↦ f i (X i j ω) • gradPhi (X i k ω)) μ := by
      intro j k
      refine Integrable.of_bound (((StronglyMeasurable.of_discrete (f := f i)).comp_measurable
        (hX_meas i j)).smul ((StronglyMeasurable.of_discrete (f := gradPhi)).comp_measurable
        (hX_meas i k))).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc |f i (X i j ω)| * ‖gradPhi (X i k ω)‖
          ≤ (∑ π : Equiv.Perm ι, |f i π|) * ∑ σ : Equiv.Perm ι, ‖gradPhi σ‖ :=
            mul_le_mul (Finset.single_le_sum (f := fun π ↦ |f i π|) (fun π _ ↦ abs_nonneg _)
              (Finset.mem_univ _)) (Finset.single_le_sum (f := fun σ ↦ ‖gradPhi σ‖)
              (fun σ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)
              (Finset.sum_nonneg fun π _ ↦ abs_nonneg _)
        _ = C := by dsimp [C]; rw [Finset.sum_mul]
    have heq : (fun ω ↦ gradientEstimator (fun θ' ↦ φ θ' i) (f i) θ N (fun k ↦ X i k ω)) =
        fun ω ↦ ((N : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.range N, (f i (X i k ω) • gradPhi (X i k ω) -
          (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, f i (X i j ω) • gradPhi (X i k ω)) := by
      ext ω; rw [gradientEstimator_apply]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_smul, mul_smul, Finset.sum_smul, Finset.smul_sum]
    rw [heq]
    exact (integrable_finsetSum (Finset.range N) fun k _ ↦ (hint_term k k).sub
      ((integrable_finsetSum (Finset.range N) fun j _ ↦ hint_term j k).smul _)).smul _
  rw [integral_smul, integral_finsetSum _ hint]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ thm_unbiased_gradient_estimator_unbiased
    (φ := fun θ' ↦ φ θ' i) (f i) (hX_meas i) (hX_indep i) (hX_law i) (hφ i) hN

/-- Unbiasedness of `pretrainBatchGradEst` (`alg:pretrain`) on the pushforward local-improvement
objective `ebmPushforwardLoss`. -/
theorem pretrainBatchGradEst_pushforward_unbiased {ι Θ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Ω] {μ : Measure Ω} {B : ℕ} {φ : Θ → Fin B → Matrix ι ι ℝ}
    (F D : Fin B → Matrix ι ι ℝ) (sched : Fin B → ℕ → List (ι × ι)) (T_ls : ℕ) {θ : Θ}
    {X : Fin B → ℕ → Ω → Equiv.Perm ι} (hX_meas : ∀ i k, Measurable (X i k))
    (hX_indep : ∀ i, Pairwise ((· ⟂ᵢ[μ] ·) on X i))
    (hX_law : ∀ i k, μ.map (X i k) = (ebmPMF (φ θ i)).toMeasure)
    (hφ : ∀ i (π : Equiv.Perm ι), DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ' i) π) θ)
    {N : ℕ} (hN : 2 ≤ N) :
    ∫ ω, pretrainBatchGradEst φ (fun i π ↦ QuadraticAssignment.koopmansBeckmannCost (F i) (D i)
        (localImproveMap (F i) (D i) (sched i) T_ls π)) θ N (fun i k ↦ X i k ω) ∂μ =
      (B : ℝ)⁻¹ • ∑ i : Fin B, gradient (fun θ' ↦ ebmPushforwardLoss (φ θ' i)
        (QuadraticAssignment.koopmansBeckmannCost (F i) (D i))
        (localImproveMap (F i) (D i) (sched i) T_ls)) θ := by
  let g : Fin B → Equiv.Perm ι → ℝ := fun i π ↦ QuadraticAssignment.koopmansBeckmannCost
    (F i) (D i) (localImproveMap (F i) (D i) (sched i) T_ls π)
  rw [pretrainBatchGradEst_unbiased g hX_meas hX_indep hX_law hφ hN]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ebmExpectedObjective (fun θ' ↦ φ θ' i) (g i) = fun θ' ↦ ebmPushforwardLoss (φ θ' i)
    (QuadraticAssignment.koopmansBeckmannCost (F i) (D i))
    (localImproveMap (F i) (D i) (sched i) T_ls) from by
      ext θ'; rw [ebmExpectedObjective_apply, ebmPushforwardLoss_eq]; rfl]

/-- Batched finetuning gradient estimator (`alg:finetune`) over `B` instances, `K` starting
points, and `M` parallel chains per starting point. -/
noncomputable def finetuneBatchGradEst {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B K M : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (θ : Θ)
    (π_tilde : Fin B → Fin K → Fin M → Equiv.Perm ι)
    (f_hat : Fin B → Fin K → Fin M → ℝ) : Θ :=
  (((B : ℝ) * (((K * M : ℕ) : ℝ) - 1))⁻¹) • ∑ i : Fin B, ∑ k : Fin K, ∑ m : Fin M,
    (f_hat i k m - ((K * M : ℕ) : ℝ)⁻¹ * ∑ k' : Fin K, ∑ m' : Fin M, f_hat i k' m') •
      gradient (fun θ' ↦ ebmScore (φ θ' i) (π_tilde i k m)) θ

/-- Function-level definition of `finetuneBatchGradEst`. -/
theorem finetuneBatchGradEst_def {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B K M : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (θ : Θ)
    (π_tilde : Fin B → Fin K → Fin M → Equiv.Perm ι) :
    finetuneBatchGradEst φ θ π_tilde = fun f_hat ↦
      (((B : ℝ) * (((K * M : ℕ) : ℝ) - 1))⁻¹) • ∑ i : Fin B, ∑ k : Fin K, ∑ m : Fin M,
        (f_hat i k m - ((K * M : ℕ) : ℝ)⁻¹ * ∑ k' : Fin K, ∑ m' : Fin M, f_hat i k' m') •
          gradient (fun θ' ↦ ebmScore (φ θ' i) (π_tilde i k m)) θ := by rfl

/-- Evaluation formula for `finetuneBatchGradEst`. -/
@[simp, grind =]
theorem finetuneBatchGradEst_apply {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B K M : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (θ : Θ) (π_tilde : Fin B → Fin K → Fin M → Equiv.Perm ι)
    (f_hat : Fin B → Fin K → Fin M → ℝ) : finetuneBatchGradEst φ θ π_tilde f_hat =
      (((B : ℝ) * (((K * M : ℕ) : ℝ) - 1))⁻¹) • ∑ i : Fin B, ∑ k : Fin K, ∑ m : Fin M,
        (f_hat i k m - ((K * M : ℕ) : ℝ)⁻¹ * ∑ k' : Fin K, ∑ m' : Fin M, f_hat i k' m') •
          gradient (fun θ' ↦ ebmScore (φ θ' i) (π_tilde i k m)) θ := by rfl

private lemma sum_prod_fin_eq_sum_range {E α : Type*} [AddCommMonoid E]
    (K M : ℕ) (a₀ : α) (g : Fin K → Fin M → α) (h : α → E) :
    (∑ k : Fin K, ∑ m : Fin M, h (g k m)) = ∑ n ∈ Finset.range (K * M),
      h (if hn : n < K * M then let p := finProdFinEquiv.symm ⟨n, hn⟩; g p.1 p.2 else a₀) := by
  rw [← Fintype.sum_prod_type']
  have hconv : (∑ x : Fin K × Fin M, h (g x.1 x.2)) = ∑ n : Fin (K * M), h (if hn :
      (n : ℕ) < K * M then let p := finProdFinEquiv.symm ⟨n, hn⟩; g p.1 p.2 else a₀) := by
    simpa only [Equiv.symm_apply_apply, dite_eq_left (finProdFinEquiv _).isLt, Fin.eta] using
      Equiv.sum_comp finProdFinEquiv (fun n : Fin (K * M) ↦ h (if hn : (n : ℕ) < K * M then
        let p := finProdFinEquiv.symm ⟨n, hn⟩; g p.1 p.2 else a₀))
  rw [hconv, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
    h (if hn : n < K * M then let p := finProdFinEquiv.symm ⟨n, hn⟩; g p.1 p.2 else a₀))]

/-- Flattening `(k, m) : Fin K × Fin M` into `Fin (K * M)` identifies `finetuneBatchGradEst`
(when `f_hat` is a function of the sampled permutation) with `pretrainBatchGradEst` at
`N = K * M`. -/
theorem finetuneBatchGradEst_eq_pretrainBatchGradEst {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {B K M : ℕ}
    (φ : Θ → Fin B → Matrix ι ι ℝ) (f : Fin B → Equiv.Perm ι → ℝ) (θ : Θ)
    (π_tilde : Fin B → Fin K → Fin M → Equiv.Perm ι) :
    finetuneBatchGradEst φ θ π_tilde (fun i k m ↦ f i (π_tilde i k m)) =
      pretrainBatchGradEst φ f θ (K * M) (fun i n ↦ if hn : n < K * M then
        let p := finProdFinEquiv.symm ⟨n, hn⟩; π_tilde i p.1 p.2 else 1) := by
  let flat : Fin B → ℕ → Equiv.Perm ι := fun i n ↦ if hn : n < K * M then
    let p := finProdFinEquiv.symm ⟨n, hn⟩; π_tilde i p.1 p.2 else 1
  rw [finetuneBatchGradEst_apply, pretrainBatchGradEst_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_prod_fin_eq_sum_range K M 1 (π_tilde i) (fun π ↦ f i π)]
  exact sum_prod_fin_eq_sum_range K M 1 (π_tilde i) (fun π ↦
    (f i π - ((K * M : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (K * M), f i (flat i j)) •
      gradient (fun θ' ↦ ebmScore (φ θ' i) π) θ)

private lemma indepFun_comp_measurePreserving {Ω₁ Ω₂ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {p : Ω₁ → Ω₂} (hp : MeasurePreserving p μ₁ μ₂)
    {f g : Ω₂ → α} (hf : Measurable f) (hg : Measurable g) (hfg : f ⟂ᵢ[μ₂] g) :
    (f ∘ p) ⟂ᵢ[μ₁] (g ∘ p) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢; intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
    hp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hp.measure_preimage (hf hs).nullMeasurableSet,
    hp.measure_preimage (hg ht).nullMeasurableSet, hfg s t hs ht]

/-- Unbiasedness of `finetuneBatchGradEst` (`alg:finetune`) when `2 ≤ K * M` and, for each
instance `i`, the `K * M` samples `(k, m) ↦ X i k m` are i.i.d. draws from `ebmPMF (φ θ i)`. -/
theorem finetuneBatchGradEst_unbiased_of_iid {ι Θ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Ω] {μ : Measure Ω} {B K M : ℕ} {φ : Θ → Fin B → Matrix ι ι ℝ}
    (f : Fin B → Equiv.Perm ι → ℝ) {θ : Θ} {X : Fin B → Fin K → Fin M → Ω → Equiv.Perm ι}
    (hX_meas : ∀ i k m, Measurable (X i k m))
    (hX_indep : ∀ i, Pairwise ((· ⟂ᵢ[μ] ·) on fun p : Fin K × Fin M ↦ X i p.1 p.2))
    (hX_law : ∀ i k m, μ.map (X i k m) = (ebmPMF (φ θ i)).toMeasure)
    (hφ : ∀ i (π : Equiv.Perm ι), DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ' i) π) θ)
    (hKM : 2 ≤ K * M) :
    ∫ ω, finetuneBatchGradEst φ θ (fun i k m ↦ X i k m ω) (fun i k m ↦ f i (X i k m ω)) ∂μ =
      (B : ℝ)⁻¹ • ∑ i : Fin B, gradient (ebmExpectedObjective (fun θ' ↦ φ θ' i) (f i)) θ := by
  by_cases hB : B = 0
  · subst hB; simp [finetuneBatchGradEst_apply]
  have hBpos : 0 < B := Nat.pos_of_ne_zero hB
  have hK : 0 < K := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hKM
  have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hKM
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := X ⟨0, hBpos⟩ ⟨0, hK⟩ ⟨0, hM⟩),
      ← Measure.map_apply (hX_meas _ _ _) MeasurableSet.univ, hX_law _ _ _, measure_univ]⟩
  let Ω_tail := Fin B × ℕ → Equiv.Perm ι
  let μ_tail : Measure Ω_tail :=
    Measure.infinitePi fun p : Fin B × ℕ ↦ (ebmPMF (φ θ p.1)).toMeasure
  let μ' : Measure (Ω × Ω_tail) := μ.prod μ_tail
  let Y : Fin B → ℕ → Ω × Ω_tail → Equiv.Perm ι := fun i n z ↦ if hn : n < K * M then
    let p := finProdFinEquiv.symm ⟨n, hn⟩; X i p.1 p.2 z.1 else z.2 (i, n)
  have hY_fst : ∀ i n (hn : n < K * M), Y i n = (X i (finProdFinEquiv.symm ⟨n, hn⟩).1
      (finProdFinEquiv.symm ⟨n, hn⟩).2) ∘ Prod.fst := fun i n hn ↦ by ext z; simp [Y, hn]
  have hY_snd : ∀ i n, ¬ n < K * M → Y i n = (fun η : Ω_tail ↦ η (i, n)) ∘ Prod.snd :=
    fun i n hn ↦ by ext z; simp [Y, hn]
  have hY_meas : ∀ i n, Measurable (Y i n) := fun i n ↦ by
    by_cases hn : n < K * M
    · rw [hY_fst i n hn]; exact (hX_meas _ _ _).comp measurable_fst
    · rw [hY_snd i n hn]; exact (measurable_pi_apply (i, n)).comp measurable_snd
  have hY_law : ∀ i n, μ'.map (Y i n) = (ebmPMF (φ θ i)).toMeasure := fun i n ↦ by
    by_cases hn : n < K * M
    · rw [hY_fst i n hn, ← Measure.map_map (hX_meas _ _ _) measurable_fst,
        (measurePreserving_fst (μ := μ) (ν := μ_tail)).map_eq, hX_law]
    · rw [hY_snd i n hn, ← Measure.map_map (measurable_pi_apply (i, n)) measurable_snd,
        (measurePreserving_snd (μ := μ) (ν := μ_tail)).map_eq,
        Measure.infinitePi_map_eval _ (i, n)]
  have htail_indep : Pairwise ((· ⟂ᵢ[μ_tail] ·) on fun q (η : Ω_tail) ↦ η q) :=
    fun _ _ hq ↦ (iIndepFun_infinitePi fun _ ↦ measurable_id).indepFun hq
  have hfst_snd : ∀ {f₁ : Ω → Equiv.Perm ι} {g₁ : Ω_tail → Equiv.Perm ι},
      Measurable f₁ → Measurable g₁ → (f₁ ∘ Prod.fst) ⟂ᵢ[μ'] (g₁ ∘ Prod.snd) := by
    intro f₁ g₁ hf₁ hg₁; rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
    rw [show (f₁ ∘ Prod.fst) ⁻¹' s ∩ (g₁ ∘ Prod.snd) ⁻¹' t = (f₁ ⁻¹' s) ×ˢ (g₁ ⁻¹' t) from rfl,
      Measure.prod_prod, Set.preimage_comp, Set.preimage_comp,
      (measurePreserving_fst (μ := μ) (ν := μ_tail)).measure_preimage
        (hf₁ hs).nullMeasurableSet,
      (measurePreserving_snd (μ := μ) (ν := μ_tail)).measure_preimage
        (hg₁ ht).nullMeasurableSet]
  have hY_indep : ∀ i, Pairwise ((· ⟂ᵢ[μ'] ·) on Y i) := fun i n₁ n₂ hne ↦ by
    dsimp only [Function.onFun]
    by_cases hn₁ : n₁ < K * M <;> by_cases hn₂ : n₂ < K * M
    · have hpne : finProdFinEquiv.symm ⟨n₁, hn₁⟩ ≠ finProdFinEquiv.symm ⟨n₂, hn₂⟩ :=
        finProdFinEquiv.symm.injective.ne (by simp [Fin.ext_iff, hne])
      rw [hY_fst i n₁ hn₁, hY_fst i n₂ hn₂]
      exact indepFun_comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ_tail))
        (hX_meas _ _ _) (hX_meas _ _ _) (hX_indep i hpne)
    · rw [hY_fst i n₁ hn₁, hY_snd i n₂ hn₂]
      exact hfst_snd (hX_meas _ _ _) (measurable_pi_apply _)
    · rw [hY_snd i n₁ hn₁, hY_fst i n₂ hn₂]
      exact (hfst_snd (hX_meas _ _ _) (measurable_pi_apply _)).symm
    · rw [hY_snd i n₁ hn₁, hY_snd i n₂ hn₂]
      exact indepFun_comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ_tail))
        (measurable_pi_apply _) (measurable_pi_apply _) (htail_indep (by simp [hne]))
  have hpre := pretrainBatchGradEst_unbiased f hY_meas hY_indep hY_law hφ hKM
  have hpt : ∀ z : Ω × Ω_tail, pretrainBatchGradEst φ f θ (K * M) (fun i n ↦ Y i n z) =
      finetuneBatchGradEst φ θ (fun i k m ↦ X i k m z.1)
        (fun i k m ↦ f i (X i k m z.1)) := by
    intro z; rw [finetuneBatchGradEst_eq_pretrainBatchGradEst, pretrainBatchGradEst_apply,
      pretrainBatchGradEst_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hY_lt : ∀ j < K * M, Y i j z = (if hn : j < K * M then
        let p := finProdFinEquiv.symm ⟨j, hn⟩; X i p.1 p.2 z.1 else 1) :=
      fun j hj ↦ by simp [Y, hj]
    rw [hY_lt k (Finset.mem_range.mp hk), Finset.sum_congr rfl fun j hj ↦
      congrArg (f i) (hY_lt j (Finset.mem_range.mp hj))]
  have hm_X : Measurable (fun ω i k m ↦ X i k m ω) := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun m ↦ hX_meas i k m
  have hsm : StronglyMeasurable (fun ω ↦ finetuneBatchGradEst φ θ
      (fun i k m ↦ X i k m ω) (fun i k m ↦ f i (X i k m ω))) :=
    (StronglyMeasurable.of_discrete (f := fun s ↦
      finetuneBatchGradEst φ θ s (fun i k m ↦ f i (s i k m)))).comp_measurable hm_X
  rw [← (measurePreserving_fst (μ := μ) (ν := μ_tail)).map_eq,
    integral_map measurable_fst.aemeasurable hsm.aestronglyMeasurable]
  simpa only [← hpt] using hpre

/-- Within-group best candidate selection (`alg:finetune`, line 11), returning a candidate in
`Fin M` minimizing `cost`. -/
noncomputable def withinGroupBest {α : Type*} {M : ℕ} [NeZero M]
    (cost : α → ℝ) (cands : Fin M → α) : α :=
  cands (Finset.univ.exists_min_image (fun m : Fin M ↦ cost (cands m))
    Finset.univ_nonempty).choose

/-- Function-level definition of `withinGroupBest`. -/
theorem withinGroupBest_def {α : Type*} {M : ℕ} [NeZero M] (cost : α → ℝ) :
    withinGroupBest (M := M) cost = fun cands ↦ cands (Finset.univ.exists_min_image
      (fun m : Fin M ↦ cost (cands m)) Finset.univ_nonempty).choose := by rfl

/-- Evaluation formula for `withinGroupBest`. -/
@[simp, grind =]
theorem withinGroupBest_apply {α : Type*} {M : ℕ} [NeZero M] (cost : α → ℝ)
    (cands : Fin M → α) : withinGroupBest cost cands = cands (Finset.univ.exists_min_image
      (fun m : Fin M ↦ cost (cands m)) Finset.univ_nonempty).choose := by rfl

/-- `withinGroupBest cost cands` equals `cands m` for some candidate index `m : Fin M`. -/
theorem withinGroupBest_mem {α : Type*} {M : ℕ} [NeZero M] (cost : α → ℝ) (cands : Fin M → α) :
    ∃ m : Fin M, withinGroupBest cost cands = cands m := ⟨_, rfl⟩

/-- `withinGroupBest` achieves cost at most every candidate in the group. -/
theorem cost_withinGroupBest_le {α : Type*} {M : ℕ} [NeZero M] (cost : α → ℝ) (cands : Fin M → α)
    (m : Fin M) : cost (withinGroupBest cost cands) ≤ cost (cands m) :=
  (Finset.univ.exists_min_image (fun j : Fin M ↦ cost (cands j))
    Finset.univ_nonempty).choose_spec.2 m (Finset.mem_univ m)

/-- Combining within-group best retention with `localImproveMap` yields a permutation whose
Koopmans–Beckmann cost is at most that of every unrefined candidate in the group. -/
theorem withinGroupBest_localImprove_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι)) (T_ls : ℕ)
    (raw : Fin M → Equiv.Perm ι) (m : Fin M) : QuadraticAssignment.koopmansBeckmannCost F D
      (withinGroupBest (QuadraticAssignment.koopmansBeckmannCost F D)
        (fun j ↦ localImproveMap F D sched T_ls (raw j))) ≤
      QuadraticAssignment.koopmansBeckmannCost F D (raw m) :=
  (cost_withinGroupBest_le (QuadraticAssignment.koopmansBeckmannCost F D)
    (fun j ↦ localImproveMap F D sched T_ls (raw j)) m).trans
    (koopmansBeckmannCost_localImproveMap_le F D sched T_ls (raw m))

end TrainingAlgorithms

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness verifying `sum_centeredMat_eq_zero` and `blockDiag_gcn_eq` on
non-constant `2 × 2` matrices. -/
theorem centeredMat_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![5, 7]]
    matMean A = 4 ∧ centeredMat A = Matrix.of ![![-3, -1], ![1, 3]] ∧
      ∑ i : Fin 2, ∑ j : Fin 2, centeredMat A i j = 0 := by
  intro A
  have hmean : matMean A = 4 := by
    rw [matMean_apply, Fin.sum_univ_two]; simp only [Fin.sum_univ_two, Fintype.card_fin]
    dsimp [A]; norm_num
  refine ⟨hmean, ?_, sum_centeredMat_eq_zero A⟩
  ext i j; rw [centeredMat_apply, hmean]; fin_cases i <;> fin_cases j <;> norm_num [A]

/-- Concrete `Fin 2` witness verifying `Matrix.rowSoftmax_pos`, `rowSoftmax_mulVec_one`,
`sum_exp_logSinkhornRowStep`, `sum_exp_col_logSinkhorn_succ`, and
`logSinkhorn_succ_eq_transpose_logSinkhornPlan` on an explicit non-uniform `2 × 2` matrix. -/
theorem rowSoftmax_logSinkhorn_fin_two_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, Real.log 2], ![Real.log 3, 0]]
    Matrix.rowSoftmax X 0 0 = 1 / 3 ∧ Matrix.rowSoftmax X 0 1 = 2 / 3 ∧
      Matrix.rowSoftmax X *ᵥ 1 = 1 ∧
      (∀ i : Fin 2, ∑ j : Fin 2, Real.exp (logSinkhornRowStep X i j) = 1) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, Real.exp (logSinkhorn 1 X i j) = 1) ∧
      logSinkhorn 1 X = (Xᵀ.logSinkhornPlan 1 1 0)ᵀ := by
  intro X
  have h0 : ∑ k : Fin 2, Real.exp (X 0 k) = 3 := by
    rw [Fin.sum_univ_two]; simp [X, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine ⟨?_, ?_, rowSoftmax_mulVec_one X, sum_exp_logSinkhornRowStep X,
    sum_exp_col_logSinkhorn_succ 0 X, logSinkhorn_succ_eq_transpose_logSinkhornPlan 0 X⟩
  · rw [Matrix.rowSoftmax_apply, Finset.softmax_apply, h0]; simp [X, Real.exp_zero]
  · rw [Matrix.rowSoftmax_apply, Finset.softmax_apply, h0]
    simp [X, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Concrete `Fin 2` witness verifying `abs_cganLogits_lt` and `sum_exp_col_bmDirectHeatmap_succ`.
-/
theorem cgan_bm_heatmap_fin_two_witness :
    let H_D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, -1]]
    let H_F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![1, 1]]
    (∀ i j : Fin 2, |2 * Real.tanh (((H_F * H_Dᵀ) i j) / Real.sqrt (2 : ℝ))| < 2) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, Real.exp (bmDirectHeatmap 1 1 (H_F * H_Dᵀ) i j) = 1) := by
  intro H_D H_F
  exact ⟨fun i j ↦ abs_cganLogits_lt (by norm_num : (0 : ℝ) < 2) H_D H_F i j,
    fun j ↦ sum_exp_col_bmDirectHeatmap_succ 1 0 (H_F * H_Dᵀ) j⟩

/-- Concrete `Fin 2` witness verifying `cost_withinGroupBest_le` and
`withinGroupBest_localImprove_le` on asymmetric `2 × 2` QAP matrices. -/
theorem withinGroupBest_fin_two_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![2, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![1, 0]]
    let cost := QuadraticAssignment.koopmansBeckmannCost F D
    let cands : Fin 2 → Equiv.Perm (Fin 2) := ![Equiv.swap 0 1, 1]
    cost 1 = 5 ∧ cost (Equiv.swap 0 1) = 7 ∧ withinGroupBest cost cands = 1 ∧
      (∀ m : Fin 2, cost (withinGroupBest cost cands) ≤ cost (cands m)) ∧
      (∀ m : Fin 2,
        cost (withinGroupBest cost (fun j ↦ localImproveMap F D (fun _ ↦ [(0, 1)]) 1 (cands j))) ≤
          cost (cands m)) := by
  intro F D cost cands
  have hc1 : cost 1 = 5 := by
    simp [cost, QuadraticAssignment.koopmansBeckmannCost_eq_sum, Fin.sum_univ_two, F, D]; norm_num
  have hcs : cost (Equiv.swap 0 1) = 7 := by
    simp [cost, QuadraticAssignment.koopmansBeckmannCost_eq_sum, Fin.sum_univ_two, F, D]; norm_num
  have hbest : withinGroupBest cost cands = 1 := by
    obtain ⟨m, hm⟩ := withinGroupBest_mem cost cands
    have hle := cost_withinGroupBest_le cost cands 1; rw [hm] at hle
    fin_cases m
    · exfalso; change cost (Equiv.swap 0 1) ≤ cost 1 at hle; linarith
    · exact hm
  exact ⟨hc1, hcs, hbest, cost_withinGroupBest_le cost cands,
    fun m ↦ withinGroupBest_localImprove_le F D (fun _ ↦ [(0, 1)]) 1 cands m⟩

/-- Concrete `Fin 2` witness verifying `abs_cganForwardLogits_lt`, `sum_exp_col_cganForward_succ`,
`ebmPushforwardLoss_eq`, and `ebmPushforwardLoss_localImproveMap_le`. -/
theorem cganForward_pushforward_fin_two_witness :
    let h_ini : Fin 2 → ℝ := ![1, -1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![1, 0]]
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![2, 0]]
    let φ := cganForward 2 1 1 1 h_ini W id (fun _ x ↦ x) (fun _ ↦ W) (fun _ ↦ W)
      (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ x ↦ x) D F
    let φ₀ := cganForward 2 0 1 1 h_ini W id (fun _ x ↦ x) (fun _ ↦ W) (fun _ ↦ W)
      (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ x ↦ x) D F
    let T := localImproveMap F D (fun _ ↦ [(0, 1)]) 1
    (∀ i j : Fin 2, |φ₀ i j| < 2) ∧ (∀ j : Fin 2, ∑ i : Fin 2, Real.exp (φ i j) = 1) ∧
      ebmPushforwardLoss φ (QuadraticAssignment.koopmansBeckmannCost F D) T =
        ebmExpectation φ (QuadraticAssignment.koopmansBeckmannCost F D ∘ T) ∧
      ebmPushforwardLoss φ (QuadraticAssignment.koopmansBeckmannCost F D) T ≤
        ebmExpectation φ (QuadraticAssignment.koopmansBeckmannCost F D) := by
  intro h_ini W D F φ φ₀ T
  exact ⟨abs_cganForwardLogits_lt (by norm_num : (0 : ℝ) < 2) 1 1 h_ini W id (fun _ x ↦ x)
      (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ x ↦ x)
      D F, sum_exp_col_cganForward_succ 2 0 1 1 h_ini W id (fun _ x ↦ x) (fun _ ↦ W) (fun _ ↦ W)
      (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ ↦ W) (fun _ x ↦ x) D F,
    ebmPushforwardLoss_eq φ (QuadraticAssignment.koopmansBeckmannCost F D) T,
    ebmPushforwardLoss_localImproveMap_le φ F D (fun _ ↦ [(0, 1)]) 1⟩

end Witnesses

end Papers.arxiv_2604_20109
