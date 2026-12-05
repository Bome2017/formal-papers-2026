module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elijah Cadenhead, Cristian McGee, Xin Li,
   El Houcine Bergou, Aritra Dutta, "Beyond LoRA: Is Sparsity-Induced Adaptation Better?",
   arXiv:2606.13767 (v1), https://arxiv.org/abs/2606.13767. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13767.Defs
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Schur Spectral Bound, Row-Softmax Regularity, and Self-Attention Perturbation Bounds

Formalizes the transformer self-attention perturbation analysis of `arXiv:2606.13767v1`
("Beyond LoRA: Is Sparsity-Induced Adaptation Better?"), using `Matrix.rowSoftmax`
(`PaperLib.Analysis.Matrix.SinkhornScaling.Taylor`) and induced matrix `ℓ¹` / `ℓ_∞` operator
norms `Matrix.l1OpNorm` and `Matrix.linftyOpNorm`
(`PaperLib.Probability.Queueing.HypoexponentialRate`):

* Schur spectral norm bound (`spectralNorm_le_sqrt_l1_mul_linfty`).
* Induced operator-norm and spectral-norm bounds for `Matrix.rowSoftmax`
  (`rowSoftmax_linftyOpNorm_eq_one`, `rowSoftmax_linftyOpNorm_le_one`, `rowSoftmax_l1OpNorm_le`,
  `spectralNorm_rowSoftmax_le`).
* QKV concatenation spectral norm bound (`spectralNorm_qkvConcat_le`) and self-attention head
  perturbation bounds (`attn_head_update_bound`, `attn_head_update_bound_blocks`).
* Global `(1 / 2)`-Lipschitz continuity of `Matrix.rowSoftmax` (`rowSoftmax_lipschitzWith_half`),
  local `LipschitzOnWith` regularity of `attnQKVNonlin M` on `Metric.closedBall 0 R`
  (`attnHead_nonvacuous_lipschitzOnWith`), and a non-degenerate `2 × 2` witness
  (`attnHead_nonvacuous_witness`).

## Source correspondence

* `Sections/6-Appendix.tex:1138-1298` (`\label{subsubsec:transformer}`, `\label{thm:attn_head}`).
-/

public section

open Real Set
open scoped BigOperators Matrix NNReal InnerProductSpace

namespace Papers.arxiv_2606_13767

open scoped Matrix.Norms.Frobenius

/-! ### Schur Inequality, Softmax Bound, and Attention Head Bound (`thm:attn_head`) -/

section AttentionBounds

/-- Schur's spectral-norm inequality: `Matrix.spectralNorm A ≤ √(A.l1OpNorm * A.linftyOpNorm)`. -/
theorem spectralNorm_le_sqrt_l1_mul_linfty {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    Matrix.spectralNorm A ≤ Real.sqrt (A.l1OpNorm * A.linftyOpNorm) := by
  refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg A.l1OpNorm_nonneg A.linftyOpNorm_nonneg),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow_sum : ∀ i : m, (∑ j : n, |A i j|) ≤ A.linftyOpNorm := fun i ↦ by
    rw [Matrix.linftyOpNorm_def]
    have hs : (∑ j : n, |A i j|) = ↑(∑ j : n, ‖A i j‖₊) := by
      simp [NNReal.coe_sum, Real.norm_eq_abs]
    rw [hs]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖A r j‖₊)
      (Finset.mem_univ i))
  have hcol_sum : ∀ j : n, (∑ i : m, |A i j|) ≤ A.l1OpNorm := fun j ↦ by
    rw [Matrix.l1OpNorm_eq_sup_sum]
    have hs : (∑ i : m, |A i j|) = ↑(∑ i : m, ‖A i j‖₊) := by
      simp [NNReal.coe_sum, Real.norm_eq_abs]
    rw [hs]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun c : n ↦ ∑ i : m, ‖A i c‖₊)
      (Finset.mem_univ j))
  have hterm : ∀ i : m, ‖(A.toEuclideanLin x) i‖ ^ 2 ≤
      A.linftyOpNorm * ∑ j : n, |A i j| * (x.ofLp j) ^ 2 := fun i ↦ by
    have hcoord : (A.toEuclideanLin x) i = ∑ j : n, A i j * x.ofLp j := rfl
    rw [hcoord, Real.norm_eq_abs, sq_abs]
    have habs : |∑ j : n, A i j * x.ofLp j| ≤
        ∑ j : n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |x.ofLp j|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : n ↦ Real.sqrt |A i j|) (fun j : n ↦ Real.sqrt |A i j| * |x.ofLp j|)
    have hsq : (∑ j : n, A i j * x.ofLp j) ^ 2 ≤
        (∑ j : n, Real.sqrt |A i j| ^ 2) * ∑ j : n, (Real.sqrt |A i j| * |x.ofLp j|) ^ 2 := by
      have hsq1 : (∑ j : n, A i j * x.ofLp j) ^ 2 = |∑ j : n, A i j * x.ofLp j| ^ 2 :=
        (sq_abs _).symm
      rw [hsq1]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs
    have hleft : (∑ j : n, Real.sqrt |A i j| ^ 2) = ∑ j : n, |A i j| :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hright : (∑ j : n, (Real.sqrt |A i j| * |x.ofLp j|) ^ 2) =
        ∑ j : n, |A i j| * (x.ofLp j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hleft, hright] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (hrow_sum i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc ∑ i : m, ‖(A.toEuclideanLin x) i‖ ^ 2
      ≤ ∑ i : m, A.linftyOpNorm * ∑ j : n, |A i j| * (x.ofLp j) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = A.linftyOpNorm * ∑ i : m, ∑ j : n, |A i j| * (x.ofLp j) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = A.linftyOpNorm * ∑ j : n, (∑ i : m, |A i j|) * (x.ofLp j) ^ 2 := by
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ A.linftyOpNorm * ∑ j : n, A.l1OpNorm * (x.ofLp j) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol_sum j) (sq_nonneg _))
          A.linftyOpNorm_nonneg
    _ = A.l1OpNorm * A.linftyOpNorm * ∑ j : n, ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum]
        have hx : (∑ j : n, (x.ofLp j) ^ 2) = ∑ j : n, ‖x j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        rw [hx]
        ring

/-- For `0 < nHat`, `(Matrix.rowSoftmax A).linftyOpNorm = 1`. -/
theorem rowSoftmax_linftyOpNorm_eq_one {nHat : ℕ} (hn : 0 < nHat)
    (A : Matrix (Fin nHat) (Fin nHat) ℝ) : (Matrix.rowSoftmax A).linftyOpNorm = 1 := by
  have : Nonempty (Fin nHat) := ⟨⟨0, hn⟩⟩
  rw [Matrix.linftyOpNorm_def]
  have hne : (Finset.univ : Finset (Fin nHat)).Nonempty := Finset.univ_nonempty
  have hrow : ∀ i : Fin nHat, (∑ j : Fin nHat, ‖Matrix.rowSoftmax A i j‖₊) = 1 := fun i ↦ by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    have hsum : (∑ j : Fin nHat, (‖Matrix.rowSoftmax A i j‖₊ : ℝ)) =
        ∑ j : Fin nHat, Matrix.rowSoftmax A i j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Matrix.rowSoftmax_pos A i j)]
    rw [hsum]
    exact Matrix.sum_rowSoftmax A i
  have hsup :
      (Finset.univ.sup fun i : Fin nHat ↦ ∑ j : Fin nHat, ‖Matrix.rowSoftmax A i j‖₊) = 1 := by
    simp_rw [hrow]
    exact le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ : Fin nHat ↦ (1 : ℝ≥0)) hne.choose_spec)
  rw [hsup, NNReal.coe_one]

/-- For every `nHat : ℕ`, `(Matrix.rowSoftmax A).linftyOpNorm ≤ 1`. -/
theorem rowSoftmax_linftyOpNorm_le_one {nHat : ℕ} (A : Matrix (Fin nHat) (Fin nHat) ℝ) :
    (Matrix.rowSoftmax A).linftyOpNorm ≤ 1 := by
  by_cases hn : 0 < nHat
  · exact (rowSoftmax_linftyOpNorm_eq_one hn A).le
  · have hn0 : nHat = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    rw [Matrix.linftyOpNorm_def]
    simp

/-- For every `nHat : ℕ`, `(Matrix.rowSoftmax A).l1OpNorm ≤ nHat`. -/
theorem rowSoftmax_l1OpNorm_le {nHat : ℕ} (A : Matrix (Fin nHat) (Fin nHat) ℝ) :
    (Matrix.rowSoftmax A).l1OpNorm ≤ nHat := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hsup : (Finset.univ.sup fun j : Fin nHat ↦ ∑ i : Fin nHat, ‖Matrix.rowSoftmax A i j‖₊) ≤
      (nHat : ℝ≥0) := by
    refine Finset.sup_le fun j _ ↦ ?_
    calc (∑ i : Fin nHat, ‖Matrix.rowSoftmax A i j‖₊)
        ≤ ∑ _i : Fin nHat, (1 : ℝ≥0) := by
          refine Finset.sum_le_sum fun i _ ↦ NNReal.coe_le_coe.mp ?_
          rw [coe_nnNorm, Real.norm_eq_abs, Matrix.rowSoftmax_apply,
            abs_of_nonneg (Finset.softmax_nonneg Finset.univ (A i) j)]
          exact Finset.softmax_le_one (A i) (Finset.mem_univ j)
      _ = (nHat : ℝ≥0) := by simp
  exact_mod_cast hsup

/-- Spectral norm bound on row-wise softmax: `Matrix.spectralNorm (Matrix.rowSoftmax A) ≤ √nHat`
(`6-Appendix.tex:1275-1285`). -/
theorem spectralNorm_rowSoftmax_le {nHat : ℕ} (A : Matrix (Fin nHat) (Fin nHat) ℝ) :
    Matrix.spectralNorm (Matrix.rowSoftmax A) ≤ Real.sqrt nHat := by
  refine (spectralNorm_le_sqrt_l1_mul_linfty (Matrix.rowSoftmax A)).trans (Real.sqrt_le_sqrt ?_)
  calc (Matrix.rowSoftmax A).l1OpNorm * (Matrix.rowSoftmax A).linftyOpNorm
      ≤ (nHat : ℝ) * 1 :=
        mul_le_mul (rowSoftmax_l1OpNorm_le A) (rowSoftmax_linftyOpNorm_le_one A)
          (Matrix.linftyOpNorm_nonneg _) (Nat.cast_nonneg _)
    _ = nHat := mul_one _

/-- Spectral norm bound on the horizontally concatenated matrix `[W_Q | W_K | W_V]`:
`‖qkvConcat W_Q W_K W_V‖₂ ≤ √(‖W_Q‖₂² + ‖W_K‖₂² + ‖W_V‖₂²)` (`6-Appendix.tex:1245`). -/
theorem spectralNorm_qkvConcat_le {mHat d_k : ℕ}
    (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    Matrix.spectralNorm (qkvConcat W_Q W_K W_V) ≤
      Real.sqrt (Matrix.spectralNorm W_Q ^ 2 + Matrix.spectralNorm W_K ^ 2 +
        Matrix.spectralNorm W_V ^ 2) := by
  refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
  let xQ : EuclideanSpace ℝ (Fin d_k) := WithLp.toLp 2 fun j ↦ x.ofLp (Sum.inl j)
  let xK : EuclideanSpace ℝ (Fin d_k) := WithLp.toLp 2 fun j ↦ x.ofLp (Sum.inr (Sum.inl j))
  let xV : EuclideanSpace ℝ (Fin d_k) := WithLp.toLp 2 fun j ↦ x.ofLp (Sum.inr (Sum.inr j))
  have hlin : (qkvConcat W_Q W_K W_V).toEuclideanLin x =
      W_Q.toEuclideanLin xQ + W_K.toEuclideanLin xK + W_V.toEuclideanLin xV := by
    ext i
    simp only [PiLp.add_apply]
    change (qkvConcat W_Q W_K W_V *ᵥ x.ofLp) i =
      (W_Q *ᵥ xQ.ofLp) i + (W_K *ᵥ xK.ofLp) i + (W_V *ᵥ xV.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, qkvConcat_inl,
      qkvConcat_inr_inl, qkvConcat_inr_inr, xQ, xK, xV]
    ring
  have hxnorm : ‖xQ‖ ^ 2 + ‖xK‖ ^ 2 + ‖xV‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hsum : ∑ c : Fin d_k ⊕ Fin d_k ⊕ Fin d_k, (x.ofLp c) ^ 2 =
        (∑ j : Fin d_k, (xQ.ofLp j) ^ 2) + (∑ j : Fin d_k, (xK.ofLp j) ^ 2) +
          (∑ j : Fin d_k, (xV.ofLp j) ^ 2) := by
      simp only [Fintype.sum_sum_type, xQ, xK, xV]
      ring
    exact hsum.symm
  have htri : ‖(qkvConcat W_Q W_K W_V).toEuclideanLin x‖ ≤
      Matrix.spectralNorm W_Q * ‖xQ‖ + Matrix.spectralNorm W_K * ‖xK‖ +
        Matrix.spectralNorm W_V * ‖xV‖ := by
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add
      (Matrix.norm_toEuclideanLin_le_spectralNorm W_Q xQ)
      (Matrix.norm_toEuclideanLin_le_spectralNorm W_K xK)))
      (Matrix.norm_toEuclideanLin_le_spectralNorm W_V xV)
  have hcs : Matrix.spectralNorm W_Q * ‖xQ‖ + Matrix.spectralNorm W_K * ‖xK‖ +
      Matrix.spectralNorm W_V * ‖xV‖ ≤
      Real.sqrt (Matrix.spectralNorm W_Q ^ 2 + Matrix.spectralNorm W_K ^ 2 +
        Matrix.spectralNorm W_V ^ 2) * ‖x‖ := by
    refine (sq_le_sq₀
      (add_nonneg (add_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)))
        (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hxnorm]
    have h3 : (Matrix.spectralNorm W_Q * ‖xQ‖ + Matrix.spectralNorm W_K * ‖xK‖ +
          Matrix.spectralNorm W_V * ‖xV‖) ^ 2 ≤
        (Matrix.spectralNorm W_Q ^ 2 + Matrix.spectralNorm W_K ^ 2 +
          Matrix.spectralNorm W_V ^ 2) * (‖xQ‖ ^ 2 + ‖xK‖ ^ 2 + ‖xV‖ ^ 2) := by
      have hnonneg : 0 ≤ (Matrix.spectralNorm W_Q * ‖xK‖ - Matrix.spectralNorm W_K * ‖xQ‖) ^ 2 +
          (Matrix.spectralNorm W_Q * ‖xV‖ - Matrix.spectralNorm W_V * ‖xQ‖) ^ 2 +
          (Matrix.spectralNorm W_K * ‖xV‖ - Matrix.spectralNorm W_V * ‖xK‖) ^ 2 := by positivity
      linarith
    exact h3
  exact htri.trans hcs

/-- Algebraic additivity of `qkvConcat`. -/
private theorem qkvConcat_add {mHat d_k : ℕ}
    (W_Q₀ W_K₀ W_V₀ ΔW_Q ΔW_K ΔW_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    qkvConcat (W_Q₀ + ΔW_Q) (W_K₀ + ΔW_K) (W_V₀ + ΔW_V) =
      qkvConcat W_Q₀ W_K₀ W_V₀ + qkvConcat ΔW_Q ΔW_K ΔW_V := by
  ext i c
  rcases c with j | j | j <;> simp

/-- Theorem `thm:attn_head` (Upper bound on self-attention fine-tuned update):
under `‖X‖ ≤ C` and `L_σ`-Lipschitzness of `attnQKVNonlin M` on a set `U` containing both the
pretrained and fine-tuned QKV linear projections, the Frobenius norm difference of the attention
head outputs satisfies the `6-Appendix.tex:1254-1260` upper bound. -/
theorem attn_head_update_bound {nHat mHat d_k d_out : ℕ}
    (M : Matrix (Fin nHat) (Fin nHat) ℝ)
    (W_Q₀ W_K₀ W_V₀ ΔW_Q ΔW_K ΔW_V : Matrix (Fin mHat) (Fin d_k) ℝ)
    (W_O₀ ΔW_O : Matrix (Fin d_k) (Fin d_out) ℝ)
    (X : Matrix (Fin nHat) (Fin mHat) ℝ)
    {C L_σ : ℝ} (hX : ‖X‖ ≤ C) (hL : 0 ≤ L_σ)
    {U : Set (Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ)}
    (hT₀ : qkvLinear X W_Q₀ W_K₀ W_V₀ ∈ U)
    (hT₁ : qkvLinear X (W_Q₀ + ΔW_Q) (W_K₀ + ΔW_K) (W_V₀ + ΔW_V) ∈ U)
    (hlip : LipschitzOnWith L_σ.toNNReal (attnQKVNonlin M) U) :
    ‖attnHead M (W_Q₀ + ΔW_Q) (W_K₀ + ΔW_K) (W_V₀ + ΔW_V) (W_O₀ + ΔW_O) X -
        attnHead M W_Q₀ W_K₀ W_V₀ W_O₀ X‖ ≤
      C * (L_σ * Matrix.spectralNorm (qkvConcat ΔW_Q ΔW_K ΔW_V) * Matrix.spectralNorm W_O₀ +
        Real.sqrt nHat * Matrix.spectralNorm (W_V₀ + ΔW_V) * Matrix.spectralNorm ΔW_O) := by
  let T₀ := qkvLinear X W_Q₀ W_K₀ W_V₀
  let T₁ := qkvLinear X (W_Q₀ + ΔW_Q) (W_K₀ + ΔW_K) (W_V₀ + ΔW_V)
  let Z₀ := attnQKVNonlin M T₀
  let Z₁ := attnQKVNonlin M T₁
  have hdecomp : attnHead M (W_Q₀ + ΔW_Q) (W_K₀ + ΔW_K) (W_V₀ + ΔW_V) (W_O₀ + ΔW_O) X -
      attnHead M W_Q₀ W_K₀ W_V₀ W_O₀ X = (Z₁ - Z₀) * W_O₀ + Z₁ * ΔW_O := by
    rw [attnHead_def, attnHead_def]
    change Z₁ * (W_O₀ + ΔW_O) - Z₀ * W_O₀ = (Z₁ - Z₀) * W_O₀ + Z₁ * ΔW_O
    rw [Matrix.mul_add, Matrix.sub_mul]
    abel
  have hTdiff : T₁ - T₀ = X * qkvConcat ΔW_Q ΔW_K ΔW_V := by
    dsimp [T₁, T₀]
    rw [qkvLinear_def, qkvLinear_def, qkvConcat_add, Matrix.mul_add, add_sub_cancel_left]
  have hTbound : ‖T₁ - T₀‖ ≤ C * Matrix.spectralNorm (qkvConcat ΔW_Q ΔW_K ΔW_V) := by
    rw [hTdiff]
    exact (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans
      (mul_le_mul_of_nonneg_right hX (Matrix.spectralNorm_nonneg _))
  have hZdiff : ‖Z₁ - Z₀‖ ≤ L_σ * C * Matrix.spectralNorm (qkvConcat ΔW_Q ΔW_K ΔW_V) := by
    have hdist : dist Z₁ Z₀ ≤ (L_σ.toNNReal : ℝ) * dist T₁ T₀ := hlip.dist_le_mul T₁ hT₁ T₀ hT₀
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L_σ hL] at hdist
    exact hdist.trans (by
      calc L_σ * ‖T₁ - T₀‖ ≤ L_σ * (C * Matrix.spectralNorm (qkvConcat ΔW_Q ΔW_K ΔW_V)) :=
            mul_le_mul_of_nonneg_left hTbound hL
        _ = L_σ * C * Matrix.spectralNorm (qkvConcat ΔW_Q ΔW_K ΔW_V) := by ring)
  have hZ₁ : ‖Z₁‖ ≤ Real.sqrt nHat * C * Matrix.spectralNorm (W_V₀ + ΔW_V) := by
    dsimp [Z₁, T₁]
    rw [attnQKVNonlin_def, extractVBlock_qkvLinear]
    refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
    refine mul_le_mul (spectralNorm_rowSoftmax_le _)
      ((Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans
        (mul_le_mul_of_nonneg_right hX (Matrix.spectralNorm_nonneg _)))
      (norm_nonneg _) (Real.sqrt_nonneg _) |>.trans_eq (by ring)
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(Z₁ - Z₀) * W_O₀‖ ≤
      C * (L_σ * Matrix.spectralNorm (qkvConcat ΔW_Q ΔW_K ΔW_V) * Matrix.spectralNorm W_O₀) := by
    refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hZdiff (Matrix.spectralNorm_nonneg _)).trans_eq (by ring)
  have h2 : ‖Z₁ * ΔW_O‖ ≤
      C * (Real.sqrt nHat * Matrix.spectralNorm (W_V₀ + ΔW_V) * Matrix.spectralNorm ΔW_O) := by
    refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hZ₁ (Matrix.spectralNorm_nonneg _)).trans_eq (by ring)
  linarith

/-- Corollary of `attn_head_update_bound` replacing `‖ΔW_{QKV}‖₂` with
`√(‖ΔW_Q‖₂² + ‖ΔW_K‖₂² + ‖ΔW_V‖₂²)` (`6-Appendix.tex:1245`). -/
theorem attn_head_update_bound_blocks {nHat mHat d_k d_out : ℕ}
    (M : Matrix (Fin nHat) (Fin nHat) ℝ)
    (W_Q₀ W_K₀ W_V₀ ΔW_Q ΔW_K ΔW_V : Matrix (Fin mHat) (Fin d_k) ℝ)
    (W_O₀ ΔW_O : Matrix (Fin d_k) (Fin d_out) ℝ)
    (X : Matrix (Fin nHat) (Fin mHat) ℝ)
    {C L_σ : ℝ} (hX : ‖X‖ ≤ C) (hL : 0 ≤ L_σ)
    {U : Set (Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ)}
    (hT₀ : qkvLinear X W_Q₀ W_K₀ W_V₀ ∈ U)
    (hT₁ : qkvLinear X (W_Q₀ + ΔW_Q) (W_K₀ + ΔW_K) (W_V₀ + ΔW_V) ∈ U)
    (hlip : LipschitzOnWith L_σ.toNNReal (attnQKVNonlin M) U) :
    ‖attnHead M (W_Q₀ + ΔW_Q) (W_K₀ + ΔW_K) (W_V₀ + ΔW_V) (W_O₀ + ΔW_O) X -
        attnHead M W_Q₀ W_K₀ W_V₀ W_O₀ X‖ ≤
      C * (L_σ * Real.sqrt (Matrix.spectralNorm ΔW_Q ^ 2 + Matrix.spectralNorm ΔW_K ^ 2 +
          Matrix.spectralNorm ΔW_V ^ 2) * Matrix.spectralNorm W_O₀ +
        Real.sqrt nHat * Matrix.spectralNorm (W_V₀ + ΔW_V) * Matrix.spectralNorm ΔW_O) := by
  have hC : 0 ≤ C := (norm_nonneg X).trans hX
  have hqkv := spectralNorm_qkvConcat_le ΔW_Q ΔW_K ΔW_V
  refine (attn_head_update_bound M W_Q₀ W_K₀ W_V₀ ΔW_Q ΔW_K ΔW_V W_O₀ ΔW_O X hX hL
    hT₀ hT₁ hlip).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqkv hL)
    (Matrix.spectralNorm_nonneg _)

/-- Helper: variance of any vector `v` under a probability vector `p` on `Fin n` is at most
`(1 / 2) * ∑ j, v j ^ 2`. -/
private theorem simplex_variance_le_half_norm_sq {n : ℕ} (hn : 0 < n) (p v : Fin n → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j : Fin n, p j = 1) :
    ∑ j : Fin n, p j * (v j - ∑ k : Fin n, p k * v k) ^ 2 ≤ (1 / 2 : ℝ) * ∑ j : Fin n, v j ^ 2 := by
  let vbar : ℝ := ∑ k : Fin n, p k * v k
  have hvar : ∑ j : Fin n, p j * (v j - vbar) ^ 2 = (∑ j : Fin n, p j * v j ^ 2) - vbar ^ 2 := by
    calc ∑ j : Fin n, p j * (v j - vbar) ^ 2
        = ∑ j : Fin n, (p j * v j ^ 2 - 2 * vbar * (p j * v j) + vbar ^ 2 * p j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, p j * v j ^ 2) - 2 * vbar * (∑ j : Fin n, p j * v j) +
            vbar ^ 2 * ∑ j : Fin n, p j := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ j : Fin n, p j * v j ^ 2) - vbar ^ 2 := by rw [hp₁]; dsimp [vbar]; ring
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ p hne
  by_cases hhalf : p j₀ ≤ 1 / 2
  · rw [hvar]
    have hsub : 0 ≤ vbar ^ 2 := sq_nonneg _
    have hsum : ∑ j : Fin n, p j * v j ^ 2 ≤ (1 / 2 : ℝ) * ∑ j : Fin n, v j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right ((hj₀ j (Finset.mem_univ j)).trans hhalf) (sq_nonneg _)
    linarith
  · push Not at hhalf
    let sRest : Finset (Fin n) := Finset.univ.erase j₀
    let S : ℝ := ∑ j ∈ sRest, p j
    have hS_eq : S = 1 - p j₀ := by
      have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j₀)
      rw [hp₁] at hadd; dsimp [S, sRest]; linarith
    have hS_pos : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hp₀ j
    have hS_half : S ≤ 1 / 2 := by linarith
    have hp_le_S : ∀ j ∈ sRest, p j ≤ S := fun j hj ↦ Finset.single_le_sum (fun k _ ↦ hp₀ k) hj
    let R2 : ℝ := ∑ j ∈ sRest, v j ^ 2
    have hR2_nonneg : 0 ≤ R2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    by_cases hS0 : S = 0
    · have hp_zero : ∀ j ∈ sRest, p j = 0 := fun j hj ↦
        le_antisymm (hS0 ▸ hp_le_S j hj) (hp₀ j)
      have hpj₀ : p j₀ = 1 := by linarith
      have hvbar : vbar = v j₀ := by
        dsimp [vbar]
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ p k * v k) (Finset.mem_univ j₀),
          Finset.sum_eq_zero fun k hk ↦ by rw [hp_zero k hk, zero_mul], hpj₀, one_mul, add_zero]
      have hsum : ∑ j : Fin n, p j * v j ^ 2 = v j₀ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ p k * v k ^ 2) (Finset.mem_univ j₀),
          Finset.sum_eq_zero fun k hk ↦ by rw [hp_zero k hk, zero_mul], hpj₀, one_mul, add_zero]
      rw [hvar, hvbar, hsum, sub_self]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    · have hS_strict : 0 < S := lt_of_le_of_ne hS_pos (Ne.symm hS0)
      let w : ℝ := (∑ j ∈ sRest, p j * v j) / S
      have hw_sum : ∑ j ∈ sRest, p j * v j = S * w := by dsimp [w]; field_simp [hS_strict.ne']
      have hvbar_split : vbar = p j₀ * v j₀ + S * w := by
        dsimp [vbar]
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ p k * v k) (Finset.mem_univ j₀)]
        exact congrArg (p j₀ * v j₀ + ·) hw_sum
      have hw_sq_le : w ^ 2 ≤ R2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq sRest (fun j ↦ p j) (fun j ↦ v j)
        have hp2 : ∑ j ∈ sRest, p j ^ 2 ≤ S ^ 2 := by
          calc ∑ j ∈ sRest, p j ^ 2
              ≤ ∑ j ∈ sRest, S * p j := Finset.sum_le_sum fun j hj ↦ by
                  have hle := hp_le_S j hj; nlinarith [hp₀ j]
            _ = S * ∑ j ∈ sRest, p j := (Finset.mul_sum _ _ _).symm
            _ = S ^ 2 := by dsimp [S]; ring
        have hmul : (S * w) ^ 2 ≤ S ^ 2 * R2 := by
          rw [← hw_sum]; exact hcs.trans (mul_le_mul_of_nonneg_right hp2 hR2_nonneg)
        have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS_strict
        nlinarith [show (S * w) ^ 2 = S ^ 2 * w ^ 2 by ring]
      have hrest_var : (∑ j ∈ sRest, p j * v j ^ 2) - S * w ^ 2 =
          ∑ j ∈ sRest, p j * (v j - w) ^ 2 := by
        calc (∑ j ∈ sRest, p j * v j ^ 2) - S * w ^ 2
            = (∑ j ∈ sRest, p j * v j ^ 2) - 2 * w * (S * w) + w ^ 2 * S := by ring
          _ = (∑ j ∈ sRest, p j * v j ^ 2) - 2 * w * (∑ j ∈ sRest, p j * v j) +
                w ^ 2 * ∑ j ∈ sRest, p j := by rw [hw_sum]
          _ = ∑ j ∈ sRest, (p j * v j ^ 2 - 2 * w * (p j * v j) + w ^ 2 * p j) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = ∑ j ∈ sRest, p j * (v j - w) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by ring
      have hdecomp_var : (∑ j : Fin n, p j * v j ^ 2) - vbar ^ 2 =
          (1 - S) * S * (v j₀ - w) ^ 2 + ∑ j ∈ sRest, p j * (v j - w) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ p j * v j ^ 2) (Finset.mem_univ j₀),
          hvbar_split, show p j₀ = 1 - S by linarith, ← hrest_var]
        ring
      have hrest_bound : ∑ j ∈ sRest, p j * (v j - w) ^ 2 ≤ S * (R2 - w ^ 2) := by
        rw [← hrest_var]
        have hsum_le : ∑ j ∈ sRest, p j * v j ^ 2 ≤ S * R2 := by
          rw [show S * R2 = ∑ j ∈ sRest, S * v j ^ 2 from Finset.mul_sum sRest _ S]
          exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hp_le_S j hj) (sq_nonneg _)
        linarith
      have hfull_norm : ∑ j : Fin n, v j ^ 2 = v j₀ ^ 2 + R2 :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ v j ^ 2) (Finset.mem_univ j₀)).symm
      rw [hvar, hdecomp_var, hfull_norm]
      have h1 : 0 ≤ (1 / 2 - S) * (R2 - w ^ 2) := mul_nonneg (by linarith) (by linarith)
      have h2 : (1 - S) * S * (v j₀ - w) ^ 2 ≤ (1 / 2 : ℝ) * (v j₀ ^ 2 + w ^ 2) := by
        have hS1 : (1 - S) * S ≤ 1 / 4 := by nlinarith
        have hsq2 : (v j₀ - w) ^ 2 ≤ 2 * (v j₀ ^ 2 + w ^ 2) := by
          have : 0 ≤ (v j₀ + w) ^ 2 := sq_nonneg _; linarith
        nlinarith [sq_nonneg (v j₀ - w)]
      linarith

/-- Helper: operator norm bound `‖J v‖ ≤ (1 / 2) * ‖v‖` for the softmax Jacobian
`J v j = p j * (v j - ∑ k, p k * v k)`. -/
private theorem softmax_jacobian_norm_le {n : ℕ} (hn : 0 < n) (p v : Fin n → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j : Fin n, p j = 1) :
    ∑ j : Fin n, (p j * (v j - ∑ k : Fin n, p k * v k)) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ j : Fin n, v j ^ 2 := by
  let Jv : Fin n → ℝ := fun j ↦ p j * (v j - ∑ k : Fin n, p k * v k)
  let vbar : ℝ := ∑ k : Fin n, p k * v k
  let Jvbar : ℝ := ∑ k : Fin n, p k * Jv k
  have hid : ∑ j : Fin n, Jv j ^ 2 =
      ∑ j : Fin n, (Real.sqrt (p j) * (v j - vbar)) * (Real.sqrt (p j) * (Jv j - Jvbar)) := by
    have hzero : ∑ j : Fin n, Jv j * Jvbar = 0 := by
      rw [← Finset.sum_mul]
      have hsum0 : ∑ j : Fin n, Jv j = 0 := by
        calc ∑ j : Fin n, p j * (v j - vbar)
            = ∑ j : Fin n, (p j * v j - p j * vbar) := Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
          _ = (∑ j : Fin n, p j * v j) - (∑ j : Fin n, p j) * vbar := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = 0 := by rw [hp₁]; dsimp [vbar]; ring
      rw [hsum0, zero_mul]
    calc ∑ j : Fin n, Jv j ^ 2
        = (∑ j : Fin n, Jv j * Jv j) - ∑ j : Fin n, Jv j * Jvbar := by
          rw [hzero, sub_zero]; exact Finset.sum_congr rfl fun j _ ↦ sq _
      _ = ∑ j : Fin n, Jv j * (Jv j - Jvbar) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, (Real.sqrt (p j) * (v j - vbar)) *
            (Real.sqrt (p j) * (Jv j - Jvbar)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [Jv, vbar]
          calc p j * (v j - ∑ k, p k * v k) * (Jv j - Jvbar)
              = (Real.sqrt (p j) * Real.sqrt (p j)) * (v j - ∑ k, p k * v k) *
                  (Jv j - Jvbar) := by rw [Real.mul_self_sqrt (hp₀ j)]
            _ = (Real.sqrt (p j) * (v j - ∑ k, p k * v k)) *
                  (Real.sqrt (p j) * (Jv j - Jvbar)) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin n ↦ Real.sqrt (p j) * (v j - vbar))
    (fun j : Fin n ↦ Real.sqrt (p j) * (Jv j - Jvbar))
  have h1 : ∑ j : Fin n, (Real.sqrt (p j) * (v j - vbar)) ^ 2 =
      ∑ j : Fin n, p j * (v j - vbar) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hp₀ j)]
  have h2 : ∑ j : Fin n, (Real.sqrt (p j) * (Jv j - Jvbar)) ^ 2 =
      ∑ j : Fin n, p j * (Jv j - Jvbar) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hp₀ j)]
  have hvar₁ : ∑ j : Fin n, (Real.sqrt (p j) * (v j - vbar)) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, v j ^ 2 :=
    h1.symm ▸ simplex_variance_le_half_norm_sq hn p v hp₀ hp₁
  have hvar₂ : ∑ j : Fin n, (Real.sqrt (p j) * (Jv j - Jvbar)) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, Jv j ^ 2 :=
    h2.symm ▸ simplex_variance_le_half_norm_sq hn p Jv hp₀ hp₁
  have hsq4 : (∑ j : Fin n, Jv j ^ 2) ^ 2 ≤
      ((1 / 2 : ℝ) * ∑ j : Fin n, v j ^ 2) * ((1 / 2 : ℝ) * ∑ j : Fin n, Jv j ^ 2) := by
    nth_rw 1 [hid]
    exact hcs.trans
      (mul_le_mul hvar₁ hvar₂ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (by positivity))
  by_cases hJ0 : ∑ j : Fin n, Jv j ^ 2 = 0
  · rw [show ∑ j : Fin n, (p j * (v j - ∑ k : Fin n, p k * v k)) ^ 2 =
      ∑ j : Fin n, Jv j ^ 2 from rfl, hJ0]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  · have hJpos : 0 < ∑ j : Fin n, Jv j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hJ0)
    have hmul : (∑ j : Fin n, Jv j ^ 2) * (∑ j : Fin n, Jv j ^ 2) ≤
        ((1 / 4 : ℝ) * ∑ j : Fin n, v j ^ 2) * (∑ j : Fin n, Jv j ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right hmul hJpos

/-- `Matrix.rowSoftmax` is globally `(1 / 2)`-Lipschitz with respect to the Frobenius norm
(`6-Appendix.tex:1149`). -/
theorem rowSoftmax_lipschitzWith_half (nHat : ℕ) :
    LipschitzWith (2⁻¹ : ℝ≥0)
      (Matrix.rowSoftmax : Matrix (Fin nHat) (Fin nHat) ℝ → Matrix (Fin nHat) (Fin nHat) ℝ) := by
  by_cases hn : 0 < nHat
  · let vecSoftmax : EuclideanSpace ℝ (Fin nHat) → EuclideanSpace ℝ (Fin nHat) :=
      fun x ↦ WithLp.toLp 2 fun j ↦ Real.exp (x j) / ∑ k : Fin nHat, Real.exp (x k)
    let toE : (Fin nHat → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin nHat) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nHat ↦ ℝ)).symm.toContinuousLinearMap
    let proj : Fin nHat → EuclideanSpace ℝ (Fin nHat) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
    have hrow_lip : LipschitzWith (2⁻¹ : ℝ≥0) vecSoftmax := by
      have hcoord_fderiv : ∀ x : EuclideanSpace ℝ (Fin nHat), ∀ j : Fin nHat,
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin nHat) ↦
              Real.exp (y j) / ∑ k : Fin nHat, Real.exp (y k))
            ((vecSoftmax x j) • (proj j - ∑ k : Fin nHat, vecSoftmax x k • proj k)) x := by
        intro x j
        have hproj : ∀ k : Fin nHat, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin nHat) ↦ y k)
            (proj k) x := fun k ↦ (proj k).hasFDerivAt
        have hexp : ∀ k : Fin nHat, HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin nHat) ↦ Real.exp (y k))
            (Real.exp (x k) • proj k) x := fun k ↦ (hproj k).exp
        have hsum : HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin nHat) ↦ ∑ k : Fin nHat, Real.exp (y k))
            (∑ k : Fin nHat, Real.exp (x k) • proj k) x :=
          HasFDerivAt.fun_sum fun k _ ↦ hexp k
        have hS_pos : 0 < ∑ k : Fin nHat, Real.exp (x k) :=
          Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        have hinv := (hasFDerivAt_inv hS_pos.ne').comp x hsum
        have hdiv := (hexp j).fun_mul hinv
        refine hdiv.congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, sub_apply, sum_apply, Function.comp_apply,
          proj, EuclideanSpace.proj, smul_eq_mul, vecSoftmax, div_eq_mul_inv]
        simp_rw [mul_comm (Real.exp _) ((∑ k : Fin nHat, Real.exp (x k))⁻¹), mul_assoc,
          ← Finset.mul_sum]
        ring
      have hvec_fderiv : ∀ x : EuclideanSpace ℝ (Fin nHat),
          HasFDerivAt vecSoftmax
            (toE.comp (ContinuousLinearMap.pi fun j : Fin nHat ↦
              (vecSoftmax x j) • (proj j - ∑ k : Fin nHat, vecSoftmax x k • proj k))) x := by
        intro x
        exact toE.hasFDerivAt.comp x (hasFDerivAt_pi.mpr (hcoord_fderiv x))
      refine lipschitzWith_of_nnNorm_fderiv_le
        (fun x ↦ (hvec_fderiv x).differentiableAt) (fun x ↦ ?_)
      rw [(hvec_fderiv x).fderiv, ← NNReal.coe_le_coe, coe_nnNorm,
        ContinuousLinearMap.opNorm_le_iff (by norm_num)]
      intro v
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let p : Fin nHat → ℝ := fun j ↦ Real.exp (x j) / ∑ k : Fin nHat, Real.exp (x k)
      have hp₀ : ∀ j, 0 ≤ p j := fun j ↦
        div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      have hp₁ : ∑ j : Fin nHat, p j = 1 := by
        have hpos : 0 < ∑ k : Fin nHat, Real.exp (x k) :=
          Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        simp_rw [p, ← Finset.sum_div]
        exact div_self hpos.ne'
      have hnorm_lhs : ∑ j : Fin nHat,
          ‖((toE.comp (ContinuousLinearMap.pi fun j : Fin nHat ↦
            (vecSoftmax x j) • (proj j - ∑ k : Fin nHat, vecSoftmax x k • proj k)))
            v) j‖ ^ 2 =
          ∑ j : Fin nHat, (p j * (v.ofLp j - ∑ k : Fin nHat, p k * v.ofLp k)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        congr 1
        simp [toE, vecSoftmax, p, proj, sum_apply]
      have hnorm_rhs : (((2⁻¹ : ℝ≥0) : ℝ) ^ 2) * ∑ j : Fin nHat, ‖v j‖ ^ 2 =
          (1 / 4 : ℝ) * ∑ j : Fin nHat, (v.ofLp j) ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs, NNReal.coe_inv, NNReal.coe_ofNat]
        norm_num
      rw [hnorm_lhs, hnorm_rhs]
      exact softmax_jacobian_norm_le hn p v.ofLp hp₀ hp₁
    refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    have hnorm_sq : ∀ M : Matrix (Fin nHat) (Fin nHat) ℝ,
        ‖M‖ ^ 2 = ∑ i : Fin nHat, ∑ j : Fin nHat, ‖M i j‖ ^ 2 := fun M ↦ by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two]
    rw [mul_pow, hnorm_sq, hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let aᵢ : EuclideanSpace ℝ (Fin nHat) := WithLp.toLp 2 fun j ↦ A i j
    let bᵢ : EuclideanSpace ℝ (Fin nHat) := WithLp.toLp 2 fun j ↦ B i j
    have hdist := hrow_lip.dist_le_mul aᵢ bᵢ
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hlhs : ∑ j : Fin nHat, ‖(Matrix.rowSoftmax A - Matrix.rowSoftmax B) i j‖ ^ 2 =
        ∑ j : Fin nHat, ‖(vecSoftmax aᵢ - vecSoftmax bᵢ) j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [vecSoftmax, aᵢ, bᵢ, Matrix.rowSoftmax_apply, Finset.softmax_apply, Real.norm_eq_abs]
    have hrhs : ∑ j : Fin nHat, ‖(A - B) i j‖ ^ 2 = ∑ j : Fin nHat, ‖(aᵢ - bᵢ) j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [aᵢ, bᵢ, Real.norm_eq_abs]
    rw [hlhs, hrhs]
    simpa [NNReal.coe_inv, NNReal.coe_ofNat] using hsq
  · have hn0 : nHat = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact LipschitzWith.of_dist_le_mul fun A B ↦ by
      have : A = B := Subsingleton.elim A B
      simp [this]

/-- Extracts the `Q`, `K`, `V` blocks of any `T` via `qkvLinear 1` without unfolding
`extract*Block`. -/
private theorem extract_blocks_eq {nHat d_k : ℕ}
    (T : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    (extractQBlock T = Matrix.of fun i j ↦ T i (Sum.inl j)) ∧
    (extractKBlock T = Matrix.of fun i j ↦ T i (Sum.inr (Sum.inl j))) ∧
    (extractVBlock T = Matrix.of fun i j ↦ T i (Sum.inr (Sum.inr j))) := by
  let Q : Matrix (Fin nHat) (Fin d_k) ℝ := Matrix.of fun i j ↦ T i (Sum.inl j)
  let K : Matrix (Fin nHat) (Fin d_k) ℝ := Matrix.of fun i j ↦ T i (Sum.inr (Sum.inl j))
  let V : Matrix (Fin nHat) (Fin d_k) ℝ := Matrix.of fun i j ↦ T i (Sum.inr (Sum.inr j))
  have hT : qkvLinear (1 : Matrix (Fin nHat) (Fin nHat) ℝ) Q K V = T := by
    rw [qkvLinear_def, Matrix.one_mul]
    ext i c
    rcases c with j | j | j <;> simp [Q, K, V]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← hT]
    rw [extractQBlock_qkvLinear, Matrix.one_mul]
  · conv_lhs => rw [← hT]
    rw [extractKBlock_qkvLinear, Matrix.one_mul]
  · conv_lhs => rw [← hT]
    rw [extractVBlock_qkvLinear, Matrix.one_mul]

/-- Frobenius norm bound on extracted `Q`, `K`, `V` blocks of `T`. -/
private theorem norm_extract_blocks_le {nHat d_k : ℕ}
    (T : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    ‖extractQBlock T‖ ≤ ‖T‖ ∧ ‖extractKBlock T‖ ≤ ‖T‖ ∧ ‖extractVBlock T‖ ≤ ‖T‖ := by
  obtain ⟨hQ, hK, hV⟩ := extract_blocks_eq T
  have hle : ∀ (f : Fin d_k → (Fin d_k ⊕ Fin d_k ⊕ Fin d_k)) (hf : Function.Injective f),
      ‖(Matrix.of fun i j ↦ T i (f j) : Matrix (Fin nHat) (Fin d_k) ℝ)‖ ≤ ‖T‖ := by
    intro f hf
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have himg : (∑ j : Fin d_k, ‖T i (f j)‖ ^ (2 : ℝ)) =
        ∑ c ∈ Finset.univ.image f, ‖T i c‖ ^ (2 : ℝ) := by
      simpa using (Finset.sum_image (f := fun c ↦ ‖T i c‖ ^ (2 : ℝ))
        (fun a _ b _ hab ↦ hf hab)).symm
    rw [show (∑ j : Fin d_k, ‖(Matrix.of fun i j ↦ T i (f j)) i j‖ ^ (2 : ℝ)) =
      ∑ j : Fin d_k, ‖T i (f j)‖ ^ (2 : ℝ) from rfl, himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ]; exact hle Sum.inl Sum.inl_injective
  · rw [hK]; exact hle (fun j ↦ Sum.inr (Sum.inl j))
      (fun a b h ↦ Sum.inl.inj (Sum.inr.inj h))
  · rw [hV]; exact hle (fun j ↦ Sum.inr (Sum.inr j))
      (fun a b h ↦ Sum.inr.inj (Sum.inr.inj h))

/-- Linearity of `extractQBlock`, `extractKBlock`, and `extractVBlock` under subtraction. -/
private theorem extract_blocks_sub {nHat d_k : ℕ}
    (T₁ T₂ : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    extractQBlock (T₁ - T₂) = extractQBlock T₁ - extractQBlock T₂ ∧
    extractKBlock (T₁ - T₂) = extractKBlock T₁ - extractKBlock T₂ ∧
    extractVBlock (T₁ - T₂) = extractVBlock T₁ - extractVBlock T₂ := by
  obtain ⟨hQ₁, hK₁, hV₁⟩ := extract_blocks_eq T₁
  obtain ⟨hQ₂, hK₂, hV₂⟩ := extract_blocks_eq T₂
  obtain ⟨hQ, hK, hV⟩ := extract_blocks_eq (T₁ - T₂)
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [hQ₁, hQ₂, hQ, hK₁, hK₂, hK, hV₁, hV₂, hV]

/-- End-to-end Lipschitz regularity of `attnQKVNonlin M` on `Metric.closedBall 0 R` for
`0 < d_k` and `0 ≤ R` (`6-Appendix.tex:1149`). -/
theorem attnHead_nonvacuous_lipschitzOnWith {nHat d_k : ℕ} (_ : 0 < d_k)
    (M : Matrix (Fin nHat) (Fin nHat) ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (R ^ 2 / Real.sqrt d_k + Real.sqrt nHat).toNNReal (attnQKVNonlin M)
      (Metric.closedBall (0 : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) R) := by
  let L : ℝ := R ^ 2 / Real.sqrt d_k + Real.sqrt nHat
  have hL_nonneg : 0 ≤ L := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun T₁ hT₁ T₂ hT₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hT₁ hT₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_nonneg]
  let Q₁ := extractQBlock T₁
  let K₁ := extractKBlock T₁
  let V₁ := extractVBlock T₁
  let Q₂ := extractQBlock T₂
  let K₂ := extractKBlock T₂
  let V₂ := extractVBlock T₂
  let A₁ := (1 / Real.sqrt d_k) • (Q₁ * K₁ᵀ) + M
  let A₂ := (1 / Real.sqrt d_k) • (Q₂ * K₂ᵀ) + M
  have hsub : attnQKVNonlin M T₁ - attnQKVNonlin M T₂ =
      (Matrix.rowSoftmax A₁ - Matrix.rowSoftmax A₂) * V₁ + Matrix.rowSoftmax A₂ * (V₁ - V₂) := by
    rw [attnQKVNonlin_def, attnQKVNonlin_def]
    change Matrix.rowSoftmax A₁ * V₁ - Matrix.rowSoftmax A₂ * V₂ =
      (Matrix.rowSoftmax A₁ - Matrix.rowSoftmax A₂) * V₁ + Matrix.rowSoftmax A₂ * (V₁ - V₂)
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  obtain ⟨hQ₁, hK₁, hV₁⟩ := norm_extract_blocks_le T₁
  obtain ⟨hQ₂, hK₂, hV₂⟩ := norm_extract_blocks_le T₂
  obtain ⟨hQd, hKd, hVd⟩ := norm_extract_blocks_le (T₁ - T₂)
  obtain ⟨hQsub, hKsub, hVsub⟩ := extract_blocks_sub T₁ T₂
  have hQ_diff : ‖Q₁ - Q₂‖ ≤ ‖T₁ - T₂‖ := hQsub.symm ▸ hQd
  have hK_diff : ‖K₁ - K₂‖ ≤ ‖T₁ - T₂‖ := hKsub.symm ▸ hKd
  have hV_diff : ‖V₁ - V₂‖ ≤ ‖T₁ - T₂‖ := hVsub.symm ▸ hVd
  have hAdiff : A₁ - A₂ = (1 / Real.sqrt d_k) • ((Q₁ - Q₂) * K₁ᵀ + Q₂ * (K₁ - K₂)ᵀ) := by
    dsimp [A₁, A₂]
    rw [add_sub_add_right_eq_sub, ← smul_sub]
    congr 1
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  have hAnorm : ‖A₁ - A₂‖ ≤ (2 * R / Real.sqrt d_k) * ‖T₁ - T₂‖ := by
    rw [hAdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hmul1 : ‖(Q₁ - Q₂) * K₁ᵀ‖ ≤ ‖T₁ - T₂‖ * R := by
      refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
      refine mul_le_mul hQ_diff ((Matrix.spectralNorm_le_frobenius_norm _).trans ?_)
        (Matrix.spectralNorm_nonneg _) (norm_nonneg _)
      rw [Matrix.frobenius_norm_transpose]
      exact hK₁.trans hT₁
    have hmul2 : ‖Q₂ * (K₁ - K₂)ᵀ‖ ≤ R * ‖T₁ - T₂‖ := by
      refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
      refine mul_le_mul (hQ₂.trans hT₂) ((Matrix.spectralNorm_le_frobenius_norm _).trans ?_)
        (Matrix.spectralNorm_nonneg _) hR
      rw [Matrix.frobenius_norm_transpose]
      exact hK_diff
    have hsum := (norm_add_le _ _).trans (add_le_add hmul1 hmul2)
    calc (1 / Real.sqrt d_k) * ‖(Q₁ - Q₂) * K₁ᵀ + Q₂ * (K₁ - K₂)ᵀ‖
        ≤ (1 / Real.sqrt d_k) * (‖T₁ - T₂‖ * R + R * ‖T₁ - T₂‖) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * R / Real.sqrt d_k) * ‖T₁ - T₂‖ := by ring
  have hSdiff : ‖Matrix.rowSoftmax A₁ - Matrix.rowSoftmax A₂‖ ≤
      (R / Real.sqrt d_k) * ‖T₁ - T₂‖ := by
    have hsm := (rowSoftmax_lipschitzWith_half nHat).dist_le_mul A₁ A₂
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat] at hsm
    calc ‖Matrix.rowSoftmax A₁ - Matrix.rowSoftmax A₂‖ ≤ (2 : ℝ)⁻¹ * ‖A₁ - A₂‖ := hsm
      _ ≤ (2 : ℝ)⁻¹ * ((2 * R / Real.sqrt d_k) * ‖T₁ - T₂‖) :=
          mul_le_mul_of_nonneg_left hAnorm (by norm_num)
      _ = (R / Real.sqrt d_k) * ‖T₁ - T₂‖ := by ring
  have hterm1 : ‖(Matrix.rowSoftmax A₁ - Matrix.rowSoftmax A₂) * V₁‖ ≤
      (R ^ 2 / Real.sqrt d_k) * ‖T₁ - T₂‖ := by
    refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
    refine (mul_le_mul hSdiff ((Matrix.spectralNorm_le_frobenius_norm _).trans (hV₁.trans hT₁))
      (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : ‖Matrix.rowSoftmax A₂ * (V₁ - V₂)‖ ≤ Real.sqrt nHat * ‖T₁ - T₂‖ := by
    refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
    exact mul_le_mul (spectralNorm_rowSoftmax_le _) hV_diff (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [hsub]
  refine (norm_add_le _ _).trans ?_
  calc ‖(Matrix.rowSoftmax A₁ - Matrix.rowSoftmax A₂) * V₁‖ +
          ‖Matrix.rowSoftmax A₂ * (V₁ - V₂)‖
      ≤ (R ^ 2 / Real.sqrt d_k) * ‖T₁ - T₂‖ + Real.sqrt nHat * ‖T₁ - T₂‖ :=
        add_le_add hterm1 hterm2
    _ = L * ‖T₁ - T₂‖ := by dsimp [L]; ring

/-- Concrete non-degenerate `2 × 2` end-to-end non-vacuity witness (`M ≠ 0`, `X ≠ 0`, nonzero
base/update weights, strictly positive perturbation `0 < ‖attnHead₁ - attnHead₀‖`) for
`attn_head_update_bound` and `attnHead_nonvacuous_lipschitzOnWith`. -/
theorem attnHead_nonvacuous_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ΔW : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R := max ‖qkvLinear X W₀ W₀ W₀‖ ‖qkvLinear X (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW)‖
    let L_σ := R ^ 2 / Real.sqrt (2 : ℕ) + Real.sqrt (2 : ℕ)
    M ≠ 0 ∧ X ≠ 0 ∧ W₀ ≠ 0 ∧ ΔW ≠ 0 ∧
      0 < ‖attnHead M (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) X -
            attnHead M W₀ W₀ W₀ W₀ X‖ ∧
      ‖attnHead M (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) X -
          attnHead M W₀ W₀ W₀ W₀ X‖ ≤
        ‖X‖ * (L_σ * Matrix.spectralNorm (qkvConcat ΔW ΔW ΔW) * Matrix.spectralNorm W₀ +
          Real.sqrt (2 : ℕ) * Matrix.spectralNorm (W₀ + ΔW) * Matrix.spectralNorm ΔW) := by
  intro M X W₀ ΔW R L_σ
  have hM : M ≠ 0 := fun h ↦ by have := congrArg (· 0 1) h; simp [M] at this
  have hXne : X ≠ 0 := one_ne_zero
  have hWne : W₀ ≠ 0 := one_ne_zero
  have hΔne : ΔW ≠ 0 := one_ne_zero
  have hpos : 0 < ‖attnHead M (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) X -
      attnHead M W₀ W₀ W₀ W₀ X‖ := by
    rw [norm_pos_iff]
    intro hdiff
    have heq : attnHead M (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) X =
        attnHead M W₀ W₀ W₀ W₀ X := sub_eq_zero.mp hdiff
    have hV0 : extractVBlock (qkvLinear X W₀ W₀ W₀) * W₀ = 1 := by
      rw [extractVBlock_qkvLinear]; simp [X, W₀]
    have hV1 : extractVBlock (qkvLinear X (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW)) * (W₀ + ΔW) =
        (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [extractVBlock_qkvLinear]
      simp only [X, W₀, ΔW, Matrix.one_mul, ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      norm_num
    have hsum0 : ∑ j : Fin 2, attnHead M W₀ W₀ W₀ W₀ X 0 j = 1 := by
      rw [attnHead_def, attnQKVNonlin_def, Matrix.mul_assoc, hV0, Matrix.mul_one]
      exact Matrix.sum_rowSoftmax _ 0
    have hsum1 : ∑ j : Fin 2,
        attnHead M (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) X 0 j = 4 := by
      rw [attnHead_def, attnQKVNonlin_def, Matrix.mul_assoc, hV1, Matrix.mul_smul, Matrix.mul_one]
      have hmul : ∀ S : Matrix (Fin 2) (Fin 2) ℝ,
          (∑ j : Fin 2, ((4 : ℝ) • S) 0 j) = 4 * ∑ j : Fin 2, S 0 j := fun S ↦ by
        rw [Finset.mul_sum]; rfl
      rw [hmul, Matrix.sum_rowSoftmax _ 0]
      norm_num
    have hbad : (4 : ℝ) = 1 := by rw [← hsum1, heq, hsum0]
    norm_num at hbad
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hL : 0 ≤ L_σ := by positivity
  have hT₀ : qkvLinear X W₀ W₀ W₀ ∈
      Metric.closedBall (0 : Matrix (Fin 2) (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_left _ _
  have hT₁ : qkvLinear X (W₀ + ΔW) (W₀ + ΔW) (W₀ + ΔW) ∈
      Metric.closedBall (0 : Matrix (Fin 2) (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  exact ⟨hM, hXne, hWne, hΔne, hpos,
    attn_head_update_bound M W₀ W₀ W₀ ΔW ΔW ΔW W₀ ΔW X le_rfl hL hT₀ hT₁
      (attnHead_nonvacuous_lipschitzOnWith (by decide) M hR)⟩

end AttentionBounds

end Papers.arxiv_2606_13767

end
