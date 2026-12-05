module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.UniversalTheorem3

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Causal SequenceTransformer Witness for Universal Theorem 3

This module constructs a concrete, non-degenerate causal `NeuralNetwork.SequenceTransformer`
(`n = 2`, `d_model = 2`, `d_k = 1`, bias-free query and key projections `wq.bias = 0`,
`wk.bias = 0`) whose canonical matrix parameterization `seqTransformerMatParamRollout` satisfies
the attention non-degeneracy hypothesis $J_Q \neq 0$,
proving joint satisfiability of all hypotheses of `path_dependent_induced_geometry_of_zeroBias`
and instantiating Universal Theorem 3 directly without any bespoke
proxy parameterization.

## Main declarations

- `witnessSeqTransformer`: concrete causal `SequenceTransformer 1 1 2 1 1 2 1 1 2` with
  bias-free query and key projections and query weight parameter `wqVal`.
- `exists_nontrivial_sequenceTransformer_path_dependent_witness`: proves that all hypotheses of
  `path_dependent_induced_geometry_of_zeroBias` (including non-degeneracy $J_Q \neq 0$ of
  `seqTransformerMatParamRollout`) are jointly inhabited on `witnessSeqTransformer t₀`.
- `exists_nontrivial_sequenceTransformer_theorem3_conclusion`: direct specialization of
  `path_dependent_induced_geometry_of_zeroBias` to `witnessSeqTransformer t₀`.

## Source correspondence

- `iclr2027_conference.tex`:
  `witnessSeqTransformer`, `exists_nontrivial_sequenceTransformer_path_dependent_witness`,
  `exists_nontrivial_sequenceTransformer_theorem3_conclusion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix NeuralNetwork Optimization Real Set
open scoped BigOperators InnerProduct Topology

/-! ### Concrete Non-Degenerate `SequenceTransformer` Witness -/

section ConcreteWitness

/-- Concrete causal `SequenceTransformer 1 1 2 1 1 2 1 1 2` with one decoder layer, bias-free
query and key projections (`wq.bias = 0`, `wk.bias = 0`), and scalar query weight `wqVal`. -/
def witnessSeqTransformer (wqVal : ℝ) : SequenceTransformer 1 1 2 1 1 2 1 1 2 where
  inEmbed := ⟨0, 0⟩
  outEmbed := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, 0⟩
  posEncIn := 0
  posEncOut := fun pos a ↦ if a = 1 then (if pos = 0 then 1 else -1) else 0
  encoder := []
  decoder :=
    [{ selfAttn :=
        ⟨fun _ ↦
          { wq := ⟨Matrix.of fun _ b ↦ if b = 1 then wqVal else 0, 0⟩
            wk := ⟨Matrix.of fun _ b ↦ if b = 1 then 1 else 0, 0⟩
            wv := ⟨Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0, 0⟩ },
          ⟨1, 0⟩⟩
       crossAttn := ⟨fun _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0⟩⟩
       ffn := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
       norm1 := ⟨fun _ ↦ 1, 0⟩
       norm2 := ⟨fun _ ↦ 1, 0⟩
       norm3 := ⟨fun _ ↦ 1, 0⟩ }]
  outProj := ⟨Matrix.of fun _ a ↦ if a = 0 then 1 else 0, 0⟩

private def witnessZeroAffine (m k : ℕ) : AffineLayer m k := ⟨0, 0⟩

private def witnessUnitNorm : LayerNormAffine 2 := ⟨fun _ ↦ 1, 0⟩

private def witnessOutEmbed : AffineLayer 1 2 :=
  ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, 0⟩

private def witnessOutProj : AffineLayer 2 1 :=
  ⟨Matrix.of fun _ a ↦ if a = 0 then 1 else 0, 0⟩

private def witnessPosEncOut : Fin 2 → Fin 2 → ℝ :=
  fun pos a ↦ if a = 1 then (if pos = 0 then 1 else -1) else 0

private def witnessHeadParam (wqVal : ℝ) : AttentionHead 2 1 2 where
  wq := ⟨Matrix.of fun _ b ↦ if b = 1 then wqVal else 0, 0⟩
  wk := ⟨Matrix.of fun _ b ↦ if b = 1 then 1 else 0, 0⟩
  wv := ⟨Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0, 0⟩

private def witnessDecoderLayerParam (wqVal : ℝ) : TransformerDecoderLayer 1 2 1 2 1 where
  selfAttn := ⟨fun _ ↦ witnessHeadParam wqVal, ⟨1, 0⟩⟩
  crossAttn := ⟨fun _ ↦ ⟨witnessZeroAffine 2 1, witnessZeroAffine 2 1, witnessZeroAffine 2 2⟩,
    witnessZeroAffine 2 2⟩
  ffn := ⟨witnessZeroAffine 2 1, witnessZeroAffine 1 2⟩
  norm1 := witnessUnitNorm
  norm2 := witnessUnitNorm
  norm3 := witnessUnitNorm

/-- Definitional unfolding of `witnessSeqTransformer`. -/
lemma witnessSeqTransformer_def (wqVal : ℝ) :
    witnessSeqTransformer wqVal =
      { inEmbed := ⟨0, 0⟩
        outEmbed := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, 0⟩
        posEncIn := 0
        posEncOut := fun pos a ↦ if a = 1 then (if pos = 0 then 1 else -1) else 0
        encoder := []
        decoder :=
          [{ selfAttn :=
              ⟨fun _ ↦
                { wq := ⟨Matrix.of fun _ b ↦ if b = 1 then wqVal else 0, 0⟩
                  wk := ⟨Matrix.of fun _ b ↦ if b = 1 then 1 else 0, 0⟩
                  wv := ⟨Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0, 0⟩ },
                ⟨1, 0⟩⟩
             crossAttn := ⟨fun _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0⟩⟩
             ffn := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
             norm1 := ⟨fun _ ↦ 1, 0⟩
             norm2 := ⟨fun _ ↦ 1, 0⟩
             norm3 := ⟨fun _ ↦ 1, 0⟩ }]
        outProj := ⟨Matrix.of fun _ a ↦ if a = 0 then 1 else 0, 0⟩ } := by rfl

private noncomputable def witnessRolloutScalar (wqVal : ℝ) : ℝ :=
  autoregressiveRollout (witnessSeqTransformer wqVal) Real.tanh 1 0 0 1 1

private noncomputable def witnessToMatQ (w : ℝ) : EuclideanSpace ℝ (Fin (qkMatDim 2 1)) :=
  extractSeqTransformerQMat (witnessSeqTransformer w) ⟨0, by simp [witnessSeqTransformer]⟩ 0

private noncomputable def witnessMK : EuclideanSpace ℝ (Fin (qkMatDim 2 1)) :=
  extractSeqTransformerKMat (witnessSeqTransformer 0) ⟨0, by simp [witnessSeqTransformer]⟩ 0

private noncomputable def witnessRest :
    EuclideanSpace ℝ (Fin (seqRestDim 1 1 2 1 1 2 1 1 2 0 1 (0 : Fin 1) 0)) :=
  extractSeqTransformerRest (witnessSeqTransformer 0) ⟨0, by simp [witnessSeqTransformer]⟩ 0

private lemma witnessToMatQ_eq_smul (w : ℝ) :
    witnessToMatQ w = w • witnessToMatQ 1 := by
  apply WithLp.ofLp_injective
  ext idx
  obtain ⟨ij, hij⟩ := finProdFinEquiv.surjective (Fin.cast (qkMatDim_def 2 1) idx)
  have hidx : idx = Fin.cast (qkMatDim_def 2 1).symm (finProdFinEquiv ij) := by
    rw [hij, Fin.cast_cast, Fin.cast_refl, id_eq]
  rw [hidx, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    witnessToMatQ, witnessToMatQ, extractSeqTransformerQMat_apply, extractSeqTransformerQMat_apply]
  simp only [witnessSeqTransformer, List.getElem_cons_zero, Matrix.of_apply]
  split_ifs <;> simp

private lemma witnessKMat_eq (w : ℝ) :
    extractSeqTransformerKMat (witnessSeqTransformer w)
      ⟨0, by simp [witnessSeqTransformer]⟩ 0 = witnessMK := by
  apply WithLp.ofLp_injective
  ext idx
  obtain ⟨ij, hij⟩ := finProdFinEquiv.surjective (Fin.cast (qkMatDim_def 2 1) idx)
  have hidx : idx = Fin.cast (qkMatDim_def 2 1).symm (finProdFinEquiv ij) := by
    rw [hij, Fin.cast_cast, Fin.cast_refl, id_eq]
  rw [hidx, extractSeqTransformerKMat_apply, witnessMK, extractSeqTransformerKMat_apply]
  rfl

private lemma witnessRest_eq (w : ℝ) :
    extractSeqTransformerRest (witnessSeqTransformer w)
      ⟨0, by simp [witnessSeqTransformer]⟩ 0 = witnessRest := by
  refine eq_of_heq (extractSeqTransformerRest_heq_of_congr (0 : Fin 1) rfl rfl rfl rfl rfl rfl
    rfl rfl (fun l₁ _ _ ↦ Fin.elim0 l₁) fun l₁ l₂ _ ↦ ?_)
  have hl₁ : l₁ = ⟨0, by simp [witnessSeqTransformer]⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (by simpa [witnessSeqTransformer] using l₁.2))
  have hl₂ : l₂ = ⟨0, by simp [witnessSeqTransformer]⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (by simpa [witnessSeqTransformer] using l₂.2))
  subst hl₁ hl₂
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun k hk ↦ ?_⟩
  exact False.elim (hk (Prod.ext rfl (Fin.eq_zero k)))

private lemma witness_seqTransformer_extract_eq (w : ℝ) :
    seqTransformerOfQKMatRest 0 1 (0 : Fin 1) 0
      (packQKRestParams (witnessToMatQ w) witnessMK witnessRest) = witnessSeqTransformer w := by
  have heq := seqTransformerOfQKMatRest_extract_eq (witnessSeqTransformer w)
    ⟨0, by simp [witnessSeqTransformer]⟩ 0 rfl rfl
  change seqTransformerOfQKMatRest 0 1 (0 : Fin 1) 0
      (packQKRestParams (witnessToMatQ w)
        (extractSeqTransformerKMat (witnessSeqTransformer w)
          ⟨0, by simp [witnessSeqTransformer]⟩ 0)
        (extractSeqTransformerRest (witnessSeqTransformer w)
          ⟨0, by simp [witnessSeqTransformer]⟩ 0)) = _ at heq
  rw [witnessKMat_eq w, witnessRest_eq w] at heq
  exact heq

private lemma packQKRestParams_left_eq_add {p_Q p_K p_rest : ℕ}
    (u : EuclideanSpace ℝ (Fin p_Q)) (v : EuclideanSpace ℝ (Fin p_K))
    (w : EuclideanSpace ℝ (Fin p_rest)) :
    packQKRestParams u v w =
      packQKRestParams (0 : EuclideanSpace ℝ (Fin p_Q)) v w + inlQCLM p_Q p_K p_rest u := by
  apply WithLp.ofLp_injective
  ext idx
  rw [WithLp.ofLp_add, Pi.add_apply, inlQCLM_apply]
  simp only [packQKRestParams_def, WithLp.ofLp_toLp, WithLp.ofLp_zero]
  refine Fin.addCases (fun ij ↦ ?_) (fun t ↦ ?_) idx
  · rw [Fin.append_left, Fin.append_left, Fin.append_left]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij
    · rw [Fin.append_left, Fin.append_left, Fin.append_left, Pi.zero_apply, zero_add]
    · rw [Fin.append_right, Fin.append_right, Fin.append_right, Pi.zero_apply, add_zero]
  · rw [Fin.append_right, Fin.append_right, Fin.append_right, Pi.zero_apply, add_zero]

private lemma contDiff_tanh : ContDiff ℝ 1 Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦
      (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
  rw [heq]
  exact ((Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div
    (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg))
    fun x ↦ (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne').of_le le_top

private lemma witnessRolloutScalar_eq_matParam (w : ℝ) :
    witnessRolloutScalar w =
      (seqTransformerMatParamRollout (d_in := 1) (d_model := 2) (h := 1) (d_k := 1)
        (d_v := 2) (d_ff := 1) (nSrc := 1) (n := 2)
        0 1 (0 : Fin 1) 0 Real.tanh 1 0 0 1
        (packQKRestParams (witnessToMatQ w) witnessMK witnessRest)).ofLp 1 := by
  rw [seqTransformerMatParamRollout_def, WithLp.ofLp_toLp, witness_seqTransformer_extract_eq w,
    witnessRolloutScalar]

private lemma contDiff_witnessRolloutScalar : ContDiff ℝ 1 witnessRolloutScalar := by
  have heq : witnessRolloutScalar =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) ∘
        seqTransformerMatParamRollout (d_in := 1) (d_model := 2) (h := 1) (d_k := 1)
          (d_v := 2) (d_ff := 1) (nSrc := 1) (n := 2)
          0 1 (0 : Fin 1) 0 Real.tanh 1 0 0 1 ∘
        fun w : ℝ ↦ packQKRestParams (witnessToMatQ w) witnessMK witnessRest := by
    ext w
    exact witnessRolloutScalar_eq_matParam w
  rw [heq]
  have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.contDiff
  have hroll : ContDiff ℝ 1
      (seqTransformerMatParamRollout (d_in := 1) (d_model := 2) (h := 1) (d_k := 1)
        (d_v := 2) (d_ff := 1) (nSrc := 1) (n := 2)
        0 1 (0 : Fin 1) 0 Real.tanh 1 0 0 1) :=
    contDiff_seqTransformerMatParamRollout (d_in := 1) (d_model := 2) (h := 1) (d_k := 1)
      (d_v := 2) (d_ff := 1) (nSrc := 1) (n := 2) 0 1 (0 : Fin 1) 0 contDiff_tanh zero_lt_one 0 0 1
  have hpack : ContDiff ℝ 1
      (fun w : ℝ ↦ packQKRestParams (witnessToMatQ w) witnessMK witnessRest) := by
    have hfun : (fun w : ℝ ↦ packQKRestParams (witnessToMatQ w) witnessMK witnessRest) =
        fun w : ℝ ↦
          packQKRestParams (0 : EuclideanSpace ℝ (Fin (qkMatDim 2 1))) witnessMK witnessRest +
            inlQCLM (qkMatDim 2 1) (qkMatDim 2 1)
              (seqRestDim 1 1 2 1 1 2 1 1 2 0 1 (0 : Fin 1) 0) (w • witnessToMatQ 1) := by
      ext w idx
      rw [witnessToMatQ_eq_smul w, packQKRestParams_left_eq_add]
    rw [hfun]
    exact contDiff_const.add
      ((inlQCLM _ _ _).contDiff.comp (contDiff_id.smul contDiff_const))
  exact hcoord.comp (hroll.comp hpack)

private def witnessEmbedOut (Y : Fin 2 → Fin 1 → ℝ) (r a : Fin 2) : ℝ :=
  if a = 0 then Y r 0 else if r = 0 then 1 else -1

private lemma witness_crossAttn_zero (x : Fin 2 → Fin 2 → ℝ) (y : Fin 1 → Fin 2 → ℝ) :
    (⟨fun _ : Fin 1 ↦ ⟨witnessZeroAffine 2 1, witnessZeroAffine 2 1, witnessZeroAffine 2 2⟩,
      witnessZeroAffine 2 2⟩ : MultiHeadAttention 1 2 1 2).eval (fullMask 2 1) x y = 0 := by
  ext i c
  simp [MultiHeadAttention.eval_apply, AffineLayer.eval_apply, witnessZeroAffine, mulVec]

private lemma witness_ffn_zero (x : Fin 2 → ℝ) :
    (⟨witnessZeroAffine 2 1, witnessZeroAffine 1 2⟩ :
      FeedForwardSublayer 2 1).eval Real.tanh x = 0 := by
  ext c
  simp [FeedForwardSublayer.eval_apply, AffineLayer.eval_apply, witnessZeroAffine, mulVec]

private lemma witness_embedOut_eval (w : ℝ) (Y : Fin 2 → Fin 1 → ℝ) :
    (witnessSeqTransformer w).embedOut Y = witnessEmbedOut Y := by
  ext r a
  simp only [SequenceTransformer.embedOut_apply, witnessSeqTransformer_def,
    AffineLayer.eval_apply, mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, add_zero, Fin.sum_univ_one, witnessEmbedOut]
  fin_cases a <;> simp

private lemma witness_selfAttn_eval_eq (w : ℝ) (Y : Fin 2 → Fin 1 → ℝ) (i : Fin 2) :
    (witnessDecoderLayerParam w).selfAttn.eval (causalMask 2)
      ((witnessSeqTransformer w).embedOut Y) ((witnessSeqTransformer w).embedOut Y) i =
      scaledDotProductAttention (causalMask 2)
        (fun r (_ : Fin 1) ↦ w * (if r = 0 then 1 else -1))
        (fun s (_ : Fin 1) ↦ if s = 0 then 1 else -1)
        (fun s a ↦ if a = 0 then (if s = 0 then 1 else -1) else 0) i := by
  let M := (witnessDecoderLayerParam w).selfAttn
  have hemb := witness_embedOut_eval w Y
  have hhead : (M.heads 0).eval (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
      ((witnessSeqTransformer w).embedOut Y) =
      scaledDotProductAttention (causalMask 2)
        (fun r (_ : Fin 1) ↦ w * (if r = 0 then 1 else -1))
        (fun s (_ : Fin 1) ↦ if s = 0 then 1 else -1)
        (fun s a ↦ if a = 0 then (if s = 0 then 1 else -1) else 0) := by
    rw [AttentionHead.eval_def]
    have hwq : (fun r ↦ (M.heads 0).wq.eval ((witnessSeqTransformer w).embedOut Y r)) =
        fun r (_ : Fin 1) ↦ w * (if r = 0 then 1 else -1) := by
      ext r c; fin_cases c; rw [hemb]
      simp [M, witnessDecoderLayerParam, witnessHeadParam, AffineLayer.eval_apply, mulVec,
        dotProduct, Fin.sum_univ_two, witnessEmbedOut]
    have hwk : (fun s ↦ (M.heads 0).wk.eval ((witnessSeqTransformer w).embedOut Y s)) =
        fun s (_ : Fin 1) ↦ if s = 0 then 1 else -1 := by
      ext s c; fin_cases c; rw [hemb]
      simp [M, witnessDecoderLayerParam, witnessHeadParam, AffineLayer.eval_apply, mulVec,
        dotProduct, Fin.sum_univ_two, witnessEmbedOut]
    have hwv : (fun s ↦ (M.heads 0).wv.eval ((witnessSeqTransformer w).embedOut Y s)) =
        fun s a ↦ if a = 0 then (if s = 0 then 1 else -1) else 0 := by
      ext s a; rw [hemb]
      simp only [M, witnessDecoderLayerParam, witnessHeadParam, AffineLayer.eval_apply, mulVec,
        dotProduct, Fin.sum_univ_two, witnessEmbedOut, Matrix.of_apply, Pi.zero_apply, add_zero]
      fin_cases a <;> simp
    rw [hwq, hwk, hwv]
  ext c
  rw [← hhead]
  change M.eval (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
    ((witnessSeqTransformer w).embedOut Y) i c = _
  rw [MultiHeadAttention.eval_apply]
  have hwo : M.wo = ⟨1, 0⟩ := rfl
  rw [hwo]
  simp only [AffineLayer.eval_apply, mulVec, dotProduct, Matrix.one_apply, Pi.zero_apply, add_zero]
  rw [Fin.sum_univ_two]
  have hcat0 : M.concatHeads (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
      ((witnessSeqTransformer w).embedOut Y) i 0 =
      (M.heads 0).eval (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
        ((witnessSeqTransformer w).embedOut Y) i 0 := by
    have hidx : (0 : Fin (1 * 2)) = finProdFinEquiv (0, 0) := rfl
    conv_lhs => rw [hidx, MultiHeadAttention.concatHeads_finProdFinEquiv]
  have hcat1 : M.concatHeads (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
      ((witnessSeqTransformer w).embedOut Y) i 1 =
      (M.heads 0).eval (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
        ((witnessSeqTransformer w).embedOut Y) i 1 := by
    have hidx : (1 : Fin (1 * 2)) = finProdFinEquiv (0, 1) := rfl
    conv_lhs => rw [hidx, MultiHeadAttention.concatHeads_finProdFinEquiv]
  fin_cases c
  · dsimp only
    change (if (0 : Fin 2) = (0 : Fin (1 * 2)) then 1 else 0) *
        M.concatHeads (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
          ((witnessSeqTransformer w).embedOut Y) i 0 +
        (if (0 : Fin 2) = (1 : Fin (1 * 2)) then 1 else 0) *
        M.concatHeads (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
          ((witnessSeqTransformer w).embedOut Y) i 1 = _
    rw [hcat0, hcat1]; simp
  · dsimp only
    change (if (1 : Fin 2) = (0 : Fin (1 * 2)) then 1 else 0) *
        M.concatHeads (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
          ((witnessSeqTransformer w).embedOut Y) i 0 +
        (if (1 : Fin 2) = (1 : Fin (1 * 2)) then 1 else 0) *
        M.concatHeads (causalMask 2) ((witnessSeqTransformer w).embedOut Y)
          ((witnessSeqTransformer w).embedOut Y) i 1 = _
    rw [hcat0, hcat1]; simp

private lemma witness_seqTransformer_eval_formula (w : ℝ) (Y : Fin 2 → Fin 1 → ℝ) (i : Fin 2) :
    (witnessSeqTransformer w).eval Real.tanh 1 0 Y i 0 =
      let d := if i = 0 then (1 : ℝ)
        else (Real.exp (-w) - Real.exp w) / (Real.exp (-w) + Real.exp w)
      let r : ℝ := if i = 0 then 1 else -1
      let s1 : Fin 2 → ℝ := witnessUnitNorm.eval 1 ![Y i 0 + d, r]
      let s2 : Fin 2 → ℝ := witnessUnitNorm.eval 1 s1
      (witnessUnitNorm.eval 1 s2) 0 := by
  have hsa := witness_selfAttn_eval_eq w Y i
  have hemb := witness_embedOut_eval w Y
  rw [SequenceTransformer.eval_apply, SequenceTransformer.decode_def]
  change (witnessOutProj.eval (TransformerDecoderLayer.evalStack [witnessDecoderLayerParam w]
    Real.tanh 1 ((witnessSeqTransformer w).encode Real.tanh 1 0)
    ((witnessSeqTransformer w).embedOut Y) i)) 0 = _
  simp only [TransformerDecoderLayer.evalStack_cons, TransformerDecoderLayer.evalStack_nil,
    TransformerDecoderLayer.eval_apply, TransformerDecoderLayer.crossAttnSublayer_apply,
    TransformerDecoderLayer.selfAttnSublayer_apply, residualSublayer_def, witnessOutProj,
    AffineLayer.eval_apply, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    add_zero, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, one_mul, zero_mul]
  have hca : (witnessDecoderLayerParam w).crossAttn =
      ⟨fun _ : Fin 1 ↦ ⟨witnessZeroAffine 2 1, witnessZeroAffine 2 1, witnessZeroAffine 2 2⟩,
        witnessZeroAffine 2 2⟩ := rfl
  have hffn : (witnessDecoderLayerParam w).ffn = ⟨witnessZeroAffine 2 1, witnessZeroAffine 1 2⟩ :=
    rfl
  have hn1 : (witnessDecoderLayerParam w).norm1 = witnessUnitNorm := rfl
  have hn2 : (witnessDecoderLayerParam w).norm2 = witnessUnitNorm := rfl
  have hn3 : (witnessDecoderLayerParam w).norm3 = witnessUnitNorm := rfl
  rw [hn1, hn2, hn3, hca, hffn, witness_crossAttn_zero, Pi.zero_apply, witness_ffn_zero,
    add_zero, add_zero, hsa, hemb]
  have hsum : witnessEmbedOut Y i +
      scaledDotProductAttention (causalMask 2)
        (fun (r : Fin 2) (_ : Fin 1) ↦ w * (if r = 0 then 1 else -1))
        (fun (s : Fin 2) (_ : Fin 1) ↦ if s = 0 then 1 else -1)
        (fun s a ↦ if a = 0 then (if s = 0 then 1 else -1) else 0) i =
      ![Y i 0 + if i = 0 then (1 : ℝ)
          else (Real.exp (-w) - Real.exp w) / (Real.exp (-w) + Real.exp w),
        if i = 0 then (1 : ℝ) else -1] := by
    ext a
    fin_cases i
    · have hmask : causalMask 2 0 = {0} := by
        ext j
        simp only [causalMask_def, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        fin_cases j <;> simp
      have ha0 : scaledDotProductAttention (causalMask 2)
          (fun (r : Fin 2) (_ : Fin 1) ↦ w * (if r = 0 then 1 else -1))
          (fun (s : Fin 2) (_ : Fin 1) ↦ if s = 0 then 1 else -1)
          (fun s a ↦ if a = 0 then (if s = 0 then 1 else -1) else 0) 0 = ![1, 0] := by
        ext c
        rw [scaledDotProductAttention_apply, hmask, Finset.sum_singleton,
          attentionWeights_of_mem _ _ _ 0 (by simp [hmask]), hmask,
          Finset.softmax_singleton_self, one_mul]
        fin_cases c <;> simp
      change witnessEmbedOut Y 0 a + scaledDotProductAttention (causalMask 2) _ _ _ 0 a = _
      rw [ha0]
      fin_cases a <;> simp [witnessEmbedOut]
    · have hmask : causalMask 2 1 = Finset.univ := by
        ext j
        simp only [causalMask_def, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases j <;> omega
      have ha1 : scaledDotProductAttention (causalMask 2)
          (fun (r : Fin 2) (_ : Fin 1) ↦ w * (if r = 0 then 1 else -1))
          (fun (s : Fin 2) (_ : Fin 1) ↦ if s = 0 then 1 else -1)
          (fun s a ↦ if a = 0 then (if s = 0 then 1 else -1) else 0) 1 =
          ![(Real.exp (-w) - Real.exp w) / (Real.exp (-w) + Real.exp w), 0] := by
        ext c
        rw [scaledDotProductAttention_apply, hmask, Fin.sum_univ_two,
          attentionWeights_of_mem _ _ _ 1 (by simp [hmask]),
          attentionWeights_of_mem _ _ _ 1 (by simp [hmask]), hmask,
          Finset.softmax_apply, Finset.softmax_apply, Fin.sum_univ_two]
        simp only [attentionScore_def, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one, div_one,
          one_ne_zero, ↓reduceIte, mul_neg, mul_one]
        fin_cases c
        · simp; ring
        · simp
      change witnessEmbedOut Y 1 a + scaledDotProductAttention (causalMask 2) _ _ _ 1 a = _
      rw [ha1]
      fin_cases a <;> simp [witnessEmbedOut]
  rw [hsum]

private lemma witnessRolloutScalar_eq_sigmoid (w : ℝ) :
    witnessRolloutScalar w = Real.sigmoid ((witnessSeqTransformer w).eval Real.tanh 1 0
      (prefixTargetSeq 2 (autoregressivePrefix (witnessSeqTransformer w)
        Real.tanh 1 0 0 1 1 (by norm_num))) 1 0) := by
  rw [witnessRolloutScalar, autoregressiveRollout_def, autoregressivePrefix_succ]
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h1, Fin.snoc_last (n := 1), gumbelSoftmaxBit_eq_sigmoid]
  simp

private lemma unitNorm_zero_strictMono {u₁ u₂ : ℝ} (hu : u₁ < u₂) :
    u₁ / Real.sqrt (u₁ ^ 2 + 1) < u₂ / Real.sqrt (u₂ ^ 2 + 1) := by
  have hs1 : 0 < Real.sqrt (u₁ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (u₂ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hs1 hs2]
  have hpos : ∀ a b : ℝ, 0 ≤ a → a < b →
      a * Real.sqrt (b ^ 2 + 1) < b * Real.sqrt (a ^ 2 + 1) := by
    intro a b ha hab
    have hsq1 : (a * Real.sqrt (b ^ 2 + 1)) ^ 2 = a ^ 2 * (b ^ 2 + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsq2 : (b * Real.sqrt (a ^ 2 + 1)) ^ 2 = b ^ 2 * (a ^ 2 + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hlt_sq : (a * Real.sqrt (b ^ 2 + 1)) ^ 2 < (b * Real.sqrt (a ^ 2 + 1)) ^ 2 := by
      rw [hsq1, hsq2]; nlinarith
    nlinarith [mul_nonneg ha (Real.sqrt_nonneg (b ^ 2 + 1)),
      mul_nonneg (ha.trans hab.le) (Real.sqrt_nonneg (a ^ 2 + 1))]
  rcases lt_trichotomy u₁ 0 with h1neg | rfl | h1pos
  · rcases le_or_gt 0 u₂ with h2nonneg | h2neg
    · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos h1neg hs2) (mul_nonneg h2nonneg hs1.le)
    · have h := hpos (-u₂) (-u₁) (by linarith) (by linarith)
      have hsq1 : (-u₁) ^ 2 + 1 = u₁ ^ 2 + 1 := by ring
      have hsq2 : (-u₂) ^ 2 + 1 = u₂ ^ 2 + 1 := by ring
      rw [hsq1, hsq2] at h; linarith
  · simpa using mul_pos hu hs1
  · exact hpos u₁ u₂ h1pos.le hu

private lemma sigmoid_strictMono {a b : ℝ} (hab : a < b) : Real.sigmoid a < Real.sigmoid b := by
  rw [Real.sigmoid_def, Real.sigmoid_def]
  have hd1 : 0 < 1 + Real.exp (-a) := by positivity
  have hd2 : 0 < 1 + Real.exp (-b) := by positivity
  rw [inv_lt_inv₀ hd1 hd2]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]

private lemma witnessRolloutScalar_eval (w : ℝ) :
    let d := (Real.exp (-w) - Real.exp w) / (Real.exp (-w) + Real.exp w)
    let u₁ := (d + 1) / 2
    let u₂ := u₁ / Real.sqrt (u₁ ^ 2 + 1)
    let u₃ := u₂ / Real.sqrt (u₂ ^ 2 + 1)
    let u₄ := u₃ / Real.sqrt (u₃ ^ 2 + 1)
    witnessRolloutScalar w = Real.sigmoid u₄ := by
  intro d u₁ u₂ u₃ u₄
  have hy1 : prefixTargetSeq 2 (autoregressivePrefix (witnessSeqTransformer w)
      Real.tanh 1 0 0 1 1 (by norm_num)) 1 0 = 0 := by
    simp [prefixTargetSeq_def]
  have hnorm : ∀ a : ℝ, witnessUnitNorm.eval 1 ![a, -1] =
      ![(a + 1) / 2 / Real.sqrt (((a + 1) / 2) ^ 2 + 1),
        -((a + 1) / 2 / Real.sqrt (((a + 1) / 2) ^ 2 + 1))] := by
    intro a; ext c
    simp only [witnessUnitNorm, LayerNormAffine.eval_apply, layerNorm_apply, coordMean_def,
      coordVar_def, Fin.sum_univ_two, Pi.zero_apply, add_zero, Nat.cast_ofNat]
    have hmean : (![a, -1] 0 + ![a, -1] 1) / 2 = (a + -1) / 2 := rfl
    have hvar : ((![a, -1] 0 - (a + -1) / 2) ^ 2 + (![a, -1] 1 - (a + -1) / 2) ^ 2) / 2 + 1 =
        ((a + 1) / 2) ^ 2 + 1 := by
      change ((a - (a + -1) / 2) ^ 2 + (-1 - (a + -1) / 2) ^ 2) / 2 + 1 = _; ring
    fin_cases c
    · change (1 : Fin 2 → ℝ) 0 * ((a - (![a, -1] 0 + ![a, -1] 1) / 2) /
          Real.sqrt (((![a, -1] 0 - (![a, -1] 0 + ![a, -1] 1) / 2) ^ 2 +
            (![a, -1] 1 - (![a, -1] 0 + ![a, -1] 1) / 2) ^ 2) / 2 + 1)) = _
      rw [hmean, hvar]
      have hnum : a - (a + -1) / 2 = (a + 1) / 2 := by ring
      rw [hnum]; simp
    · change (1 : Fin 2 → ℝ) 1 * ((-1 - (![a, -1] 0 + ![a, -1] 1) / 2) /
          Real.sqrt (((![a, -1] 0 - (![a, -1] 0 + ![a, -1] 1) / 2) ^ 2 +
            (![a, -1] 1 - (![a, -1] 0 + ![a, -1] 1) / 2) ^ 2) / 2 + 1)) = _
      rw [hmean, hvar]
      have hnum : -1 - (a + -1) / 2 = -((a + 1) / 2) := by ring
      rw [hnum, neg_div]; simp
  have hnorm2 : ∀ b : ℝ, witnessUnitNorm.eval 1 ![b, -b] =
      ![b / Real.sqrt (b ^ 2 + 1), -(b / Real.sqrt (b ^ 2 + 1))] := by
    intro b; ext c
    simp only [witnessUnitNorm, LayerNormAffine.eval_apply, layerNorm_apply, coordMean_def,
      coordVar_def, Fin.sum_univ_two, Pi.zero_apply, add_zero, Nat.cast_ofNat]
    have hmean : (![b, -b] 0 + ![b, -b] 1) / 2 = 0 := by
      change (b + -b) / 2 = 0; ring
    have hvar : ((![b, -b] 0 - 0) ^ 2 + (![b, -b] 1 - 0) ^ 2) / 2 + 1 = b ^ 2 + 1 := by
      change ((b - 0) ^ 2 + (-b - 0) ^ 2) / 2 + 1 = b ^ 2 + 1; ring
    fin_cases c
    · change (1 : Fin 2 → ℝ) 0 * ((b - (![b, -b] 0 + ![b, -b] 1) / 2) /
          Real.sqrt (((![b, -b] 0 - (![b, -b] 0 + ![b, -b] 1) / 2) ^ 2 +
            (![b, -b] 1 - (![b, -b] 0 + ![b, -b] 1) / 2) ^ 2) / 2 + 1)) = _
      rw [hmean, hvar]; simp
    · change (1 : Fin 2 → ℝ) 1 * ((-b - (![b, -b] 0 + ![b, -b] 1) / 2) /
          Real.sqrt (((![b, -b] 0 - (![b, -b] 0 + ![b, -b] 1) / 2) ^ 2 +
            (![b, -b] 1 - (![b, -b] 0 + ![b, -b] 1) / 2) ^ 2) / 2 + 1)) = _
      rw [hmean, hvar]; simp [neg_div]
  have hlogit :
      (witnessSeqTransformer w).eval Real.tanh 1 0
        (prefixTargetSeq 2 (autoregressivePrefix (witnessSeqTransformer w)
          Real.tanh 1 0 0 1 1 (by norm_num))) 1 0 = u₄ := by
    rw [witness_seqTransformer_eval_formula w _ 1]
    simp only [one_ne_zero, ↓reduceIte, hy1, zero_add]
    rw [hnorm d]
    have hs1 : ![(d + 1) / 2 / Real.sqrt (((d + 1) / 2) ^ 2 + 1),
        -((d + 1) / 2 / Real.sqrt (((d + 1) / 2) ^ 2 + 1))] = ![u₂, -u₂] := rfl
    rw [hs1, hnorm2 u₂]
    have hs2 : ![u₂ / Real.sqrt (u₂ ^ 2 + 1), -(u₂ / Real.sqrt (u₂ ^ 2 + 1))] =
        ![u₃, -u₃] := rfl
    rw [hs2, hnorm2 u₃]
    rfl
  rw [witnessRolloutScalar_eq_sigmoid, hlogit]

private lemma witnessRolloutScalar_one_lt_zero :
    witnessRolloutScalar 1 < witnessRolloutScalar 0 := by
  rw [witnessRolloutScalar_eval 1, witnessRolloutScalar_eval 0]
  refine sigmoid_strictMono
    (unitNorm_zero_strictMono (unitNorm_zero_strictMono (unitNorm_zero_strictMono ?_)))
  have hd0 : (Real.exp (-0) - Real.exp 0) / (Real.exp (-0) + Real.exp 0) = 0 := by simp
  have hd1 : (Real.exp (-1) - Real.exp 1) / (Real.exp (-1) + Real.exp 1) < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  linarith

private lemma seqTransformerOfQKMatRest_pack_congr
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc₁ L_enc₂ L_dec₁ L_dec₂ : ℕ}
    (h1 : L_enc₁ = L_enc₂) (h2 : L_dec₁ = L_dec₂)
    {l₁ : Fin L_dec₁} {l₂ : Fin L_dec₂} (hl : l₁.1 = l₂.1) (headIdx : Fin h)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (qkMatDim d_model d_k))} (hu : u₁ = u₂)
    {v₁ v₂ : EuclideanSpace ℝ (Fin (qkMatDim d_model d_k))} (hv : v₁ = v₂)
    {w₁ : EuclideanSpace ℝ (Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
      L_enc₁ L_dec₁ l₁ headIdx))}
    {w₂ : EuclideanSpace ℝ (Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
      L_enc₂ L_dec₂ l₂ headIdx))}
    (hw : HEq w₁ w₂) :
    seqTransformerOfQKMatRest L_enc₁ L_dec₁ l₁ headIdx (packQKRestParams u₁ v₁ w₁) =
      seqTransformerOfQKMatRest L_enc₂ L_dec₂ l₂ headIdx (packQKRestParams u₂ v₂ w₂) := by
  subst h1 h2 hu hv
  obtain rfl : l₁ = l₂ := Fin.ext hl
  obtain rfl : w₁ = w₂ := eq_of_heq hw
  rfl

/-- **Concrete Non-Degenerate `SequenceTransformer` Witness**:
`witnessSeqTransformer t₀` (with `n = 2`, `d_model = 2`, `d_k = 1`, bias-free query and key
projections `wq.bias = 0`, `wk.bias = 0`) inhabits all hypotheses of Universal Theorem 3
(`path_dependent_induced_geometry_of_zeroBias`), including the attention non-degeneracy
condition $J_Q \neq 0$ for the canonical matrix
parameterization `seqTransformerMatParamRollout`. -/
theorem exists_nontrivial_sequenceTransformer_path_dependent_witness :
    ∃ (t₀ : ℝ),
      let T := witnessSeqTransformer t₀
      let layer0 : Fin T.decoder.length := ⟨0, by simp [T, witnessSeqTransformer]⟩
      let rollout := seqTransformerMatParamRollout (d_model := 2) (h := 1) (d_k := 1)
        (d_v := 2) (d_ff := 1) T.encoder.length T.decoder.length layer0 0 Real.tanh 1 0 0 1
      let M_Q := extractSeqTransformerQMat T layer0 0
      let M_K := extractSeqTransformerKMat T layer0 0
      let θ_rest := extractSeqTransformerRest T layer0 0
      ((T.decoder[layer0.1]'layer0.2).selfAttn.heads 0).wq.bias = 0 ∧
      ((T.decoder[layer0.1]'layer0.2).selfAttn.heads 0).wk.bias = 0 ∧
      rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u M_K θ_rest)) M_Q ≠ 0 := by
  have hdiff_s : Differentiable ℝ witnessRolloutScalar :=
    contDiff_witnessRolloutScalar.differentiable one_ne_zero
  obtain ⟨t₀, _, hderiv_t₀⟩ := exists_deriv_eq_slope witnessRolloutScalar zero_lt_one
    hdiff_s.continuous.continuousOn hdiff_s.differentiableOn
  have hderiv_ne : deriv witnessRolloutScalar t₀ ≠ 0 := by
    rw [hderiv_t₀, sub_zero, div_one]
    exact sub_ne_zero.mpr witnessRolloutScalar_one_lt_zero.ne
  let T := witnessSeqTransformer t₀
  let layer0 : Fin T.decoder.length := ⟨0, by simp [T, witnessSeqTransformer]⟩
  let rollout := seqTransformerMatParamRollout (d_in := 1) (d_model := 2) (h := 1) (d_k := 1)
    (d_v := 2) (d_ff := 1) (nSrc := 1) (n := 2) T.encoder.length T.decoder.length layer0 0
    Real.tanh 1 0 0 1
  let M_Q := extractSeqTransformerQMat T layer0 0
  let M_K := extractSeqTransformerKMat T layer0 0
  let θ_rest := extractSeqTransformerRest T layer0 0
  have hJQ_ne :
      rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u M_K θ_rest)) M_Q ≠ 0 := by
    intro hJQ0
    have hMK : M_K = witnessMK := witnessKMat_eq t₀
    have hR : θ_rest = witnessRest := witnessRest_eq t₀
    let φ : EuclideanSpace ℝ (Fin (qkMatDim 2 1)) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ rollout (packQKRestParams u M_K θ_rest)
    have hφ_diff : DifferentiableAt ℝ φ M_Q := by
      have hroll : ContDiff ℝ 1 rollout :=
        contDiff_seqTransformerMatParamRollout (d_in := 1) (d_model := 2) (h := 1) (d_k := 1)
          (d_v := 2) (d_ff := 1) (nSrc := 1) (n := 2) T.encoder.length T.decoder.length
          layer0 0 contDiff_tanh zero_lt_one 0 0 1
      have hlin : ContDiff ℝ 1
          (fun u : EuclideanSpace ℝ (Fin (qkMatDim 2 1)) ↦
            packQKRestParams (0 : EuclideanSpace ℝ (Fin (qkMatDim 2 1))) M_K θ_rest +
              inlQCLM (qkMatDim 2 1) (qkMatDim 2 1)
                (seqRestDim 1 1 2 1 1 2 1 1 2 T.encoder.length T.decoder.length layer0 0) u) :=
        contDiff_const.add (inlQCLM _ _ _).contDiff
      have heq : φ = fun u ↦ rollout
          (packQKRestParams (0 : EuclideanSpace ℝ (Fin (qkMatDim 2 1))) M_K θ_rest +
            inlQCLM (qkMatDim 2 1) (qkMatDim 2 1)
              (seqRestDim 1 1 2 1 1 2 1 1 2 T.encoder.length T.decoder.length layer0 0) u) := by
        ext u i
        change (rollout (packQKRestParams u M_K θ_rest)).ofLp i = _
        rw [packQKRestParams_left_eq_add u M_K θ_rest]
      rw [heq]
      exact (hroll.comp hlin).differentiable one_ne_zero M_Q
    have hto : HasDerivAt witnessToMatQ (witnessToMatQ 1) t₀ := by
      have heq : witnessToMatQ = fun w : ℝ ↦ w • witnessToMatQ 1 := funext witnessToMatQ_eq_smul
      rw [heq]
      simpa using (hasDerivAt_id t₀).smul_const (witnessToMatQ 1)
    have hline : (fun w : ℝ ↦ (φ (witnessToMatQ w)).ofLp 1) = witnessRolloutScalar := by
      ext w
      change (rollout (packQKRestParams (witnessToMatQ w) M_K θ_rest)).ofLp 1 = _
      dsimp only [rollout]
      rw [seqTransformerMatParamRollout_def, WithLp.ofLp_toLp]
      have hst : seqTransformerOfQKMatRest T.encoder.length T.decoder.length layer0 0
          (packQKRestParams (witnessToMatQ w) M_K θ_rest) = witnessSeqTransformer w := by
        refine (seqTransformerOfQKMatRest_pack_congr (rfl : T.encoder.length = 0)
          (rfl : T.decoder.length = 1) (rfl : layer0.1 = 0) 0 rfl hMK
          (heq_of_eq hR)).trans ?_
        exact witness_seqTransformer_extract_eq w
      rw [hst, witnessRolloutScalar]
    have hcomp_deriv : HasDerivAt (fun w : ℝ ↦ (φ (witnessToMatQ w)).ofLp 1)
        ((fderiv ℝ φ M_Q (witnessToMatQ 1)).ofLp 1) t₀ := by
      have h1 := hφ_diff.hasFDerivAt.comp_hasDerivAt t₀ hto
      let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
      have h2 := e.hasFDerivAt.comp_hasDerivAt t₀ h1
      let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
      exact p1.hasFDerivAt.comp_hasDerivAt t₀ h2
    rw [hline] at hcomp_deriv
    have hzero : (fderiv ℝ φ M_Q (witnessToMatQ 1)).ofLp 1 = 0 := by
      have hmul := rolloutJacobianMat_mulVec_of_hasFDerivAt hφ_diff.hasFDerivAt (witnessToMatQ 1)
      have h0 := congrFun hmul.symm 1
      rw [hJQ0, Matrix.zero_mulVec, Pi.zero_apply] at h0
      exact h0
    rw [hzero] at hcomp_deriv
    exact hderiv_ne hcomp_deriv.deriv
  exact ⟨t₀, rfl, rfl, hJQ_ne⟩

/-- **Universal Theorem 3 Instantiated on Concrete `SequenceTransformer` Witness**:
Specializing `path_dependent_induced_geometry_of_zeroBias` directly to the concrete witness from
`exists_nontrivial_sequenceTransformer_path_dependent_witness` yields a scaling `c > 0` (`c ≠ 1`),
exact round-trip recovery, identical rollout under `(c, c⁻¹)` QK-rescaling, strictly different
induced kernel `K_{θ^(c)} ≠ K_θ`, and a QKP objective `(Q_dist, w, C)` with strictly separated
Theorem 2 instantaneous velocities. -/
theorem exists_nontrivial_sequenceTransformer_theorem3_conclusion :
    ∃ (t₀ : ℝ),
      let T := witnessSeqTransformer t₀
      let layer0 : Fin T.decoder.length := ⟨0, by simp [T, witnessSeqTransformer]⟩
      let rollout := seqTransformerMatParamRollout (d_model := 2) (h := 1) (d_k := 1)
        (d_v := 2) (d_ff := 1) T.encoder.length T.decoder.length layer0 0 Real.tanh 1 0 0 1
      let M_Q := extractSeqTransformerQMat T layer0 0
      let M_K := extractSeqTransformerKMat T layer0 0
      let θ_rest := extractSeqTransformerRest T layer0 0
      seqTransformerOfQKMatRest T.encoder.length T.decoder.length layer0 0
          (packQKRestParams M_Q M_K θ_rest) = T ∧
      (∀ {c : ℝ}, 0 < c →
        (∀ Y : Fin 2 → Fin 1 → ℝ,
          (rescaleSequenceTransformerDecoderSelfAttn layer0.1 0 c T).eval
            Real.tanh 1 0 Y = T.eval Real.tanh 1 0 Y) ∧
        autoregressiveRollout (rescaleSequenceTransformerDecoderSelfAttn layer0.1 0 c T)
          Real.tanh 1 0 0 1 = autoregressiveRollout T Real.tanh 1 0 0 1) ∧
      ∃ (c : ℝ) (Q_dist : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) (C : ℝ) (g : Fin 2 → ℝ),
        let θ := packQKRestParams M_Q M_K θ_rest
        let θc := rescaleQKRestParams c M_Q M_K θ_rest
        0 < c ∧ c ≠ 1 ∧ (∀ i, 0 < w i) ∧ 0 < C ∧
        rollout θc = rollout θ ∧
        inducedKernelMat (rolloutJacobianMat rollout θc) ≠
          inducedKernelMat (rolloutJacobianMat rollout θ) ∧
        (∀ lam : ℝ,
          HasGradientAt
            (fun y : EuclideanSpace ℝ (Fin 2) ↦
              penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) lam y.ofLp)
            (WithLp.toLp 2 g) (rollout θ)) ∧
        inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g ≠
          inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g := by
  obtain ⟨t₀, hwq, hwk, hJQ⟩ := exists_nontrivial_sequenceTransformer_path_dependent_witness
  have hthm := path_dependent_induced_geometry_of_zeroBias (hn := by norm_num)
    (witnessSeqTransformer t₀) ⟨0, by simp [witnessSeqTransformer]⟩ 0 hwq hwk
    contDiff_tanh zero_lt_one 0 0 1 (Or.inl hJQ)
  rcases hthm with ⟨hrec, hsameAll, c, hcpos, hcne, hsame, hKne,
    Q_dist, w, C, g, γ₁, γ₂, grad₁, grad₂, hw, hC, _, _, _, _, _, _, hgrad, _, _, hvel⟩
  exact ⟨t₀, hrec, hsameAll, c, Q_dist, w, C, g,
    hcpos, hcne, hw, hC, hsame, hKne, hgrad, hvel⟩

end ConcreteWitness

end Papers.arxiv_2610_02528
