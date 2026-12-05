module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.ResolventStochasticMoment
import PaperLib.Analysis.Matrix.Wirtinger
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stochastic Resolvent Bound: Gaussian Integration by Parts Decomposition

Gaussian integration by parts covariance decomposition for Theorem 1 (`appendix-de-proof.tex`,
eqs. (24)–(52) of Hongru Li et al., *Task-Oriented Precoding for Edge Inference over Large-Scale
MIMO Systems*, `arXiv:2607.17877v1`), formalized with standard Lean axioms.

## Main declarations

1. **Resolvent inversion and Wirtinger helpers**: `one_add_sum_mul_neg_smul_thetaReceive`,
   `one_add_sum_mul_neg_smul_thetaTransmit`, `ofReal_stochG`, `ofReal_stochGTilde`,
   `integral_resolvent_mul_factor_conjTranspose_entry`.
2. **Gaussian integration by parts decomposition** (`appendix-de-proof.tex` eqs. (49)–(52)):
   `stoch_trace_sub_psi_eq_sum_cov`.

## Source correspondence

* `rmt_mcr_appendices/appendix-de-proof.tex`: eqs. (24)–(52).
* `rmt_mcr_chapters/04-deterministic-equivalent.tex`:
  Theorem `\ref{thm: convergence resolvent}` (stochastic IBP decomposition).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instStochBoundMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-- Inversion identity `(1 + ∑ k, δtilde k • Ω k) * ((-z) • thetaReceive Ω z δtilde) = 1`. -/
theorem one_add_sum_mul_neg_smul_thetaReceive {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δtilde : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde k) :
    ((1 : Matrix ι ι ℂ) + ∑ k : Fin K, (δtilde k : ℂ) • Ω k) *
      ((-z : ℂ) • thetaReceive Ω z δtilde) = 1 := by
  have hS : (1 + ∑ k : Fin K, (δtilde k : ℂ) • Ω k).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun k _ ↦
      (hΩ k).smul (Complex.nonneg_iff.mpr ⟨hδ k, rfl⟩))
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [thetaReceive_def, smul_smul, show (-z : ℂ) * ((-z⁻¹ : ℝ) : ℂ) = 1 by
    rw [Complex.ofReal_neg, Complex.ofReal_inv, neg_mul_neg,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne)], one_smul]
  exact Matrix.mul_nonsing_inv _ hu

/-- Inversion identity `(1 + ∑ k, δ k • Ωtilde k) * ((-z) • thetaTransmit Ωtilde z δ) = 1`. -/
theorem one_add_sum_mul_neg_smul_thetaTransmit {K : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Ωtilde : Fin K → Matrix ι ι ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    ((1 : Matrix ι ι ℂ) + ∑ k : Fin K, (δ k : ℂ) • Ωtilde k) *
      ((-z : ℂ) • thetaTransmit Ωtilde z δ) = 1 := by
  have h : thetaTransmit Ωtilde z δ = thetaReceive Ωtilde z δ := by
    rw [thetaTransmit_def, thetaReceive_def]
  rw [h]
  exact one_add_sum_mul_neg_smul_thetaReceive hΩt hz hδ

private lemma conjWirtingerDeriv_comp_clm' {E W₁ W₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    (T : W₁ →L[ℂ] W₂) {f : E → W₁} {X : E} (hf : DifferentiableAt ℝ f X) (H : E) :
    TauCeti.conjWirtingerDeriv (fun Y ↦ T (f Y)) X H =
      T (TauCeti.conjWirtingerDeriv f X H) := by
  have hfd : HasFDerivAt (fun Y ↦ T (f Y)) ((T.restrictScalars ℝ).comp (fderiv ℝ f X)) X :=
    (T.restrictScalars ℝ).hasFDerivAt.comp X hf.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
  simp [map_add, map_smul]

private lemma conjWirtingerDeriv_mul_complex' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {X : E} (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X)
    (H : E) :
    TauCeti.conjWirtingerDeriv (fun Y ↦ f Y * g Y) X H =
      f X * TauCeti.conjWirtingerDeriv g X H +
        TauCeti.conjWirtingerDeriv f X H * g X := by
  have hfd : HasFDerivAt (fun Y ↦ f Y * g Y) _ X := hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma ofReal_stochG {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) {z : ℝ} (hz : z < 0) (k : Fin K)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    (stochG A Atilde z k X : ℂ) =
      ((M k : ℝ)⁻¹ : ℂ) *
        (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace := by
  have hS : (A k * (A k)ᴴ).IsHermitian :=
    (Matrix.posSemidef_self_mul_conjTranspose (A k)).isHermitian
  have hT : (resolventMat (sumFactorMatrix A X Atilde) z).IsHermitian :=
    (resolventMat_posDef _ hz).isHermitian
  have him : (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.im = 0 := by
    have hconj : star (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace =
        (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hT.eq, hS.eq,
        Matrix.trace_mul_comm]
    have hi := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  rw [stochG_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  exact Complex.ext rfl him.symm

private lemma ofReal_stochGTilde {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k : Fin K) :
    (stochGTilde A Atilde z k : ℂ) =
      ((M k : ℝ)⁻¹ : ℂ) * ((Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z).trace := by
  have hS : ((Atilde k)ᴴ * Atilde k).IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self (Atilde k)).isHermitian
  have hT : (stochPsiTilde A Atilde z).IsHermitian :=
    (stochPsiTilde_posDef A Atilde hz).isHermitian
  have him : ((Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z).trace.im = 0 := by
    have hconj : star ((Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z).trace =
        ((Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hT.eq, hS.eq,
        Matrix.trace_mul_comm]
    have hi := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  rw [stochGTilde_def, Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  exact Complex.ext rfl him.symm

private lemma mul_single_one_mul_apply {α β γ δ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (U : Matrix α β ℂ) (m : β) (t : γ) (W : Matrix γ δ ℂ) (a : α) (b : δ) :
    (U * Matrix.single m t (1 : ℂ) * W) a b = U a m * W t b := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro y _ hym; simp [hym.symm]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  · intro x _ hxt
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ ↦ ?_) _
    simp [hxt.symm]
  · intro ht; exact (ht (Finset.mem_univ t)).elim

private lemma memLp_two_of_memLp_four_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun X ↦ f X * g X) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  exact hf.fun_mul hg

private lemma integral_resolvent_mul_factor_conjTranspose_entry {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (a b : ιr) (s' s : ιt) :
    let μ := stochGaussianMeasure L M
    let Z : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → Matrix ιr ιt ℂ :=
      fun X ↦ sumFactorMatrix A X Atilde
    let Q : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → Matrix ιr ιr ℂ :=
      fun X ↦ resolventMat (Z X) z
    ∫ X, (Q X * Z X) a s' * (Z X)ᴴ s b ∂μ =
      ∑ k : Fin K, (-(∫ X, (stochG A Atilde z k X : ℂ) *
          (Q X * Z X * ((Atilde k)ᴴ * Atilde k)) a s' * (Z X)ᴴ s b ∂μ) +
        ((M k : ℝ)⁻¹ : ℂ) * ((Atilde k)ᴴ * Atilde k) s s' *
          ∫ X, (Q X * (A k * (A k)ᴴ)) a b ∂μ) := by
  classical
  intro μ Z Q
  let Lz := sumFactorMatrixCLM A Atilde
  have heqZ : Z = Lz := funext fun X ↦ (sumFactorMatrixCLM_apply A Atilde X).symm
  have hQ_cd : ContDiff ℝ 1 Q := contDiff_resolventMat_sumFactorMatrix A Atilde hz
  have hQ_diff : Differentiable ℝ Q := hQ_cd.differentiable one_ne_zero
  have hZ_cd : ContDiff ℝ 1 Z := heqZ ▸ (Lz.restrictScalars ℝ).contDiff
  have hZ_diff : Differentiable ℝ Z := hZ_cd.differentiable one_ne_zero
  have hZh_diff : Differentiable ℝ (fun X ↦ (Z X)ᴴ) :=
    (Matrix.conjTransposeCLM ιr ιt).differentiable.comp hZ_diff
  have hQ_memInf : ∀ (B : ∀ k', Matrix ιr (Fin (L k')) ℂ) (k : Fin K) (r : ιr) (c : Fin (L k)),
      MemLp (fun X ↦ (Q X * B k) r c) ⊤ μ := fun B k r c ↦ by
    let T : Matrix ιr ιr ℂ →L[ℝ] Matrix ιr (Fin (L k)) ℂ := Matrix.mulRightCLM (B k)
    have hcont : Continuous fun X ↦ (Q X * B k) r c :=
      (continuous_apply c).comp ((continuous_apply r).comp (T.continuous.comp hQ_cd.continuous))
    refine MemLp.of_bound hcont.aestronglyMeasurable ((-z)⁻¹ * ‖B k‖)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    exact (Matrix.norm_apply_le_l2_opNorm (Q X * B k) r c).trans
      ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_resolventMat_le _ hz) (norm_nonneg _)))
  have hAQA_memInf : ∀ (k : Fin K) (t₁ t₂ : Fin (L k)),
      MemLp (fun X ↦ ((A k)ᴴ * Q X * A k) t₁ t₂) ⊤ μ := fun k t₁ t₂ ↦ by
    have hcont : Continuous fun X ↦ ((A k)ᴴ * Q X * A k) t₁ t₂ :=
      (continuous_apply t₂).comp ((continuous_apply t₁).comp
        ((Matrix.mulRightCLM (A k)).continuous.comp
          ((Matrix.mulLeftCLM (A k)ᴴ).continuous.comp hQ_cd.continuous)))
    refine MemLp.of_bound hcont.aestronglyMeasurable (‖A k‖ * (-z)⁻¹ * ‖A k‖)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    have hb := (Matrix.norm_apply_le_l2_opNorm ((A k)ᴴ * Q X * A k) t₁ t₂).trans
      (l2_opNorm_mul3 (A k)ᴴ (Q X) (A k))
    rw [Matrix.l2_opNorm_conjTranspose] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (l2_opNorm_resolventMat_le _ hz) (norm_nonneg _)) (norm_nonneg _))
  have hZ_mem : ∀ r c p (hp : p ≠ ∞), MemLp (fun X ↦ Z X r c) p μ :=
    fun r c p hp ↦ memLp_sumFactorMatrix_entry A Atilde r c p hp
  have hZh_mem : ∀ r c p (hp : p ≠ ∞), MemLp (fun X ↦ (Z X)ᴴ r c) p μ := fun r c p hp ↦ by
    exact (hZ_mem c r p hp).star
  have hQZ_memInf : ∀ r c, MemLp (fun X ↦ (Q X * Z X) r c) ⊤ μ := fun r c ↦ by
    have hcont : Continuous fun X ↦ (Q X * Z X) r c :=
      (continuous_apply c).comp ((continuous_apply r).comp
        (Matrix.isBoundedBilinearMap_matrix_mul.continuous.comp
          (hQ_cd.continuous.prodMk hZ_cd.continuous)))
    refine MemLp.of_bound hcont.aestronglyMeasurable (2 * Real.sqrt (-z))⁻¹
      (Filter.Eventually.of_forall fun X ↦ ?_)
    exact (Matrix.norm_apply_le_l2_opNorm (Q X * Z X) r c).trans
      (l2_opNorm_resolventMat_mul_le (Z X) hz)
  have hibp_single : ∀ (k : Fin K) (t : Fin (L k)) (m : Fin (M k)),
      ∫ X, X k t m * ((Q X * A k) a t * (Z X)ᴴ s b) ∂μ =
        -((M k : ℝ)⁻¹ : ℂ) * ∫ X,
            ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b) ∂μ +
          ((M k : ℝ)⁻¹ : ℂ) * ((Atilde k)ᴴ s m * (A k)ᴴ t b) *
            ∫ X, (Q X * A k) a t ∂μ := by
    intro k t m
    let f₁ : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → ℂ := fun X ↦ (Q X * A k) a t
    let f₂ : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → ℂ := fun X ↦ (Z X)ᴴ s b
    let f : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → ℂ := fun X ↦ f₁ X * f₂ X
    let T₁ : Matrix ιr ιr ℂ →L[ℂ] ℂ :=
      { toFun := fun W ↦ (W * A k) a t
        map_add' := fun W₁ W₂ ↦ by simp [Matrix.add_mul]
        map_smul' := fun c W ↦ by simp [Matrix.smul_mul]
        cont := (continuous_apply t).comp ((continuous_apply a).comp
          ((Matrix.mulRightCLM (A k)).continuous)) }
    let T₂ : Matrix ιt ιr ℂ →L[ℂ] ℂ :=
      { toFun := fun W ↦ W s b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply b).comp (continuous_apply s) }
    have hf₁_eq : f₁ = fun X ↦ T₁ (Q X) := rfl
    have hf₂_eq : f₂ = fun X ↦ T₂ ((Z X)ᴴ) := rfl
    have hf₁_diff : Differentiable ℝ f₁ := (T₁.restrictScalars ℝ).differentiable.comp hQ_diff
    have hf₂_diff : Differentiable ℝ f₂ := (T₂.restrictScalars ℝ).differentiable.comp hZh_diff
    have hf_diff : Differentiable ℝ f := hf₁_diff.mul hf₂_diff
    have hf₁_mem4 : MemLp f₁ 4 μ := (hQ_memInf A k a t).mono_exponent le_top
    have hf₂_mem4 : MemLp f₂ 4 μ := hZh_mem s b 4 (by simp)
    have hf_mem2 : MemLp f 2 μ := memLp_two_of_memLp_four_mul hf₁_mem4 hf₂_mem4
    have hx_mem2 : MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k t m) 2 μ := by
      dsimp only [μ]; rw [stochGaussianMeasure_def]
      exact memLp_apply_complexGaussianMatrixPi L M _ k t m 2 (by simp)
    have hzf : Integrable (fun X ↦ X k t m * f X) μ := hx_mem2.integrable_mul hf_mem2
    have hfderiv_mem : ∀ H : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ,
        Integrable (fun X ↦ fderiv ℝ f X H) μ := fun H ↦ by
      have hQ_fderiv : ∀ X, fderiv ℝ Q X H =
          -(Q X * (Z H * (Z X)ᴴ + Z X * (Z H)ᴴ) * Q X) := fun X ↦ by
        let Mfun : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → Matrix ιr ιr ℂ :=
          fun Y ↦ ((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Z Y * (Z Y)ᴴ
        have hZfd : HasFDerivAt Z (Lz.restrictScalars ℝ) X := by
          rw [heqZ]; exact (Lz.restrictScalars ℝ).hasFDerivAt
        have hZhfd : HasFDerivAt (fun Y ↦ (Z Y)ᴴ)
            ((Matrix.conjTransposeCLM ιr ιt).comp (Lz.restrictScalars ℝ)) X :=
          (Matrix.conjTransposeCLM ιr ιt).hasFDerivAt.comp X hZfd
        have hZZh : HasFDerivAt (fun Y ↦ Z Y * (Z Y)ᴴ) _ X := hZfd.matrix_mul hZhfd
        have hMfd : HasFDerivAt Mfun _ X := (hasFDerivAt_const _ X).add hZZh
        have hinv := hMfd.matrix_inv (posDef_neg_smul_add_mul_conjTranspose (Z X) hz).isUnit
        have hQeq : Q = fun Y ↦ (Mfun Y)⁻¹ := funext fun Y ↦ resolventMat_def (Z Y) z
        rw [hQeq, hinv.fderiv]
        have hZlin : (Lz.restrictScalars ℝ) H = Z H := (congrFun heqZ H).symm
        have hZhlin : ((Matrix.conjTransposeCLM ιr ιt).comp (Lz.restrictScalars ℝ)) H =
            (Z H)ᴴ := by
          simp [hZlin]
        simp only [ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.mulLeftRight_apply, add_apply, zero_add,
          Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply, hZlin, hZhlin, Mfun]
        congr 1
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
      have hf1_deriv_mem : MemLp (fun X ↦ fderiv ℝ f₁ X H) 2 μ := by
        have hfd1 : ∀ X, fderiv ℝ f₁ X H = T₁ (fderiv ℝ Q X H) := fun X ↦
          congrArg (fun φ : _ →L[ℝ] ℂ ↦ φ H)
            ((T₁.restrictScalars ℝ).hasFDerivAt.comp X (hQ_diff X).hasFDerivAt).fderiv
        have hcont_f1 : Continuous (fun X ↦ fderiv ℝ f₁ X H) := by
          simp_rw [hfd1]
          exact T₁.continuous.comp
            ((hQ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        let C₁ : ℝ := 2 * (-z)⁻¹ * (2 * Real.sqrt (-z))⁻¹ * ‖Z H‖ * ‖A k‖
        refine (MemLp.of_bound hcont_f1.aestronglyMeasurable C₁
          (Filter.Eventually.of_forall fun X ↦ ?_)).mono_exponent le_top
        rw [hfd1 X, hQ_fderiv X]
        have hterm1 : ‖Q X * (Z H * (Z X)ᴴ) * Q X‖ ≤
            (-z)⁻¹ * ‖Z H‖ * (2 * Real.sqrt (-z))⁻¹ := by
          have hZQ : ‖(Z X)ᴴ * Q X‖ ≤ (2 * Real.sqrt (-z))⁻¹ := by
            have hQh : (Q X)ᴴ = Q X := (resolventMat_posDef (Z X) hz).isHermitian.eq
            rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, hQh,
              Matrix.conjTranspose_conjTranspose]
            exact l2_opNorm_resolventMat_mul_le (Z X) hz
          calc ‖Q X * (Z H * (Z X)ᴴ) * Q X‖
              = ‖Q X * (Z H * ((Z X)ᴴ * Q X))‖ := by simp only [Matrix.mul_assoc]
            _ ≤ ‖Q X‖ * ‖Z H * ((Z X)ᴴ * Q X)‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ ‖Q X‖ * (‖Z H‖ * ‖(Z X)ᴴ * Q X‖) :=
                mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
            _ ≤ (-z)⁻¹ * (‖Z H‖ * (2 * Real.sqrt (-z))⁻¹) :=
                mul_le_mul (l2_opNorm_resolventMat_le _ hz)
                  (mul_le_mul_of_nonneg_left hZQ (norm_nonneg _))
                  (by positivity) (inv_nonneg.mpr (neg_pos.mpr hz).le)
            _ = (-z)⁻¹ * ‖Z H‖ * (2 * Real.sqrt (-z))⁻¹ := by ring
        have hterm2 : ‖Q X * (Z X * (Z H)ᴴ) * Q X‖ ≤
            (2 * Real.sqrt (-z))⁻¹ * ‖Z H‖ * (-z)⁻¹ := by
          calc ‖Q X * (Z X * (Z H)ᴴ) * Q X‖
              = ‖(Q X * Z X) * ((Z H)ᴴ * Q X)‖ := by simp only [Matrix.mul_assoc]
            _ ≤ ‖Q X * Z X‖ * ‖(Z H)ᴴ * Q X‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ ‖Q X * Z X‖ * (‖(Z H)ᴴ‖ * ‖Q X‖) :=
                mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
            _ ≤ (2 * Real.sqrt (-z))⁻¹ * (‖Z H‖ * (-z)⁻¹) := by
                rw [Matrix.l2_opNorm_conjTranspose]
                exact mul_le_mul (l2_opNorm_resolventMat_mul_le (Z X) hz)
                  (mul_le_mul_of_nonneg_left (l2_opNorm_resolventMat_le _ hz) (norm_nonneg _))
                  (by positivity) (by positivity)
            _ = (2 * Real.sqrt (-z))⁻¹ * ‖Z H‖ * (-z)⁻¹ := by ring
        have hmat : ‖-(Q X * (Z H * (Z X)ᴴ + Z X * (Z H)ᴴ) * Q X)‖ ≤
            2 * (-z)⁻¹ * (2 * Real.sqrt (-z))⁻¹ * ‖Z H‖ := by
          rw [norm_neg, Matrix.mul_add, Matrix.add_mul]
          refine (norm_add_le _ _).trans ?_
          linarith [hterm1, hterm2]
        have hent : ‖T₁ (-(Q X * (Z H * (Z X)ᴴ + Z X * (Z H)ᴴ) * Q X))‖ ≤
            ‖(-(Q X * (Z H * (Z X)ᴴ + Z X * (Z H)ᴴ) * Q X) * A k)‖ := by
          change ‖(-(Q X * (Z H * (Z X)ᴴ + Z X * (Z H)ᴴ) * Q X) * A k) a t‖ ≤ _
          exact Matrix.norm_apply_le_l2_opNorm _ a t
        exact hent.trans ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right hmat (norm_nonneg _)))
      have hf2_deriv_mem : MemLp (fun X ↦ fderiv ℝ f₂ X H) 2 μ := by
        let L₂ : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) →L[ℝ] ℂ :=
          (T₂.restrictScalars ℝ).comp ((Matrix.conjTransposeCLM ιr ιt).comp (Lz.restrictScalars ℝ))
        have hL₂ : f₂ = L₂ := funext fun X ↦ by
          dsimp only [f₂, T₂, L₂]; rw [heqZ]; rfl
        have hfd2 : ∀ X, fderiv ℝ f₂ X H = L₂ H := fun X ↦ by
          rw [hL₂, L₂.hasFDerivAt.fderiv]
        simp_rw [hfd2]
        exact memLp_const _
      have hfd : ∀ X, fderiv ℝ f X H =
          f₁ X * fderiv ℝ f₂ X H + f₂ X * fderiv ℝ f₁ X H := fun X ↦ by
        have hm := ((hf₁_diff X).hasFDerivAt.mul (hf₂_diff X).hasFDerivAt).fderiv
        have hmH := congrArg (fun φ : _ →L[ℝ] ℂ ↦ φ H) hm
        have hf_mul : f = f₁ * f₂ := rfl
        rw [hf_mul]
        simpa [add_apply, smul_apply, smul_eq_mul] using hmH
      simp_rw [hfd]
      have hf1_mem2 : MemLp f₁ 2 μ := hf₁_mem4.mono_exponent (by norm_num)
      have hf2_mem2 : MemLp f₂ 2 μ := hf₂_mem4.mono_exponent (by norm_num)
      exact (hf1_mem2.integrable_mul hf2_deriv_mem).add (hf2_mem2.integrable_mul hf1_deriv_mem)
    let v : Fin K → ℝ≥0 := fun k' ↦ ⟨(M k' : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
    have hibp := integral_mul_eq_mul_integral_conjWirtingerDeriv_complexGaussianMatrixPi L M v
      hf_diff k t m (by rwa [← stochGaussianMeasure_def])
      (by rw [← stochGaussianMeasure_def]; exact hfderiv_mem (Pi.single k (Matrix.single t m 1)))
      (by
        rw [← stochGaussianMeasure_def]
        exact hfderiv_mem (Complex.I • Pi.single k (Matrix.single t m 1)))
    rw [← stochGaussianMeasure_def] at hibp
    have hv_eq : ((v k : ℝ) : ℂ) = ((M k : ℝ)⁻¹ : ℂ) := by
      dsimp only [v]; exact Complex.ofReal_inv _
    have hcw : ∀ X, TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single t m 1)) =
        -((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b) +
          ((Atilde k)ᴴ s m * (A k)ᴴ t b) * (Q X * A k) a t := fun X ↦ by
      dsimp only [f]
      rw [conjWirtingerDeriv_mul_complex' (hf₁_diff X) (hf₂_diff X),
        hf₁_eq, conjWirtingerDeriv_comp_clm' T₁ (hQ_diff X),
        conjWirtingerDeriv_resolventMat_single A Atilde hz,
        hf₂_eq, conjWirtingerDeriv_comp_clm' T₂ (hZh_diff X),
        conjWirtingerDeriv_conjTranspose_sumFactorMatrix_single]
      have h1 : T₁ (-(Q X * Z X * ((Atilde k)ᴴ * Matrix.single m t (1 : ℂ) * (A k)ᴴ) * Q X)) =
          -((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t) := by
        change (-(Q X * Z X * ((Atilde k)ᴴ * Matrix.single m t (1 : ℂ) * (A k)ᴴ) * Q X) *
          A k) a t = _
        rw [Matrix.neg_mul, Matrix.neg_apply]
        congr 1
        have hassoc : Q X * Z X * ((Atilde k)ᴴ * Matrix.single m t (1 : ℂ) * (A k)ᴴ) * Q X *
            A k = (Q X * Z X * (Atilde k)ᴴ) * Matrix.single m t (1 : ℂ) *
            ((A k)ᴴ * Q X * A k) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, mul_single_one_mul_apply]
      have h2 : T₂ ((Atilde k)ᴴ * Matrix.single m t (1 : ℂ) * (A k)ᴴ) =
          (Atilde k)ᴴ s m * (A k)ᴴ t b := by
        change ((Atilde k)ᴴ * Matrix.single m t (1 : ℂ) * (A k)ᴴ) s b = _
        exact mul_single_one_mul_apply _ m t _ s b
      rw [h1, h2]
      change (Q X * A k) a t * ((Atilde k)ᴴ s m * (A k)ᴴ t b) +
          (-((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t)) * (Z X)ᴴ s b = _
      ring
    have hQZAt_mem : MemLp (fun X ↦ (Q X * Z X * (Atilde k)ᴴ) a m) 4 μ := by
      have hfun : (fun X ↦ (Q X * Z X * (Atilde k)ᴴ) a m) =
          fun X ↦ ∑ w : ιt, (Q X * Z X) a w * (Atilde k)ᴴ w m := by
        funext X; rw [Matrix.mul_apply]
      rw [hfun]
      exact (memLp_finset_sum_fun Finset.univ fun w _ ↦
        (hQZ_memInf a w).mul_const _).mono_exponent le_top
    have hAQA_mem : MemLp (fun X ↦ ((A k)ᴴ * Q X * A k) t t) 4 μ :=
      (hAQA_memInf k t t).mono_exponent le_top
    have hprod1_mem2 : MemLp (fun X ↦ (Q X * Z X * (Atilde k)ᴴ) a m *
        ((A k)ᴴ * Q X * A k) t t) 2 μ :=
      memLp_two_of_memLp_four_mul hQZAt_mem hAQA_mem
    have hint_t1 : Integrable (fun X ↦
        -((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b)) μ :=
      (hprod1_mem2.integrable_mul (hZh_mem s b 2 (by simp))).neg
    have hint_t2 : Integrable (fun X ↦
        ((Atilde k)ᴴ s m * (A k)ᴴ t b) * (Q X * A k) a t) μ :=
      ((hQ_memInf A k a t).integrable le_top).const_mul _
    rw [hibp, hv_eq, integral_congr_ae (Filter.Eventually.of_forall hcw),
      integral_add hint_t1 hint_t2, integral_neg, integral_const_mul, mul_add, mul_neg,
      ← mul_assoc]
    ring
  have hZ_sum : ∀ X, (Q X * Z X) a s' * (Z X)ᴴ s b =
      ∑ k : Fin K, ∑ t : Fin (L k), ∑ m : Fin (M k),
        Atilde k m s' * (X k t m * ((Q X * A k) a t * (Z X)ᴴ s b)) := fun X ↦ by
    have hQZ_eq : (Q X * Z X) a s' = ∑ k : Fin K, ((Q X * A k) * X k * Atilde k) a s' := by
      simp only [Z, sumFactorMatrix_def, Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.mul_assoc]
    rw [hQZ_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hint_tm : ∀ (k : Fin K) (t : Fin (L k)) (m : Fin (M k)),
      Integrable (fun X ↦ Atilde k m s' * (X k t m * ((Q X * A k) a t * (Z X)ᴴ s b))) μ := by
    intro k t m
    have hx : MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k t m) 4 μ := by
      dsimp only [μ]; rw [stochGaussianMeasure_def]
      exact memLp_apply_complexGaussianMatrixPi L M _ k t m 4 (by simp)
    have hq : MemLp (fun X ↦ (Q X * A k) a t) 4 μ :=
      (hQ_memInf A k a t).mono_exponent le_top
    have hxq : MemLp (fun X ↦ X k t m * (Q X * A k) a t) 2 μ :=
      memLp_two_of_memLp_four_mul hx hq
    have hint := hxq.integrable_mul (hZh_mem s b 2 (by simp))
    exact (hint.const_mul (Atilde k m s')).congr
      (Filter.Eventually.of_forall fun X ↦ by simp only [Pi.mul_apply]; ring)
  simp_rw [hZ_sum]
  rw [integral_finset_sum_fun Finset.univ fun k _ ↦
    integrable_finset_sum_fun Finset.univ fun t _ ↦
      integrable_finset_sum_fun Finset.univ fun m _ ↦ hint_tm k t m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finset_sum_fun Finset.univ fun t _ ↦
    integrable_finset_sum_fun Finset.univ fun m _ ↦ hint_tm k t m]
  have hkm : ∑ t : Fin (L k), ∫ X, ∑ m : Fin (M k),
      Atilde k m s' * (X k t m * ((Q X * A k) a t * (Z X)ᴴ s b)) ∂μ =
      ∑ t : Fin (L k), ∑ m : Fin (M k),
        Atilde k m s' * ∫ X, X k t m * ((Q X * A k) a t * (Z X)ᴴ s b) ∂μ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_finset_sum_fun Finset.univ fun m _ ↦ hint_tm k t m]
    exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
  rw [hkm]
  simp_rw [hibp_single k, mul_add, Finset.sum_add_distrib]
  congr 1
  · have hterm1_int : ∀ (t : Fin (L k)) (m : Fin (M k)),
        Integrable (fun X ↦ Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) *
          ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b))) μ := by
      intro t m
      have h1 : MemLp (fun X ↦ (Q X * Z X * (Atilde k)ᴴ) a m) 4 μ := by
        have hfun : (fun X ↦ (Q X * Z X * (Atilde k)ᴴ) a m) =
            fun X ↦ ∑ w : ιt, (Q X * Z X) a w * (Atilde k)ᴴ w m := by
          funext X; rw [Matrix.mul_apply]
        rw [hfun]
        exact (memLp_finset_sum_fun Finset.univ fun w _ ↦
          (hQZ_memInf a w).mul_const _).mono_exponent le_top
      have h2 : MemLp (fun X ↦ ((A k)ᴴ * Q X * A k) t t) 4 μ :=
        (hAQA_memInf k t t).mono_exponent le_top
      have h12 : MemLp (fun X ↦ (Q X * Z X * (Atilde k)ᴴ) a m *
          ((A k)ᴴ * Q X * A k) t t) 2 μ :=
        memLp_two_of_memLp_four_mul h1 h2
      exact ((h12.integrable_mul (hZh_mem s b 2 (by simp))).const_mul
        (Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ)))).congr
        (Filter.Eventually.of_forall fun X ↦ by simp only [Pi.mul_apply]; ring)
    have hrw1 : ∀ t m, Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) * ∫ X,
          ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b) ∂μ) =
        ∫ X, Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) *
          ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b)) ∂μ := by
      intro t m
      calc Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) * ∫ X,
              ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b) ∂μ)
          = (Atilde k m s' * -((M k : ℝ)⁻¹ : ℂ)) * ∫ X,
              ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b) ∂μ := by
            ring
        _ = ∫ X, (Atilde k m s' * -((M k : ℝ)⁻¹ : ℂ)) *
              ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b) ∂μ :=
            (integral_const_mul _ _).symm
        _ = ∫ X, Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) *
              ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b)) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    calc ∑ t : Fin (L k), ∑ m : Fin (M k),
          Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) * ∫ X,
            ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b) ∂μ)
        = ∑ t : Fin (L k), ∑ m : Fin (M k), ∫ X, Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) *
            ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b)) ∂μ :=
          Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m _ ↦ hrw1 t m
      _ = ∑ t : Fin (L k), ∫ X, ∑ m : Fin (M k), Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) *
            ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b)) ∂μ :=
          Finset.sum_congr rfl fun t _ ↦
            (integral_finset_sum_fun Finset.univ fun m _ ↦ hterm1_int t m).symm
      _ = ∫ X, ∑ t : Fin (L k), ∑ m : Fin (M k), Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) *
            ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b)) ∂μ :=
          (integral_finset_sum_fun Finset.univ fun t _ ↦
            integrable_finset_sum_fun Finset.univ fun m _ ↦ hterm1_int t m).symm
      _ = -∫ X, (stochG A Atilde z k X : ℂ) *
            (Q X * Z X * ((Atilde k)ᴴ * Atilde k)) a s' * (Z X)ᴴ s b ∂μ := by
          rw [← integral_neg]
          refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
          dsimp only
          have hg_eq : (stochG A Atilde z k X : ℂ) =
              ((M k : ℝ)⁻¹ : ℂ) * ∑ t : Fin (L k), ((A k)ᴴ * Q X * A k) t t := by
            rw [ofReal_stochG A Atilde hz k X]
            congr 1
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm (A k) ((A k)ᴴ * Q X)]
            rfl
          have hAt_eq : (Q X * Z X * ((Atilde k)ᴴ * Atilde k)) a s' =
              ∑ m : Fin (M k), (Q X * Z X * (Atilde k)ᴴ) a m * Atilde k m s' := by
            rw [← Matrix.mul_assoc, Matrix.mul_apply]
          rw [hg_eq, hAt_eq]
          symm
          have hft : ((M k : ℝ)⁻¹ : ℂ) * ∑ t : Fin (L k), ((A k)ᴴ * Q X * A k) t t =
              ∑ t : Fin (L k), ((M k : ℝ)⁻¹ : ℂ) * ((A k)ᴴ * Q X * A k) t t :=
            Finset.mul_sum _ _ _
          calc -(((M k : ℝ)⁻¹ : ℂ) * (∑ t : Fin (L k), ((A k)ᴴ * Q X * A k) t t) *
                  (∑ m : Fin (M k), (Q X * Z X * (Atilde k)ᴴ) a m * Atilde k m s') *
                  (Z X)ᴴ s b)
              = -(∑ t : Fin (L k), ∑ m : Fin (M k),
                  ((M k : ℝ)⁻¹ : ℂ) * ((A k)ᴴ * Q X * A k) t t *
                    ((Q X * Z X * (Atilde k)ᴴ) a m * Atilde k m s') * (Z X)ᴴ s b) := by
                congr 1
                rw [hft, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ t : Fin (L k), ∑ m : Fin (M k), Atilde k m s' * (-((M k : ℝ)⁻¹ : ℂ) *
                  ((Q X * Z X * (Atilde k)ᴴ) a m * ((A k)ᴴ * Q X * A k) t t * (Z X)ᴴ s b)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun m _ ↦ by ring
  · have hterm2_int : ∀ t : Fin (L k), Integrable (fun X ↦
        (A k)ᴴ t b * (Q X * A k) a t) μ := fun t ↦
      ((hQ_memInf A k a t).integrable le_top).const_mul _
    have hfactor : ∑ t : Fin (L k), ∑ m : Fin (M k), Atilde k m s' *
          (((M k : ℝ)⁻¹ : ℂ) * ((Atilde k)ᴴ s m * (A k)ᴴ t b) * ∫ X, (Q X * A k) a t ∂μ) =
        ((M k : ℝ)⁻¹ : ℂ) * ((Atilde k)ᴴ * Atilde k) s s' *
          ∑ t : Fin (L k), ∫ X, (A k)ᴴ t b * (Q X * A k) a t ∂μ := by
      have hAt : ((Atilde k)ᴴ * Atilde k) s s' =
          ∑ m : Fin (M k), (Atilde k)ᴴ s m * Atilde k m s' := by rw [Matrix.mul_apply]
      rw [hAt]
      simp_rw [integral_const_mul]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hfactor, ← integral_finset_sum_fun Finset.univ fun t _ ↦ hterm2_int t]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring

/-- Gaussian integration-by-parts decomposition (`appendix-de-proof.tex` eqs. (49)–(52)):
`Tr(R * (𝔼[Q] - Ψ)) = ∑_k (-z) Cov(g_k, h_k)`. -/
theorem stoch_trace_sub_psi_eq_sum_cov {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) :
    let μ := stochGaussianMeasure L M
    (R * ((∫ X, resolventMat (sumFactorMatrix A X Atilde) z ∂μ) - stochPsi A Atilde z)).trace =
      ∑ k : Fin K, (-z : ℂ) * ∫ X,
        ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ) ∂μ := by
  classical
  intro μ
  let Z : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → Matrix ιr ιt ℂ :=
    fun X ↦ sumFactorMatrix A X Atilde
  let Q : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → Matrix ιr ιr ℂ :=
    fun X ↦ resolventMat (Z X) z
  let Ψ := stochPsi A Atilde z
  let Ψtilde := stochPsiTilde A Atilde z
  let Ω : Fin K → Matrix ιr ιr ℂ := fun k ↦ A k * (A k)ᴴ
  let Ωtilde : Fin K → Matrix ιt ιt ℂ := fun k ↦ (Atilde k)ᴴ * Atilde k
  have hQ_int : Integrable Q μ :=
    (memLp_resolventMat_sumFactorMatrix A Atilde hz ⊤).integrable le_top
  have hQ_cd : ContDiff ℝ 1 Q := contDiff_resolventMat_sumFactorMatrix A Atilde hz
  have hZ_cont : Continuous Z := continuous_sumFactorMatrix A Atilde
  have hZ_mem : ∀ r c p (hp : p ≠ ∞), MemLp (fun X ↦ Z X r c) p μ :=
    fun r c p hp ↦ memLp_sumFactorMatrix_entry A Atilde r c p hp
  have hZh_mem : ∀ r c p (hp : p ≠ ∞), MemLp (fun X ↦ (Z X)ᴴ r c) p μ := fun r c p hp ↦
    (hZ_mem c r p hp).star
  have hQZ_memInf : ∀ r c, MemLp (fun X ↦ (Q X * Z X) r c) ⊤ μ := fun r c ↦ by
    have hcont : Continuous fun X ↦ (Q X * Z X) r c :=
      (continuous_apply c).comp ((continuous_apply r).comp
        (Matrix.isBoundedBilinearMap_matrix_mul.continuous.comp
          (hQ_cd.continuous.prodMk hZ_cont)))
    refine MemLp.of_bound hcont.aestronglyMeasurable (2 * Real.sqrt (-z))⁻¹
      (Filter.Eventually.of_forall fun X ↦ ?_)
    exact (Matrix.norm_apply_le_l2_opNorm (Q X * Z X) r c).trans
      (l2_opNorm_resolventMat_mul_le (Z X) hz)
  have hQZ_Zh_int : ∀ a b s' s,
      Integrable (fun X ↦ (Q X * Z X) a s' * (Z X)ᴴ s b) μ := fun a b s' s ↦
    ((hQZ_memInf a s').mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul
      (hZh_mem s b 2 (by simp))
  have hQZM_Zh_int : ∀ (B : Matrix ιt ιt ℂ) a b,
      Integrable (fun X ↦ (Q X * Z X * B * (Z X)ᴴ) a b) μ := fun B a b ↦ by
    have hfun : (fun X ↦ (Q X * Z X * B * (Z X)ᴴ) a b) =
        fun X ↦ ∑ s' : ιt, ∑ s : ιt, B s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b) := by
      funext X
      rw [Matrix.mul_apply]
      have h1 : ∀ s : ιt, (Q X * Z X * B) a s = ∑ s' : ιt, (Q X * Z X) a s' * B s' s :=
        fun s ↦ by rw [Matrix.mul_apply]
      simp_rw [h1, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hfun]
    exact integrable_finset_sum_fun Finset.univ fun s' _ ↦
      integrable_finset_sum_fun Finset.univ fun s _ ↦ (hQZ_Zh_int a b s' s).const_mul (B s' s)
  have hg_memInf : ∀ k, MemLp (fun X ↦ (stochG A Atilde z k X : ℂ)) ⊤ μ := fun k ↦ by
    have hcont : Continuous fun X ↦ (stochG A Atilde z k X : ℂ) :=
      Complex.continuous_ofReal.comp (contDiff_stochG A Atilde hz k).continuous
    refine MemLp.of_bound hcont.aestronglyMeasurable
      ((M k : ℝ)⁻¹ * (Fintype.card ιr : ℝ) * ‖Ω k‖ * (-z)⁻¹)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (stochG_nonneg A Atilde hz k X)]
    exact stochG_le A Atilde hz k X
  have hg_QZM_int : ∀ k (B : Matrix ιt ιt ℂ) a b,
      Integrable (fun X ↦ (stochG A Atilde z k X : ℂ) * (Q X * Z X * B * (Z X)ᴴ) a b) μ :=
    fun k B a b ↦ by
      have hfun : (fun X ↦ (stochG A Atilde z k X : ℂ) * (Q X * Z X * B * (Z X)ᴴ) a b) =
          fun X ↦ ∑ s' : ιt, ∑ s : ιt,
            B s' s * ((stochG A Atilde z k X : ℂ) * ((Q X * Z X) a s' * (Z X)ᴴ s b)) := by
        funext X
        rw [Matrix.mul_apply]
        have h1 : ∀ s : ιt, (Q X * Z X * B) a s = ∑ s' : ιt, (Q X * Z X) a s' * B s' s :=
          fun s ↦ by rw [Matrix.mul_apply]
        simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hfun]
      refine integrable_finset_sum_fun Finset.univ fun s' _ ↦
        integrable_finset_sum_fun Finset.univ fun s _ ↦ ?_
      have hg_QZs : MemLp (fun X ↦ (stochG A Atilde z k X : ℂ) * (Q X * Z X) a s') 2 μ :=
        memLp_two_of_memLp_four_mul
          ((hg_memInf k).mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ ⊤))
          ((hQZ_memInf a s').mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ ⊤))
      have hmul := hg_QZs.integrable_mul (hZh_mem s b 2 (by simp))
      exact (hmul.const_mul (B s' s)).congr
        (Filter.Eventually.of_forall fun X ↦ by simp only [Pi.mul_apply]; ring)
  have hQ_entry_int : ∀ a b, Integrable (fun X ↦ Q X a b) μ := fun a b ↦ by
    have hcont : Continuous fun X ↦ Q X a b :=
      (continuous_apply b).comp ((continuous_apply a).comp hQ_cd.continuous)
    exact (MemLp.of_bound hcont.aestronglyMeasurable (-z)⁻¹ (Filter.Eventually.of_forall fun X ↦
      (Matrix.norm_apply_le_l2_opNorm (Q X) a b).trans
        (l2_opNorm_resolventMat_le (Z X) hz))).integrable le_top
  have hQΩ_int : ∀ k a b, Integrable (fun X ↦ (Q X * Ω k) a b) μ := fun k a b ↦ by
    have hfun : (fun X ↦ (Q X * Ω k) a b) = fun X ↦ ∑ w : ιr, Q X a w * Ω k w b := by
      funext X; rw [Matrix.mul_apply]
    rw [hfun]
    exact integrable_finset_sum_fun Finset.univ fun w _ ↦ (hQ_entry_int a w).mul_const _
  have hentry_eq : ∀ a b : ιr,
      (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * (∫ X, Q X a b ∂μ) +
          ∑ k : Fin K, (z : ℂ) * (stochGTilde A Atilde z k : ℂ) *
            ∫ X, (Q X * Ω k) a b ∂μ =
        ∑ k : Fin K, (z : ℂ) * ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ := by
    intro a b
    have hsum_id : ∑ p : ιt × ιt, ((-z : ℂ) * Ψtilde p.1 p.2) *
          ∫ X, (Q X * Z X) a p.1 * (Z X)ᴴ p.2 b ∂μ =
        ∑ p : ιt × ιt, ((-z : ℂ) * Ψtilde p.1 p.2) * ∑ k : Fin K,
          (-(∫ X, (stochG A Atilde z k X : ℂ) *
              (Q X * Z X * Ωtilde k) a p.1 * (Z X)ᴴ p.2 b ∂μ) +
            ((M k : ℝ)⁻¹ : ℂ) * Ωtilde k p.2 p.1 * ∫ X, (Q X * Ω k) a b ∂μ) :=
      Finset.sum_congr rfl fun ⟨s', s⟩ _ ↦ by
        rw [integral_resolvent_mul_factor_conjTranspose_entry A Atilde hz a b s' s]
    simp only [Fintype.sum_prod_type] at hsum_id
    have hLHS_id : ∑ s' : ιt, ∑ s : ιt, ((-z : ℂ) * Ψtilde s' s) *
          ∫ X, (Q X * Z X) a s' * (Z X)ᴴ s b ∂μ =
        ∫ X, ((-z : ℂ) • (Q X * Z X * Ψtilde * (Z X)ᴴ)) a b ∂μ := by
      have hrw : ∀ s' s, ((-z : ℂ) * Ψtilde s' s) * ∫ X, (Q X * Z X) a s' * (Z X)ᴴ s b ∂μ =
          ∫ X, (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ := fun s' s ↦
        calc ((-z : ℂ) * Ψtilde s' s) * ∫ X, (Q X * Z X) a s' * (Z X)ᴴ s b ∂μ
            = (-z : ℂ) * (Ψtilde s' s * ∫ X, (Q X * Z X) a s' * (Z X)ᴴ s b ∂μ) :=
              mul_assoc _ _ _
          _ = (-z : ℂ) * ∫ X, Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b) ∂μ :=
              congrArg ((-z : ℂ) * ·) (integral_const_mul _ _).symm
          _ = ∫ X, (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ :=
              (integral_const_mul _ _).symm
      have hint_s : ∀ s' s, Integrable (fun X ↦
          (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b))) μ := fun s' s ↦
        ((hQZ_Zh_int a b s' s).const_mul (Ψtilde s' s)).const_mul (-z : ℂ)
      have houter : (∑ s' : ιt, ∑ s : ιt, ∫ X,
          (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ) =
          ∫ X, ∑ s' : ιt, ∑ s : ιt,
            (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ := by
        have hinner : ∀ s' : ιt, (∑ s : ιt, ∫ X,
            (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ) =
            ∫ X, ∑ s : ιt,
              (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ := fun s' ↦
          (integral_finset_sum_fun Finset.univ fun s _ ↦ hint_s s' s).symm
        calc (∑ s' : ιt, ∑ s : ιt, ∫ X,
              (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ)
            = ∑ s' : ιt, ∫ X, ∑ s : ιt,
                (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ :=
              Finset.sum_congr rfl fun s' _ ↦ hinner s'
          _ = ∫ X, ∑ s' : ιt, ∑ s : ιt,
                (-z : ℂ) * (Ψtilde s' s * ((Q X * Z X) a s' * (Z X)ᴴ s b)) ∂μ :=
              (integral_finset_sum_fun Finset.univ fun s' _ ↦
                integrable_finset_sum_fun Finset.univ fun s _ ↦ hint_s s' s).symm
      rw [Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ hrw s' s, houter]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      have h1 : ∀ s : ιt, (Q X * Z X * Ψtilde) a s = ∑ s' : ιt, (Q X * Z X) a s' * Ψtilde s' s :=
        fun s ↦ by rw [Matrix.mul_apply]
      simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hRHS_id : ∑ s' : ιt, ∑ s : ιt, ((-z : ℂ) * Ψtilde s' s) * ∑ k : Fin K,
          (-(∫ X, (stochG A Atilde z k X : ℂ) *
              (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b ∂μ) +
            ((M k : ℝ)⁻¹ : ℂ) * Ωtilde k s s' * ∫ X, (Q X * Ω k) a b ∂μ) =
        -∑ k : Fin K, ∫ X, (stochG A Atilde z k X : ℂ) *
            ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b ∂μ +
          ∑ k : Fin K, (-z : ℂ) * (stochGTilde A Atilde z k : ℂ) *
            ∫ X, (Q X * Ω k) a b ∂μ := by
      have hcomm1 : ∑ s' : ιt, ∑ k : Fin K, ∑ s : ιt, ((-z : ℂ) * Ψtilde s' s) *
            (-(∫ X, (stochG A Atilde z k X : ℂ) *
              (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b ∂μ)) =
          -∑ k : Fin K, ∫ X, (stochG A Atilde z k X : ℂ) *
            ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b ∂μ := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heq_t : ∀ s' s, ((-z : ℂ) * Ψtilde s' s) *
              (-(∫ X, (stochG A Atilde z k X : ℂ) *
                (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b ∂μ)) =
            -(∫ X, (stochG A Atilde z k X : ℂ) *
              ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ) :=
          fun s' s ↦
            calc ((-z : ℂ) * Ψtilde s' s) *
                  (-(∫ X, (stochG A Atilde z k X : ℂ) *
                    (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b ∂μ))
                = -(((-z : ℂ) * Ψtilde s' s) *
                    ∫ X, (stochG A Atilde z k X : ℂ) *
                      (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b ∂μ) := mul_neg _ _
              _ = -(∫ X, ((-z : ℂ) * Ψtilde s' s) *
                    ((stochG A Atilde z k X : ℂ) *
                      (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b) ∂μ) :=
                  congrArg Neg.neg (integral_const_mul _ _).symm
              _ = -(∫ X, (stochG A Atilde z k X : ℂ) *
                    ((-z : ℂ) * (Ψtilde s' s *
                      ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ) :=
                  congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring))
        simp_rw [heq_t, Finset.sum_neg_distrib]
        congr 1
        have hint_ss : ∀ s' s, Integrable (fun X ↦ (stochG A Atilde z k X : ℂ) *
            ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b)))) μ := by
          intro s' s
          have hQZΩ_mem : MemLp (fun X ↦ (Q X * Z X * Ωtilde k) a s') ⊤ μ := by
            have hfun : (fun X ↦ (Q X * Z X * Ωtilde k) a s') =
                fun X ↦ ∑ w : ιt, (Q X * Z X) a w * Ωtilde k w s' := by
              funext X; rw [Matrix.mul_apply]
            rw [hfun]
            exact memLp_finset_sum_fun Finset.univ fun w _ ↦ (hQZ_memInf a w).mul_const _
          have h1 : MemLp (fun X ↦ (stochG A Atilde z k X : ℂ) *
              (Q X * Z X * Ωtilde k) a s') 2 μ :=
            memLp_two_of_memLp_four_mul
              ((hg_memInf k).mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ ⊤))
              (hQZΩ_mem.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ ⊤))
          exact ((h1.integrable_mul (hZh_mem s b 2 (by simp))).const_mul
            ((-z : ℂ) * Ψtilde s' s)).congr
            (Filter.Eventually.of_forall fun X ↦ by simp only [Pi.mul_apply]; ring)
        have houter2 : (∑ s' : ιt, ∑ s : ιt, ∫ X, (stochG A Atilde z k X : ℂ) *
              ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ) =
            ∫ X, ∑ s' : ιt, ∑ s : ιt, (stochG A Atilde z k X : ℂ) *
              ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ := by
          have hinner2 : ∀ s', (∑ s : ιt, ∫ X, (stochG A Atilde z k X : ℂ) *
                ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ) =
              ∫ X, ∑ s : ιt, (stochG A Atilde z k X : ℂ) *
                ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ :=
            fun s' ↦ (integral_finset_sum_fun Finset.univ fun s _ ↦ hint_ss s' s).symm
          calc (∑ s' : ιt, ∑ s : ιt, ∫ X, (stochG A Atilde z k X : ℂ) *
                ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ)
              = ∑ s' : ιt, ∫ X, ∑ s : ιt, (stochG A Atilde z k X : ℂ) *
                  ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ :=
                Finset.sum_congr rfl fun s' _ ↦ hinner2 s'
            _ = ∫ X, ∑ s' : ιt, ∑ s : ιt, (stochG A Atilde z k X : ℂ) *
                  ((-z : ℂ) * (Ψtilde s' s * ((Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b))) ∂μ :=
                (integral_finset_sum_fun Finset.univ fun s' _ ↦
                  integrable_finset_sum_fun Finset.univ fun s _ ↦ hint_ss s' s).symm
        rw [houter2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
        dsimp only
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        have h1 : ∀ s : ιt, (Q X * Z X * Ωtilde k * Ψtilde) a s =
            ∑ s' : ιt, (Q X * Z X * Ωtilde k) a s' * Ψtilde s' s :=
          fun s ↦ by rw [Matrix.mul_apply]
        simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      have hcomm2 : ∑ s' : ιt, ∑ k : Fin K, ∑ s : ιt, ((-z : ℂ) * Ψtilde s' s) *
            (((M k : ℝ)⁻¹ : ℂ) * Ωtilde k s s' * ∫ X, (Q X * Ω k) a b ∂μ) =
          ∑ k : Fin K, (-z : ℂ) * (stochGTilde A Atilde z k : ℂ) *
            ∫ X, (Q X * Ω k) a b ∂μ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm, ofReal_stochGTilde A Atilde hz k]
        have htr : (Ωtilde k * Ψtilde).trace = ∑ s : ιt, ∑ s' : ιt, Ωtilde k s s' * Ψtilde s' s :=
          by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [htr]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
      simp_rw [Finset.mul_sum, mul_add]
      have hswap : ∀ s' : ιt, ∑ s : ιt, ∑ k : Fin K, (((-z : ℂ) * Ψtilde s' s) *
            (-(∫ X, (stochG A Atilde z k X : ℂ) * (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b ∂μ)) +
            ((-z : ℂ) * Ψtilde s' s) *
              (((M k : ℝ)⁻¹ : ℂ) * Ωtilde k s s' * ∫ X, (Q X * Ω k) a b ∂μ)) =
          (∑ k : Fin K, ∑ s : ιt, ((-z : ℂ) * Ψtilde s' s) *
            (-(∫ X, (stochG A Atilde z k X : ℂ) * (Q X * Z X * Ωtilde k) a s' * (Z X)ᴴ s b ∂μ))) +
          (∑ k : Fin K, ∑ s : ιt, ((-z : ℂ) * Ψtilde s' s) *
            (((M k : ℝ)⁻¹ : ℂ) * Ωtilde k s s' * ∫ X, (Q X * Ω k) a b ∂μ)) := fun s' ↦ by
        rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_add_distrib, hcomm1, hcomm2]
    rw [hLHS_id, hRHS_id] at hsum_id
    have hadd_g : ∫ X, ((-z : ℂ) • (Q X * Z X * Ψtilde * (Z X)ᴴ)) a b ∂μ +
        ∑ k : Fin K, ∫ X, (stochGBar A Atilde z k : ℂ) *
          ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b ∂μ =
        (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * ∫ X, Q X a b ∂μ := by
      have h_int_k : ∀ k, Integrable (fun X ↦ (stochGBar A Atilde z k : ℂ) *
          ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b) μ := fun k ↦ by
        simp_rw [Matrix.smul_apply, smul_eq_mul]
        exact ((hQZM_Zh_int (Ωtilde k * Ψtilde) a b).const_mul (-z : ℂ)).const_mul
          (stochGBar A Atilde z k : ℂ) |>.congr
          (Filter.Eventually.of_forall fun X ↦ by simp only [Matrix.mul_assoc])
      rw [← integral_finset_sum_fun Finset.univ fun k _ ↦ h_int_k k,
        ← integral_add ((hQZM_Zh_int Ψtilde a b).const_mul (-z : ℂ) |>.congr
          (Filter.Eventually.of_forall fun X ↦ by simp [Matrix.smul_apply]))
          (integrable_finset_sum_fun Finset.univ fun k _ ↦ h_int_k k)]
      have hpoint : ∀ X, ((-z : ℂ) • (Q X * Z X * Ψtilde * (Z X)ᴴ)) a b +
          ∑ k : Fin K, (stochGBar A Atilde z k : ℂ) *
            ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b =
          (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * Q X a b := fun X ↦ by
        have hΨt := one_add_sum_mul_neg_smul_thetaTransmit
          (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)) hz
          (stochGBar_nonneg A Atilde hz)
        rw [← stochPsiTilde_def A Atilde z] at hΨt
        have hsum_mat : ((-z : ℂ) • (Q X * Z X * Ψtilde * (Z X)ᴴ)) a b +
            ∑ k : Fin K, (stochGBar A Atilde z k : ℂ) *
              ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b =
            (Q X * Z X *
              (((1 : Matrix ιt ιt ℂ) + ∑ k : Fin K, (stochGBar A Atilde z k : ℂ) • Ωtilde k) *
                ((-z : ℂ) • Ψtilde)) * (Z X)ᴴ) a b := by
          simp only [Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_mat, hΨt, Matrix.mul_one, Matrix.mul_assoc,
          resolventMat_mul_self_conjTranspose (Z X) hz]
        simp [Q, Matrix.add_apply, Matrix.smul_apply]
      simp_rw [hpoint]
      rw [integral_add (integrable_const _) ((hQ_entry_int a b).const_mul _),
        integral_const, MeasureTheory.probReal_univ, one_smul, integral_const_mul]
    have hfluct : ∑ k : Fin K, ∫ X, (stochGBar A Atilde z k : ℂ) *
          ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b ∂μ -
        ∑ k : Fin K, ∫ X, (stochG A Atilde z k X : ℂ) *
          ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b ∂μ =
        ∑ k : Fin K, (z : ℂ) * ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hi1 : Integrable (fun X ↦ (stochGBar A Atilde z k : ℂ) *
          ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b) μ := by
        simp_rw [Matrix.smul_apply, smul_eq_mul]
        exact ((hQZM_Zh_int (Ωtilde k * Ψtilde) a b).const_mul (-z : ℂ)).const_mul
          (stochGBar A Atilde z k : ℂ) |>.congr
          (Filter.Eventually.of_forall fun X ↦ by simp only [Matrix.mul_assoc])
      have hi2 : Integrable (fun X ↦ (stochG A Atilde z k X : ℂ) *
          ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b) μ := by
        simp_rw [Matrix.smul_apply, smul_eq_mul]
        exact ((hg_QZM_int k (Ωtilde k * Ψtilde) a b).const_mul (-z : ℂ)).congr
          (Filter.Eventually.of_forall fun X ↦ by simp only [Matrix.mul_assoc]; ring)
      rw [← integral_sub hi1 hi2, ← integral_const_mul (z : ℂ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Matrix.mul_assoc]
      ring
    have hcomb := congrArg (· + ∑ k : Fin K, ∫ X, (stochGBar A Atilde z k : ℂ) *
      ((-z : ℂ) • (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ)) a b ∂μ) hsum_id
    rw [hadd_g] at hcomb
    have hsplit : ∀ X_a X_b X_c : ℂ,
        (-X_a + X_b + X_c) = (X_c - X_a) + X_b := fun _ _ _ ↦ by ring
    rw [hsplit] at hcomb
    rw [hfluct] at hcomb
    have hmove : (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * ∫ X, Q X a b ∂μ -
        ∑ k : Fin K, (-z : ℂ) * (stochGTilde A Atilde z k : ℂ) * ∫ X, (Q X * Ω k) a b ∂μ =
        ∑ k : Fin K, (z : ℂ) * ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ :=
      sub_eq_of_eq_add hcomb
    have hsub_eq : (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * ∫ X, Q X a b ∂μ -
        ∑ k : Fin K, (-z : ℂ) * (stochGTilde A Atilde z k : ℂ) * ∫ X, (Q X * Ω k) a b ∂μ =
        (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * ∫ X, Q X a b ∂μ +
          ∑ k : Fin K, (z : ℂ) * (stochGTilde A Atilde z k : ℂ) * ∫ X, (Q X * Ω k) a b ∂μ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hsub_eq] at hmove
  have hQ_entry_comm : ∀ a b, (∫ X, Q X ∂μ) a b = ∫ X, Q X a b ∂μ := fun a b ↦ by
    let Eab : Matrix ιr ιr ℂ →L[ℝ] ℂ :=
      { toFun := fun W ↦ W a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r W ↦ by simp [Complex.real_smul]
        cont := (continuous_apply b).comp (continuous_apply a) }
    have h := (Eab.integral_comp_comm hQ_int).symm
    dsimp only [Eab] at h
    exact h
  have hQΩ_comm : ∀ k a b, ((∫ X, Q X ∂μ) * Ω k) a b = ∫ X, (Q X * Ω k) a b ∂μ := fun k a b ↦ by
    let EabΩ : Matrix ιr ιr ℂ →L[ℝ] ℂ :=
      { toFun := fun W ↦ (W * Ω k) a b
        map_add' := fun W₁ W₂ ↦ by simp [Matrix.add_mul]
        map_smul' := fun r W ↦ by simp [Complex.real_smul]
        cont := (continuous_apply b).comp ((continuous_apply a).comp
          (Matrix.mulRightCLM (Ω k)).continuous) }
    have h := (EabΩ.integral_comp_comm hQ_int).symm
    dsimp only [EabΩ] at h
    exact h
  have hΨ_id : (1 + ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) • Ω k) * ((-z : ℂ) • Ψ) = 1 := by
    have h := one_add_sum_mul_neg_smul_thetaReceive
      (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)) hz
      (stochGTilde_nonneg A Atilde hz)
    rwa [← stochPsi_def A Atilde z] at h
  have htrace_LHS : ∑ a : ιr, ∑ b : ιr,
      ((1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * (∫ X, Q X a b ∂μ) +
        ∑ k : Fin K, (z : ℂ) * (stochGTilde A Atilde z k : ℂ) * ∫ X, (Q X * Ω k) a b ∂μ) *
        (Ψ * R) b a =
      -(R * ((∫ X, Q X ∂μ) - Ψ)).trace := by
    have hinner : ∀ a b, ((1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * (∫ X, Q X a b ∂μ) +
          ∑ k : Fin K, (z : ℂ) * (stochGTilde A Atilde z k : ℂ) * ∫ X, (Q X * Ω k) a b ∂μ) =
        ((1 : Matrix ιr ιr ℂ) + (z : ℂ) • ((∫ X, Q X ∂μ) *
          (1 + ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) • Ω k))) a b := fun a b ↦ by
      rw [← hQ_entry_comm a b]
      simp_rw [← hQΩ_comm _ a b]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.sum_apply, Finset.mul_sum]
      calc (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * (∫ X, Q X ∂μ) a b +
            ∑ k : Fin K, (z : ℂ) * (stochGTilde A Atilde z k : ℂ) *
              ((∫ X, Q X ∂μ) * Ω k) a b
          = (1 : Matrix ιr ιr ℂ) a b + ((z : ℂ) * (∫ X, Q X ∂μ) a b +
              (z : ℂ) * ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) *
                ((∫ X, Q X ∂μ) * Ω k) a b) := by
            rw [add_assoc]
            refine congrArg _ (congrArg _ ?_)
            refine Eq.trans (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _) ?_
            exact (Finset.mul_sum _ _ _).symm
        _ = (1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * ((∫ X, Q X ∂μ) a b +
              ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) * ((∫ X, Q X ∂μ) * Ω k) a b) :=
            congrArg _ (mul_add _ _ _).symm
    simp_rw [hinner]
    have htr : ∑ a : ιr, ∑ b : ιr,
        ((1 : Matrix ιr ιr ℂ) + (z : ℂ) • ((∫ X, Q X ∂μ) *
          (1 + ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) • Ω k))) a b * (Ψ * R) b a =
        (((1 : Matrix ιr ιr ℂ) + (z : ℂ) • ((∫ X, Q X ∂μ) *
          (1 + ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) • Ω k))) * (Ψ * R)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hsmul : (z : ℂ) • ((∫ X, Q X ∂μ) *
          (1 + ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) • Ω k) * (Ψ * R)) =
        -((∫ X, Q X ∂μ) * ((1 + ∑ k : Fin K, (stochGTilde A Atilde z k : ℂ) • Ω k) *
          ((-z : ℂ) • Ψ)) * R) := by
      ext p q
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← Matrix.mul_assoc]
      ring
    rw [htr, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hsmul, hΨ_id, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_neg, ← sub_eq_add_neg, ← Matrix.trace_sub,
      ← Matrix.sub_mul, Matrix.trace_mul_comm (Ψ - ∫ X, Q X ∂μ) R,
      ← neg_sub (∫ X, Q X ∂μ) Ψ, Matrix.mul_neg, Matrix.trace_neg]
  have htrace_RHS : ∑ a : ιr, ∑ b : ιr, (∑ k : Fin K, (z : ℂ) * ∫ X,
        ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ) * (Ψ * R) b a =
      -∑ k : Fin K, (-z : ℂ) * ∫ X,
        ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ) ∂μ := by
    have hfl_int : ∀ k a b, Integrable (fun X ↦
        ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a)) μ := fun k a b ↦ by
      have h1 := ((hg_QZM_int k (Ωtilde k * Ψtilde) a b).const_mul ((Ψ * R) b a)).congr
        (Filter.Eventually.of_forall fun X ↦ by simp only [Matrix.mul_assoc]; rfl)
      have h2 := (((hQZM_Zh_int (Ωtilde k * Ψtilde) a b).const_mul
        (stochGBar A Atilde z k : ℂ)).const_mul ((Ψ * R) b a)).congr
        (Filter.Eventually.of_forall fun X ↦ by simp only [Matrix.mul_assoc]; rfl)
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun X ↦ ?_)
      simp only [Pi.sub_apply, Complex.ofReal_sub, Matrix.mul_assoc]
      ring
    have hrw_ab : ∀ a b, (∑ k : Fin K, (z : ℂ) * ∫ X,
          ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ) * (Ψ * R) b a =
        ∑ k : Fin K, (z : ℂ) * ∫ X,
          ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ := fun a b ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc ((z : ℂ) * ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ) * (Ψ * R) b a
          = (z : ℂ) * ((∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ) * (Ψ * R) b a) :=
            mul_assoc _ _ _
        _ = (z : ℂ) * ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a ∂μ :=
            congrArg ((z : ℂ) * ·) (integral_mul_const _ _).symm
        _ = (z : ℂ) * ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ :=
            congrArg ((z : ℂ) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun X ↦
              mul_assoc _ _ _))
    simp_rw [hrw_ab]
    have hswap1 : ∀ a : ιr, ∑ b : ιr, ∑ k : Fin K, (z : ℂ) * ∫ X,
          ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ =
        ∑ k : Fin K, ∑ b : ιr, (z : ℂ) * ∫ X,
          ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_pull : (∑ a : ιr, ∑ b : ιr, (z : ℂ) * ∫ X,
          ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ) =
        (z : ℂ) * ∫ X, ∑ a : ιr, ∑ b : ιr,
          ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ := by
      have hinner : ∀ a : ιr, (∑ b : ιr, ∫ X,
            ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ) =
          ∫ X, ∑ b : ιr,
            ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ := fun a ↦
        (integral_finset_sum_fun Finset.univ fun b _ ↦ hfl_int k a b).symm
      calc (∑ a : ιr, ∑ b : ιr, (z : ℂ) * ∫ X,
            ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ)
          = ∑ a : ιr, (z : ℂ) * ∑ b : ιr, ∫ X,
              ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
                ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (z : ℂ) * ∑ a : ιr, ∑ b : ιr, ∫ X,
              ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
                ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ :=
            (Finset.mul_sum _ _ _).symm
        _ = (z : ℂ) * ∑ a : ιr, ∫ X, ∑ b : ιr,
              ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
                ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ := by
            congr 1; exact Finset.sum_congr rfl fun a _ ↦ hinner a
        _ = (z : ℂ) * ∫ X, ∑ a : ιr, ∑ b : ιr,
              ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
                ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) ∂μ := by
            congr 1
            exact (integral_finset_sum_fun Finset.univ fun a _ ↦
              integrable_finset_sum_fun Finset.univ fun b _ ↦ hfl_int k a b).symm
    rw [hsum_pull, ← neg_mul (-z : ℂ), neg_neg]
    congr 1
    have h_stochH_eq : ∀ X, ∑ a : ιr, ∑ b : ιr,
          ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a) =
        ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          stochH A Atilde z R k X := fun X ↦ by
      calc (∑ a : ιr, ∑ b : ιr, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a))
          = ∑ a : ιr, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              ∑ b : ιr, (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              ∑ a : ιr, ∑ b : ιr, (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a :=
            (Finset.mul_sum _ _ _).symm
        _ = ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
              stochH A Atilde z R k X := by
            congr 1
            have htr' : ∑ a : ιr, ∑ b : ιr,
                  (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b * (Ψ * R) b a =
                ((Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) * (Ψ * R)).trace := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            rw [htr', stochH_apply]
            simp only [Matrix.mul_assoc, Q, Z, Ωtilde, Ψtilde, Ψ]
    simp_rw [h_stochH_eq]
    have hg_zero : ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
        (∫ Y, stochH A Atilde z R k Y ∂μ) ∂μ = 0 := by
      rw [integral_mul_const]
      have hg_int : Integrable (fun X ↦ stochG A Atilde z k X) μ :=
        (memLp_stochG A Atilde hz k 2).integrable one_le_two
      have hre0 : ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) ∂μ = 0 := by
        have hsub_int : Integrable (fun X ↦ stochG A Atilde z k X - stochGBar A Atilde z k) μ :=
          hg_int.sub (integrable_const _)
        have hcomp : ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) ∂μ =
            Complex.ofRealCLM (∫ X, stochG A Atilde z k X - stochGBar A Atilde z k ∂μ) :=
          Complex.ofRealCLM.integral_comp_comm hsub_int
        rw [hcomp, integral_sub hg_int (integrable_const _), integral_const,
          MeasureTheory.probReal_univ, smul_eq_mul, one_mul, ← stochGBar_def, sub_self,
          Complex.ofRealCLM_apply, Complex.ofReal_zero]
      rw [hre0, zero_mul]
    have hgb_sub : MemLp (fun X ↦ ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ))
        2 μ := by
      have hfun_c : (fun X ↦ ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ)) =
          (fun X ↦ (stochG A Atilde z k X : ℂ)) - fun _ ↦ (stochGBar A Atilde z k : ℂ) := by
        funext X; simp only [Pi.sub_apply, Complex.ofReal_sub]
      rw [hfun_c]
      exact ((hg_memInf k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).sub (memLp_const _)
    have hmean_h : Integrable (fun X ↦ ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
        (∫ Y, stochH A Atilde z R k Y ∂μ)) μ :=
      (hgb_sub.integrable one_le_two).mul_const _
    have hh_int : Integrable (fun X ↦ ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
        stochH A Atilde z R k X) μ :=
      hgb_sub.integrable_mul (memLp_stochH A Atilde hz R k)
    rw [← sub_zero (∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
        stochH A Atilde z R k X ∂μ), ← hg_zero, ← integral_sub hh_int hmean_h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    ring
  have hsum_all : ∑ a : ιr, ∑ b : ιr,
      ((1 : Matrix ιr ιr ℂ) a b + (z : ℂ) * (∫ X, Q X a b ∂μ) +
        ∑ k : Fin K, (z : ℂ) * (stochGTilde A Atilde z k : ℂ) * ∫ X, (Q X * Ω k) a b ∂μ) *
        (Ψ * R) b a =
      ∑ a : ιr, ∑ b : ιr, (∑ k : Fin K, (z : ℂ) * ∫ X,
        ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (Q X * Z X * Ωtilde k * Ψtilde * (Z X)ᴴ) a b ∂μ) * (Ψ * R) b a :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hentry_eq a b]
  rw [htrace_LHS, htrace_RHS] at hsum_all
  exact neg_inj.mp hsum_all

end

end Papers.arxiv_2607_17877

end
