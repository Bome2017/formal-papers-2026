module

public import Papers.arxiv_2601_02870.Defs

import PaperLib.Probability.SelfNormalized.ConfidenceEllipsoid
import PaperLib.Probability.SelfNormalized.EllipticalPotential
import PaperLib.Probability.SelfNormalized.PredictableDesign
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.LogDet
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqi Huang, Vincent Y. F Tan, Sharu Theresa
   Jose, "Quantum-Enhanced Neural Contextual Bandit Algorithms", arXiv:2601.02870 (v1),
   https://arxiv.org/abs/2601.02870v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Bandit Realizability, Confidence Ellipsoid, and Log-Determinant Lemmas

Formalizes the core QNTK-UCB bandit lemmas for
*Quantum-Enhanced Neural Contextual Bandit Algorithms* (`arXiv:2601.02870v1`):

1. **Deterministic linear realizability** (`abs_dotProduct_mulVec_le_frobenius_mul_dotProduct`,
   `lemma_realizable_det`, `lemma_realizable_det_centered`).
2. **Self-normalized confidence ellipsoid on a realizable event** (`lem_selfnorm_on_goodEvent`).
3. **Instantaneous regret bound** (`lem_inst`).
4. **Elliptical potential lemma** (`lem_elliptical`).
5. **QNTK log-determinant and quantum effective dimension bounds** (`lem_logdet_qntk_raw`,
   `lem_logdet_qntk`).

## Main declarations

- `Papers.arxiv_2601_02870.abs_dotProduct_mulVec_le_frobenius_mul_dotProduct`
- `Papers.arxiv_2601_02870.lemma_realizable_det`
- `Papers.arxiv_2601_02870.lemma_realizable_det_centered`
- `Papers.arxiv_2601_02870.lem_selfnorm_on_goodEvent`
- `Papers.arxiv_2601_02870.lem_inst`
- `Papers.arxiv_2601_02870.lem_elliptical`
- `Papers.arxiv_2601_02870.lem_logdet_qntk_raw`
- `Papers.arxiv_2601_02870.lem_logdet_qntk`

## Source correspondence

- `sn-article.tex`, Appendix A (`arXiv:2601.02870v1`):
  `\label{lemma:realizable}` (lines 1111–1163), `\label{lem:selfnorm}` (lines 1178–1205),
  `\label{lem:inst}` (lines 1232–1294), `\label{lem:elliptical}` (lines 1311–1344), and
  `\label{lem:logdet-qntk}` (lines 1351–1415).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02870

open Filter MeasureTheory ProbabilityTheory QuantumInformation Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

section Realizability

/-- Cauchy–Schwarz bound for a real quadratic form in terms of the matrix Frobenius norm:
`|v ⬝ᵥ Δ *ᵥ v| ≤ ‖Δ‖ * (v ⬝ᵥ v)`. -/
theorem abs_dotProduct_mulVec_le_frobenius_mul_dotProduct {ι : Type*} [Fintype ι]
    (Δ : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ Δ *ᵥ v| ≤ ‖Δ‖ * (v ⬝ᵥ v) := by
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hdot : v ⬝ᵥ Δ *ᵥ v = ∑ p : ι × ι, Δ p.1 p.2 * (v p.1 * v p.2) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hfrob : ‖Δ‖ ^ 2 = ∑ p : ι × ι, Δ p.1 p.2 ^ 2 := by
    rw [Fintype.sum_prod_type, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  have hvv_sq : (v ⬝ᵥ v) ^ 2 = ∑ p : ι × ι, (v p.1 * v p.2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p ↦ Δ p.1 p.2) (fun p ↦ v p.1 * v p.2)
  rw [← hdot, ← hfrob, ← hvv_sq, ← mul_pow] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg (norm_nonneg Δ) hvv))

private lemma half_kernelGram_le_empiricalGram {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {m : ℕ} (hm : 0 < m)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0) (θ₀ : Fin (arch.numParams m) → ℝ)
    (hfrob : ‖qnnEmpiricalGram arch m contexts θ₀ - kernelGramMatrix kLim contexts‖ ≤
      lam0 / 2) :
    (1 / 2 : ℝ) • kernelGramMatrix kLim contexts ≤ qnnEmpiricalGram arch m contexts θ₀ := by
  set Kbar := kernelGramMatrix kLim contexts
  set Khat := qnnEmpiricalGram arch m contexts θ₀
  have hNK_nn : 0 ≤ arch.kernelNorm m := (harch.kernelNorm_pos m hm).le
  have hKhat_psd : Khat.PosSemidef := qnnEmpiricalGram_posSemidef arch m hNK_nn contexts θ₀
  have hKbar_pd : Kbar.PosDef := hk.posDef
  have hhk : 0 < lam0 ∧ lam0 • (1 : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ) ≤ Kbar := hk
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hKhat_psd.isHermitian.sub (hKbar_pd.smul (by norm_num : (0 : ℝ) < 1 / 2)).isHermitian) ?_
  intro v
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hlam0_le : lam0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ Kbar *ᵥ v := by
    have h0 : 0 ≤ v ⬝ᵥ (Kbar - lam0 • 1) *ᵥ v := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hhk.2).dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h0
    linarith
  have hcs : |v ⬝ᵥ (Khat - Kbar) *ᵥ v| ≤ (lam0 / 2) * (v ⬝ᵥ v) :=
    (abs_dotProduct_mulVec_le_frobenius_mul_dotProduct (Khat - Kbar) v).trans
      (mul_le_mul_of_nonneg_right hfrob hvv)
  have hdiff : -(lam0 / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ Khat *ᵥ v - v ⬝ᵥ Kbar *ᵥ v := by
    have hlow := (abs_le.mp hcs).1
    rw [Matrix.sub_mulVec, dotProduct_sub] at hlow
    linarith
  have heq : star v ⬝ᵥ (Khat - (1 / 2 : ℝ) • Kbar) *ᵥ v =
      (v ⬝ᵥ Khat *ᵥ v - v ⬝ᵥ Kbar *ᵥ v) + (1 / 2 : ℝ) * (v ⬝ᵥ Kbar *ᵥ v) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [heq]
  linarith

private lemma smul_half_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : ((1 / 2 : ℝ) • A)⁻¹ = (2 : ℝ) • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  norm_num

/-- **Deterministic quantum linear realizability** (`sn-article.tex`, Lemma `lemma:realizable`):
if the empirical QNTK Gram matrix `K̂` satisfies `‖K̂ - K̄‖_F ≤ λ₀ / 2` where `K̄ ⪰ λ₀ I` with
`λ₀ > 0`, then there exists `θ*` realizing `h(x_{t,a}) = ⟨∇_θ f(x_{t,a}; θ₀), θ* - θ₀⟩`
for all `(t, a)` with `N_K(m) * ‖θ* - θ₀‖² ≤ 2 * hᵀ K̄⁻¹ h`. -/
theorem lemma_realizable_det {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {m : ℕ} (hm : 0 < m)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : Fin (arch.numParams m) → ℝ)
    (hfrob : ‖qnnEmpiricalGram arch m contexts θ₀ - kernelGramMatrix kLim contexts‖ ≤
      lam0 / 2) :
    ∃ θStar : Fin (arch.numParams m) → ℝ,
      (∀ t a, ⟪qnnModelGrad arch m (contexts t a) θ₀,
          WithLp.toLp 2 (θStar - θ₀)⟫_ℝ = h (contexts t a)) ∧
      (∀ t a, ⟪qnnInitFeatureMap arch m (contexts t a) θ₀,
          Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀)⟫_ℝ =
        h (contexts t a)) ∧
      arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀)‖ ^ 2 ≤
        2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
          (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) := by
  set Kbar := kernelGramMatrix kLim contexts
  set Khat := qnnEmpiricalGram arch m contexts θ₀
  have hNK_pos : 0 < arch.kernelNorm m := harch.kernelNorm_pos m hm
  have hsqrt_pos : 0 < Real.sqrt (arch.kernelNorm m) := Real.sqrt_pos.mpr hNK_pos
  have hloew : (1 / 2 : ℝ) • Kbar ≤ Khat :=
    half_kernelGram_le_empiricalGram harch hm hk θ₀ hfrob
  have hB_pd : ((1 / 2 : ℝ) • Kbar).PosDef := hk.posDef.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hKhat_pd : Khat.PosDef := by
    simpa only [add_sub_cancel] using hB_pd.add_posSemidef (Matrix.le_iff.mp hloew)
  set Φ : Matrix (Fin (arch.numParams m)) (Fin T × Fin K) ℝ :=
    Matrix.of fun r i ↦ (qnnInitFeatureMap arch m (contexts i.1 i.2) θ₀).ofLp r
  have hgram : Khat = Φᵀ * Φ := by
    ext i j
    dsimp only [Khat]
    rw [qnnEmpiricalGram_def, kernelGramMatrix_apply,
      ← inner_qnnInitFeatureMap_eq_qnnEmpiricalKernel arch m hNK_pos.le,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Φ, Matrix.transpose_apply, Matrix.of_apply, star_trivial]
    exact mul_comm _ _
  set hVec : EuclideanSpace ℝ (Fin T × Fin K) :=
    WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)
  set w : Fin T × Fin K → ℝ := Khat⁻¹ *ᵥ hVec.ofLp
  set θStarScaled : EuclideanSpace ℝ (Fin (arch.numParams m)) := WithLp.toLp 2 (Φ *ᵥ w)
  set θStar : Fin (arch.numParams m) → ℝ :=
    θ₀ + (1 / Real.sqrt (arch.kernelNorm m)) • θStarScaled.ofLp
  have hscaled_eq :
      Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀) = θStarScaled := by
    ext r
    change Real.sqrt (arch.kernelNorm m) * (θStar r - θ₀ r) = θStarScaled.ofLp r
    simp only [θStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    field_simp [hsqrt_pos.ne']
  have hKhat_mul_w : Khat *ᵥ w = hVec.ofLp := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Khat (isUnit_iff_ne_zero.mpr hKhat_pd.det_pos.ne'),
      Matrix.one_mulVec]
  have hfeat : ∀ t a,
      ⟪qnnInitFeatureMap arch m (contexts t a) θ₀, θStarScaled⟫_ℝ = h (contexts t a) := by
    intro t a
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hrow : (qnnInitFeatureMap arch m (contexts t a) θ₀).ofLp = Φᵀ (t, a) := by
      ext r
      simp [Φ]
    simp only [star_trivial, hrow]
    rw [dotProduct_comm]
    change (Φᵀ *ᵥ (Φ *ᵥ w)) (t, a) = h (contexts t a)
    rw [Matrix.mulVec_mulVec, ← hgram, hKhat_mul_w]
  refine ⟨θStar, ?_, ?_, ?_⟩
  · intro t a
    have hfa := hfeat t a
    have hgrad_rel : qnnInitFeatureMap arch m (contexts t a) θ₀ =
        (1 / Real.sqrt (arch.kernelNorm m)) • qnnModelGrad arch m (contexts t a) θ₀ := by
      ext r
      simp [qnnInitFeatureMap_apply]
    rw [hgrad_rel, real_inner_smul_left, ← hscaled_eq, real_inner_smul_right] at hfa
    rwa [← mul_assoc, one_div_mul_cancel hsqrt_pos.ne', one_mul] at hfa
  · intro t a
    rw [hscaled_eq]
    exact hfeat t a
  · have hnorm_sq : arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀)‖ ^ 2 = ‖θStarScaled‖ ^ 2 := by
      have h1 : ‖θStarScaled‖ ^ 2 =
          (Real.sqrt (arch.kernelNorm m) * ‖WithLp.toLp 2 (θStar - θ₀)‖) ^ 2 := by
        rw [← hscaled_eq, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      rw [h1, mul_pow, Real.sq_sqrt hNK_pos.le]
    have hθ_sq : ‖θStarScaled‖ ^ 2 = selfNormDesignNormSq Khat hVec := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (Φ *ᵥ w) ⬝ᵥ (Φ *ᵥ w) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← hgram,
        hKhat_mul_w, selfNormDesignNormSq_eq_dotProduct]
    have hle : selfNormDesignNormSq Khat hVec ≤ selfNormDesignNormSq ((1 / 2 : ℝ) • Kbar) hVec :=
      selfNormDesignNormSq_le_of_le hB_pd hloew hVec
    have hhalf : selfNormDesignNormSq ((1 / 2 : ℝ) • Kbar) hVec =
        2 * selfNormDesignNormSq Kbar hVec := by
      rw [selfNormDesignNormSq_eq_dotProduct, smul_half_inv_eq hk.posDef, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, selfNormDesignNormSq_eq_dotProduct]
    linarith

/-- Centered first-order Taylor realizability (`sn-article.tex`, Assumption `ass:zero_output` and
Lemma `lemma:realizable`): since `qnnCenteredOutput arch m θ₀ x θ₀ = 0`, the parameter `θ*`
constructed in `lemma_realizable_det` satisfies
`qnnCenteredOutput arch m θ₀ (contexts t a) θ₀ + ⟪∇_θ f(x_{t,a}; θ₀), θ* - θ₀⟫ = h(x_{t,a})`. -/
theorem lemma_realizable_det_centered {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {m : ℕ} (hm : 0 < m)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : Fin (arch.numParams m) → ℝ)
    (hfrob : ‖qnnEmpiricalGram arch m contexts θ₀ - kernelGramMatrix kLim contexts‖ ≤
      lam0 / 2) :
    ∃ θStar : Fin (arch.numParams m) → ℝ,
      (∀ t a, qnnCenteredOutput arch m θ₀ (contexts t a) θ₀ +
          ⟪qnnModelGrad arch m (contexts t a) θ₀, WithLp.toLp 2 (θStar - θ₀)⟫_ℝ =
        h (contexts t a)) ∧
      (∀ t a, ⟪qnnInitFeatureMap arch m (contexts t a) θ₀,
          Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀)⟫_ℝ =
        h (contexts t a)) ∧
      arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀)‖ ^ 2 ≤
        2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
          (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) := by
  obtain ⟨θStar, hgrad, hfeat, hnorm⟩ := lemma_realizable_det harch hm hk h θ₀ hfrob
  refine ⟨θStar, fun t a ↦ ?_, hfeat, hnorm⟩
  rw [qnnCenteredOutput_self, zero_add]
  exact hgrad t a

end Realizability

section ConfidenceAndRegret

private lemma measurable_qnnEmpiricalGram_sub_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) (m : ℕ)
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} (hθ₀ : Measurable[ℱ 0] θ₀) :
    Measurable (fun ω ↦
      ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖) := by
  have hθ : Measurable θ₀ := hθ₀.mono (ℱ.le 0) le_rfl
  have heq : (fun ω ↦
      ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖) =
      fun ω ↦ (∑ i : Fin T × Fin K, ∑ j : Fin T × Fin K,
        ‖qnnEmpiricalGram arch m contexts (θ₀ ω) i j -
          kernelGramMatrix kLim contexts i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    ext ω
    rw [Matrix.frobenius_norm_def]
    simp [Matrix.sub_apply]
  rw [heq]
  refine (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_).pow_const _
  have hent : Measurable (fun ω ↦
      qnnEmpiricalGram arch m contexts (θ₀ ω) i j - kernelGramMatrix kLim contexts i j) := by
    have hk : Measurable (fun θ ↦ qnnEmpiricalGram arch m contexts θ i j) := by
      simp only [qnnEmpiricalGram_def, kernelGramMatrix_apply, qnnEmpiricalKernel_def]
      exact measurable_empiricalQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
        (arch.circuit m (contexts i.1 i.2)) (arch.circuit m (contexts j.1 j.2))
        (harch.obs_symmetric m)
    exact (hk.comp hθ).sub measurable_const
  exact hent.norm.pow_const 2

private lemma measureReal_inter_ge_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {a b : ℝ}
    (ha : P.real Aᶜ ≤ a) (hb : P.real Bᶜ ≤ b) :
    1 - (a + b) ≤ P.real (A ∩ B) := by
  have huniv : (1 : ℝ) ≤ P.real (A ∩ B) + P.real (Aᶜ ∪ Bᶜ) := by
    have hset : (A ∩ B) ∪ (Aᶜ ∪ Bᶜ) = Set.univ := by
      ext ω
      simp [or_iff_not_imp_left, not_and]
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real ((A ∩ B) ∪ (Aᶜ ∪ Bᶜ)) := by rw [hset]
      _ ≤ P.real (A ∩ B) + P.real (Aᶜ ∪ Bᶜ) := measureReal_union_le _ _
  have hcompl : P.real (Aᶜ ∪ Bᶜ) ≤ a + b :=
    (measureReal_union_le Aᶜ Bᶜ).trans (add_le_add ha hb)
  linarith

/-- **Self-normalized confidence ellipsoid on a realizable event** (`sn-article.tex`,
Lemma `lem:selfnorm`): given a high-probability event `goodRealizable` on which
`‖K̂(θ₀) - K̄‖_F ≤ λ₀ / 2` with `P.real goodRealizable ≥ 1 - δ_conc`, together with
`2 * hᵀ K̄⁻¹ h ≤ S ^ 2` and `0 < δ_alg`, with probability at least `1 - (δ_conc + δ_alg)` there
exists a linearizing parameter vector `θ*` satisfying `N_K(m) * ‖θ* - θ₀‖² ≤ S ^ 2` and
the ridge confidence ellipsoid bound simultaneously for all `t ≤ T`. -/
theorem lem_selfnorm_on_goodEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {noise rewards : ℕ → Ω → ℝ} {nu : ℝ}
    (hmodel : IsBanditRewardModel ℱ P arch m contexts h actions θ₀ noise rewards nu)
    (hact : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t))
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    {S : ℝ} (hS : 0 ≤ S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    {delta_conc delta_alg : ℝ} (hdelta_alg : 0 < delta_alg)
    (goodRealizable : Set Ω)
    (hgood : ∀ ω ∈ goodRealizable,
      ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤ lam0 / 2)
    (hgood_prob : 1 - delta_conc ≤ P.real goodRealizable) :
    1 - (delta_conc + delta_alg) ≤ P.real {ω | ∃ θStar : Fin (arch.numParams m) → ℝ,
      (∀ t a, ⟪qnnModelGrad arch m (contexts t a) (θ₀ ω),
          WithLp.toLp 2 (θStar - θ₀ ω)⟫_ℝ = h (contexts t a)) ∧
      arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 ≤ S ^ 2 ∧
      ∀ t : ℕ, t ≤ T →
        Real.sqrt (selfNormPrimalNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)
          (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω -
            Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀ ω))) ≤
          qntkUCBRadius arch m contexts actions θ₀ lam nu delta_alg S t ω} := by
  set V : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ := lam • 1
  have hV : V.PosDef := Matrix.PosDef.one.smul hlam
  set X := banditFeatureSeq arch m contexts actions θ₀
  have hX : StronglyAdapted ℱ X :=
    stronglyAdapted_banditFeatureSeq harch m contexts hmodel.theta0_measurable hact
  set E : Set Ω := {ω |
    ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ ≤ lam0 / 2}
  have hE_meas : MeasurableSet E :=
    (measurable_qnnEmpiricalGram_sub_norm harch m kLim contexts hmodel.theta0_measurable)
      measurableSet_Iic
  have hE_prob : 1 - delta_conc ≤ P.real E :=
    hgood_prob.trans (measureReal_mono fun ω hω ↦ hgood ω hω)
  have hEc : P.real Eᶜ ≤ delta_conc := by
    have hsum : P.real E + P.real Eᶜ = 1 := by
      rw [← measureReal_union (disjoint_compl_right) hE_meas.compl, Set.union_compl_self,
        probReal_univ]
    linarith
  set G₀ : Set Ω := {ω | ∀ n : ℕ,
    Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
      (selfNormWeightedSum X noise n ω)) ≤
      selfNormConfidenceRadius nu delta_alg 0 V (selfNormDesignMatrix V X n ω)}
  have hG₀c : P.real G₀ᶜ ≤ delta_alg := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hmodel.noise_subgaussian hdelta_alg)
    simp only [G₀, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨n, hn⟩ := hω
    rw [← selfNormConfidenceRadius_eq_sqrt_add nu delta_alg 0 hV.det_pos
      (selfNormDesignMatrix_det_pos hV X n ω) hdelta_alg, add_zero] at hn
    refine ⟨n, ?_⟩
    by_contra! hle
    exact hn.not_ge (Real.sqrt_le_sqrt hle)
  refine (measureReal_inter_ge_of_compl_le hEc hG₀c).trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hE_ω, hG₀_ω⟩
  obtain ⟨θStar, hgrad, hfeat, hnorm⟩ := lemma_realizable_det harch hm hk h (θ₀ ω) hE_ω
  have hNK_pos : 0 < arch.kernelNorm m := harch.kernelNorm_pos m hm
  set θStarScaled : EuclideanSpace ℝ (Fin (arch.numParams m)) :=
    Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - θ₀ ω)
  have hnorm_S : arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 ≤ S ^ 2 :=
    hnorm.trans hS_ge
  have hscaled_norm_sq : ‖θStarScaled‖ ^ 2 ≤ S ^ 2 := by
    have hsq : ‖θStarScaled‖ ^ 2 = arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - θ₀ ω)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hNK_pos.le]
    linarith
  have hscaled_norm : ‖θStarScaled‖ ≤ S := by
    have hsqrt := Real.sqrt_le_sqrt hscaled_norm_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hS] at hsqrt
  refine ⟨θStar, hgrad, hnorm_S, fun t ht ↦ ?_⟩
  have hY : ∀ i < t, rewards i ω = ⟪θStarScaled, X i ω⟫_ℝ + noise i ω := fun i hi ↦ by
    have hiT : i < T := lt_of_lt_of_le hi ht
    have hX_eq : X i ω = qnnInitFeatureMap arch m (contexts ⟨i, hiT⟩ (actions ω ⟨i, hiT⟩))
        (θ₀ ω) :=
      banditFeatureSeq_of_lt arch m contexts actions θ₀ hiT ω
    rw [hX_eq, real_inner_comm, hfeat ⟨i, hiT⟩ (actions ω ⟨i, hiT⟩)]
    exact hmodel.reward_eq ⟨i, hiT⟩ ω
  have hdet := sqrt_selfNormPrimalNormSq_ridgeEstimate_smul_one_sub_le hlam X rewards noise t ω
    θStarScaled hY
  have hG₀_t := hG₀_ω t
  simp only [selfNormConfidenceRadius_apply, add_zero] at hG₀_t
  dsimp only [V, X] at hG₀_t
  dsimp only [X] at hdet
  have hB : Real.sqrt lam * ‖θStarScaled‖ ≤ Real.sqrt lam * S :=
    mul_le_mul_of_nonneg_left hscaled_norm (Real.sqrt_nonneg _)
  rw [qntkUCBRadius_def, selfNormConfidenceRadius_apply, qntkUCBDesignMatrix_def,
    qntkUCBEstimateOffset_def]
  exact hdet.trans (add_le_add hG₀_t hB)

/-- **Instantaneous regret bound** (`sn-article.tex`, Lemma `lem:inst`): on the confidence event at
round `t : Fin T`, when `λ ≥ max 1 (S⁻¹ ^ 2)` with `0 < S`, `0 < λ`, `0 ≤ ν`, and rewards
`h(x) ∈ [0, 1]`, the instantaneous regret relative to any arm `optArm t` satisfies
`h(x_{t, optArm t}) - h(x_{t, a_t}) ≤ 2 β_{t-1} min(‖φ(x_{t, a_t})‖_{Z_{t-1}⁻¹}, 1)`.
(Holds for any reference arm `optArm t`, generalizing the optimal-arm hypothesis.) -/
theorem lem_inst {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {d T K : ℕ} {arch : QNNArchitecture d} {m : ℕ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {rewards : ℕ → Ω → ℝ} {lam nu delta S : ℝ}
    (hlam : 0 < lam) (hnu : 0 ≤ nu) (hS : 0 < S)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam)
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (optArm : Fin T → Fin K)
    (hpolicy : IsQNTKUCBPolicy ℱ arch m contexts actions θ₀ rewards lam nu delta S)
    (t : Fin T) (ω : Ω)
    (hconf : ∃ θStarScaled : EuclideanSpace ℝ (Fin (arch.numParams m)),
      (∀ a : Fin K, h (contexts t a) =
        ⟪qnnInitFeatureMap arch m (contexts t a) (θ₀ ω), θStarScaled⟫_ℝ) ∧
      Real.sqrt (selfNormPrimalNormSq
        (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
        (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t.val ω -
          θStarScaled)) ≤
        qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t.val ω) :
    h (contexts t (optArm t)) - h (contexts t (actions ω t)) ≤
      2 * qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t.val ω *
        min (Real.sqrt (selfNormDesignNormSq
          (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
          (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω)))) 1 := by
  obtain ⟨θStarScaled, hreal, hell⟩ := hconf
  set Z := qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω
  set β := qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t.val ω
  have hZ : Z.PosDef := by
    dsimp only [Z]
    rw [qntkUCBDesignMatrix_def]
    exact selfNormDesignMatrix_posDef (Matrix.PosDef.one.smul hlam) _ t.val ω
  have hci : ∀ a : Fin K,
      |qntkUCBPredReward arch m contexts actions θ₀ rewards lam t.val (contexts t a) ω -
          h (contexts t a)| ≤
        qntkUCBWidth arch m contexts actions θ₀ lam nu delta S t.val (contexts t a) ω := by
    intro a
    set φ := qnnInitFeatureMap arch m (contexts t a) (θ₀ ω)
    rw [qntkUCBPredReward_def, hreal a, ← inner_sub_right]
    refine (abs_inner_le_sqrt_selfNormDesignNormSq_mul_sqrt_selfNormPrimalNormSq
      hZ φ _).trans ?_
    rw [qntkUCBWidth_def, mul_comm β]
    exact mul_le_mul_of_nonneg_left hell (Real.sqrt_nonneg _)
  have hupper_opt : h (contexts t (optArm t)) ≤
      qntkUCBScore arch m contexts actions θ₀ rewards lam nu delta S t.val
        (contexts t (optArm t)) ω := by
    have h1 := (abs_sub_le_iff.mp (hci (optArm t))).2
    rw [qntkUCBScore_def]
    linarith
  have hlower_act :
      qntkUCBPredReward arch m contexts actions θ₀ rewards lam t.val
          (contexts t (actions ω t)) ω -
        qntkUCBWidth arch m contexts actions θ₀ lam nu delta S t.val
          (contexts t (actions ω t)) ω ≤
      h (contexts t (actions ω t)) := by
    have h1 := (abs_sub_le_iff.mp (hci (actions ω t))).1
    linarith
  have hopt_score :
      qntkUCBScore arch m contexts actions θ₀ rewards lam nu delta S t.val
          (contexts t (optArm t)) ω ≤
        qntkUCBScore arch m contexts actions θ₀ rewards lam nu delta S t.val
          (contexts t (actions ω t)) ω :=
    hpolicy.arm_argmax ω t (optArm t)
  have hwidth_bd : h (contexts t (optArm t)) - h (contexts t (actions ω t)) ≤
      2 * β * Real.sqrt (selfNormDesignNormSq Z
        (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω))) := by
    have h2 : h (contexts t (optArm t)) - h (contexts t (actions ω t)) ≤
        2 * qntkUCBWidth arch m contexts actions θ₀ lam nu delta S t.val
          (contexts t (actions ω t)) ω := by
      rw [qntkUCBScore_def] at hupper_opt
      simp_rw [qntkUCBScore_def] at hopt_score
      linarith
    rwa [qntkUCBWidth_def, ← mul_assoc] at h2
  have hβ_ge_one : 1 ≤ β := by
    have hSinv_le : S⁻¹ ≤ Real.sqrt lam := by
      have hsq : S⁻¹ ^ 2 ≤ lam := (le_max_right 1 _).trans hlam_ge
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (inv_pos.mpr hS).le] at hsqrt
    have hmul_one : 1 ≤ Real.sqrt lam * S := by
      calc (1 : ℝ) = S⁻¹ * S := (inv_mul_cancel₀ hS.ne').symm
        _ ≤ Real.sqrt lam * S := mul_le_mul_of_nonneg_right hSinv_le hS.le
    have hβ_eq := qntkUCBRadius_eq arch m contexts actions θ₀ lam hnu delta S t.val ω
    have hnn : 0 ≤ nu * Real.sqrt (Real.log (Z.det / (lam • (1 : Matrix (Fin (arch.numParams m))
        (Fin (arch.numParams m)) ℝ)).det) + 2 * Real.log (1 / delta)) := by
      positivity
    change β = _ at hβ_eq
    linarith
  have hunit_bd : h (contexts t (optArm t)) - h (contexts t (actions ω t)) ≤ 1 := by
    linarith [(hh (contexts t (optArm t))).2, (hh (contexts t (actions ω t))).1]
  set s := Real.sqrt (selfNormDesignNormSq Z
    (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω)))
  rcases le_total s 1 with hs1 | h1s
  · rwa [min_eq_left hs1]
  · rw [min_eq_right h1s, mul_one]
    linarith

/-- **Elliptical potential lemma for QNTK-UCB** (`sn-article.tex`, Lemma `lem:elliptical`):
for `0 < λ`,
`∑ t : Fin T, min ‖φ(x_{t, a_t})‖_{Z_t⁻¹}² 1 ≤ 2 log (det Z_T / det (λ I))`. -/
theorem lem_elliptical {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (actions : Ω → Fin T → Fin K) (θ₀ : Ω → Fin (arch.numParams m) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (ω : Ω) :
    ∑ t : Fin T, min (selfNormDesignNormSq
        (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
        (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω))) 1 ≤
      2 * Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
        (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) := by
  have hsum : (∑ t : Fin T, min (selfNormDesignNormSq
        (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t.val ω)
        (qnnInitFeatureMap arch m (contexts t (actions ω t)) (θ₀ ω))) 1) =
      ∑ i ∈ Finset.range T, min (selfNormDesignNormSq
        (selfNormDesignMatrix (lam • 1) (banditFeatureSeq arch m contexts actions θ₀) i ω)
        (banditFeatureSeq arch m contexts actions θ₀ i ω)) 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [qntkUCBDesignMatrix_def, banditFeatureSeq_of_lt arch m contexts actions θ₀ t.isLt ω]
  rw [hsum, qntkUCBDesignMatrix_def]
  exact sum_min_selfNormDesignNormSq_one_le (Matrix.PosDef.one.smul hlam)
    (banditFeatureSeq arch m contexts actions θ₀) T ω

end ConfidenceAndRegret

section LogDetBound

private lemma qntkUCBDesignMatrix_le_smul_one_add_featureGram {Ω : Type*} {d T K : ℕ}
    (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (actions : Ω → Fin T → Fin K) (θ₀ : Ω → Fin (arch.numParams m) → ℝ)
    (lam : ℝ) (ω : Ω) :
    qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω ≤
      lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ) +
        (Matrix.of fun (r : Fin (arch.numParams m)) (i : Fin T × Fin K) ↦
            (qnnInitFeatureMap arch m (contexts i.1 i.2) (θ₀ ω)).ofLp r) *
          (Matrix.of fun (r : Fin (arch.numParams m)) (i : Fin T × Fin K) ↦
            (qnnInitFeatureMap arch m (contexts i.1 i.2) (θ₀ ω)).ofLp r)ᵀ := by
  set Φ : Matrix (Fin (arch.numParams m)) (Fin T × Fin K) ℝ :=
    Matrix.of fun r i ↦ (qnnInitFeatureMap arch m (contexts i.1 i.2) (θ₀ ω)).ofLp r
  set M : Fin T → Fin K → Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ :=
    fun t a ↦ Matrix.vecMulVec (qnnInitFeatureMap arch m (contexts t a) (θ₀ ω)).ofLp
      (qnnInitFeatureMap arch m (contexts t a) (θ₀ ω)).ofLp
  have hM_psd : ∀ t a, (M t a).PosSemidef := fun t a ↦ by
    simpa only [Pi.star_def, star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star
        (qnnInitFeatureMap arch m (contexts t a) (θ₀ ω)).ofLp
  have hZ_eq : qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω =
      lam • 1 + ∑ t : Fin T, M t (actions ω t) := by
    rw [qntkUCBDesignMatrix_def, selfNormDesignMatrix_def, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [banditFeatureSeq_of_lt arch m contexts actions θ₀ t.isLt ω]
  have hGram_eq : Φ * Φᵀ = ∑ t : Fin T, ∑ a : Fin K, M t a := by
    have hprod : Φ * Φᵀ = ∑ i : Fin T × Fin K, M i.1 i.2 := by
      ext r s
      simp only [Φ, M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hprod, Fintype.sum_prod_type]
  rw [hZ_eq, hGram_eq, Matrix.le_iff]
  have hdiff : lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ) +
        (∑ t : Fin T, ∑ a : Fin K, M t a) - (lam • 1 + ∑ t : Fin T, M t (actions ω t)) =
      ∑ t : Fin T, ∑ a ∈ Finset.univ.erase (actions ω t), M t a := by
    have hsub : ∀ t : Fin T, (∑ a : Fin K, M t a) - M t (actions ω t) =
        ∑ a ∈ Finset.univ.erase (actions ω t), M t a := fun t ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun a ↦ M t a) (Finset.mem_univ (actions ω t))]
      abel
    calc lam • 1 + (∑ t : Fin T, ∑ a : Fin K, M t a) -
          (lam • 1 + ∑ t : Fin T, M t (actions ω t))
        = ∑ t : Fin T, ((∑ a : Fin K, M t a) - M t (actions ω t)) := by
          rw [Finset.sum_sub_distrib]; abel
      _ = ∑ t : Fin T, ∑ a ∈ Finset.univ.erase (actions ω t), M t a :=
          Finset.sum_congr rfl fun t _ ↦ hsub t
  rw [hdiff]
  exact Matrix.posSemidef_sum _ fun t _ ↦
    Matrix.posSemidef_sum _ fun a _ ↦ hM_psd t a

private lemma frobenius_norm_inv_le_sqrt_card_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : N.PosDef) (h1N : (1 : Matrix ι ι ℝ) ≤ N) :
    ‖N⁻¹‖ ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  have h1N' : (1 : ℝ) • (1 : Matrix ι ι ℝ) ≤ N := by simpa only [one_smul] using h1N
  have hcol : ∀ j : ι, ∑ i : ι, (N⁻¹ i j) ^ 2 ≤ 1 := fun j ↦ by
    set e : EuclideanSpace ℝ ι := EuclideanSpace.basisFun ι ℝ j
    set u : EuclideanSpace ℝ ι := N⁻¹.toEuclideanLin e
    have hu_eq : ∀ i : ι, u.ofLp i = N⁻¹ i j := fun i ↦ by
      dsimp only [u, e]
      rw [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
      simp [Matrix.mulVec, dotProduct]
    have hnorm_u : ‖u‖ ^ 2 = ∑ i : ι, (N⁻¹ i j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hu_eq i]
    have hnorm_le_primal : ‖u‖ ^ 2 ≤ selfNormPrimalNormSq N u := by
      have hsub : 0 ≤ selfNormPrimalNormSq (N - 1) u :=
        selfNormPrimalNormSq_nonneg (Matrix.le_iff.mp h1N) u
      have hlin : selfNormPrimalNormSq (N - 1) u =
          selfNormPrimalNormSq N u - selfNormPrimalNormSq 1 u := by
        simp only [selfNormPrimalNormSq_apply, map_sub, LinearMap.sub_apply, inner_sub_right]
      have h1u : selfNormPrimalNormSq (1 : Matrix ι ι ℝ) u = ‖u‖ ^ 2 := by
        simpa only [one_smul, one_mul] using selfNormPrimalNormSq_smul_one 1 u
      linarith
    have hprimal_eq : selfNormPrimalNormSq N u = selfNormDesignNormSq N e :=
      selfNormPrimalNormSq_inv_toEuclideanLin hN e
    have hdual_le : selfNormDesignNormSq N e ≤ 1 := by
      have hle := selfNormDesignNormSq_le_of_smul_one_le zero_lt_one h1N' e
      have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun ι ℝ).orthonormal.norm_eq_one j
      simpa [he_norm] using hle
    linarith
  have hsq : ‖N⁻¹‖ ^ 2 ≤ (Fintype.card ι : ℝ) := by
    have hfrob : ‖N⁻¹‖ ^ 2 = ∑ j : ι, ∑ i : ι, (N⁻¹ i j) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
        Finset.sum_comm]
      simp
    rw [hfrob]
    calc ∑ j : ι, ∑ i : ι, (N⁻¹ i j) ^ 2
        ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (Fintype.card ι : ℝ) := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma posDef_one_sub_smul_add_smul {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B).PosDef := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using hA
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using hB
    · exact (hA.smul (sub_pos.mpr ht1)).add (hB.smul ht0)

private lemma continuousOn_trace_inv_mul_segment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn (fun t : ℝ ↦ Matrix.trace ((A + t • (B - A))⁻¹ * (B - A))) (Icc 0 1) := by
  intro t ht
  have hseg : ∀ s : ℝ, A + s • (B - A) = (1 - s) • A + s • B := fun s ↦ by module
  have hdet : (A + t • (B - A)).det ≠ 0 := by
    rw [hseg]
    exact (posDef_one_sub_smul_add_smul hA hB ht).det_pos.ne'
  have hpath : ContinuousAt (fun s : ℝ ↦ A + s • (B - A)) t :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hinv : ContinuousAt (fun s : ℝ ↦ (A + s • (B - A))⁻¹) t :=
    (continuousAt_matrix_inv (A + t • (B - A))
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp
        (f := fun s : ℝ ↦ A + s • (B - A)) hpath
  exact (continuous_id.matrix_trace.continuousAt.comp
    (hinv.mul continuousAt_const)).continuousWithinAt

/-- **QNTK log-determinant bound (unnormalized)** (`sn-article.tex`, Lemma `lem:logdet-qntk`,
Eq. `eq:logdet-main`):
`log (det Z_T / det (λ I)) ≤ log det (I + λ⁻¹ K̄) + (√(TK) / λ) * ‖K̂ - K̄‖_F`. -/
theorem lem_logdet_qntk_raw {Ω : Type*} {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    (hKpsd : (kernelGramMatrix kLim contexts).PosSemidef)
    (actions : Ω → Fin T → Fin K) (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (ω : Ω) :
    Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
        (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) ≤
      Real.log (1 + (1 / lam) • kernelGramMatrix kLim contexts).det +
        (Real.sqrt ((T * K : ℕ) : ℝ) / lam) *
          ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ := by
  have hNK_pos : 0 < arch.kernelNorm m := harch.kernelNorm_pos m hm
  set Φ : Matrix (Fin (arch.numParams m)) (Fin T × Fin K) ℝ :=
    Matrix.of fun r i ↦ (qnnInitFeatureMap arch m (contexts i.1 i.2) (θ₀ ω)).ofLp r
  set Kbar := kernelGramMatrix kLim contexts
  set Khat := qnnEmpiricalGram arch m contexts (θ₀ ω)
  set Δ := Khat - Kbar
  set V : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ := lam • 1
  have hV : V.PosDef := Matrix.PosDef.one.smul hlam
  set Z := qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω
  have hZ_pd : Z.PosDef := by
    dsimp only [Z]
    rw [qntkUCBDesignMatrix_def]
    exact selfNormDesignMatrix_posDef hV _ T ω
  have hKhat_psd : Khat.PosSemidef := qnnEmpiricalGram_posSemidef arch m hNK_pos.le contexts (θ₀ ω)
  have hgram : Khat = Φᵀ * Φ := by
    ext i j
    dsimp only [Khat]
    rw [qnnEmpiricalGram_def, kernelGramMatrix_apply,
      ← inner_qnnInitFeatureMap_eq_qnnEmpiricalKernel arch m hNK_pos.le,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Φ, Matrix.transpose_apply, Matrix.of_apply, star_trivial]
    exact mul_comm _ _
  have hZ_le : Z ≤ V + Φ * Φᵀ := qntkUCBDesignMatrix_le_smul_one_add_featureGram arch m _ _ _ _ _
  have hdet_le : Z.det ≤ (V + Φ * Φᵀ).det := hZ_pd.posSemidef.det_le_det hZ_le
  have hfac : V + Φ * Φᵀ = V * (1 + (1 / lam) • (Φ * Φᵀ)) := by
    dsimp only [V]
    rw [Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul, mul_one_div_cancel hlam.ne', one_smul]
  have hsylv : (1 + (1 / lam) • (Φ * Φᵀ)).det = (1 + (1 / lam) • Khat).det := by
    rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm ((1 / lam) • Φ) Φᵀ, Matrix.mul_smul,
      ← hgram]
  have hratio_le : Z.det / V.det ≤ (1 + (1 / lam) • Khat).det := by
    rw [← hsylv, div_le_iff₀ hV.det_pos, mul_comm _ V.det, ← Matrix.det_mul, ← hfac]
    exact hdet_le
  have hratio_pos : 0 < Z.det / V.det := div_pos hZ_pd.det_pos hV.det_pos
  have hlog_le_khat : Real.log (Z.det / V.det) ≤ Real.log (1 + (1 / lam) • Khat).det :=
    Real.log_le_log hratio_pos hratio_le
  set A : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ := 1 + (1 / lam) • Kbar
  set B : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ := 1 + (1 / lam) • Khat
  have hA : A.PosDef := Matrix.PosDef.one.add_posSemidef (hKpsd.smul (by positivity))
  have hB : B.PosDef := Matrix.PosDef.one.add_posSemidef (hKhat_psd.smul (by positivity))
  have hlogdet := Matrix.log_det_sub_eq_integral_trace_of_posDef hA hB
  have hBA : B - A = (1 / lam) • Δ := by
    dsimp only [A, B, Δ]
    rw [add_sub_add_left_eq_sub, ← smul_sub]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      Matrix.trace ((A + t • (B - A))⁻¹ * (B - A)) ≤
        (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * ‖Δ‖ := by
    intro t ht
    set N := A + t • (B - A)
    have hseg : N = (1 - t) • A + t • B := by dsimp only [N]; module
    have hN_pd : N.PosDef := by
      rw [hseg]
      exact posDef_one_sub_smul_add_smul hA hB ht
    have h1N : (1 : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ) ≤ N := by
      have hN_eq : N = 1 + (1 / lam) • ((1 - t) • Kbar + t • Khat) := by
        rw [hseg]
        dsimp only [A, B]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
        have h1t : (1 - t) • (1 : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ) + t • 1 = 1 := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [add_add_add_comm, h1t]
        congr 1
        rw [mul_comm (1 - t) (1 / lam), mul_comm t (1 / lam)]
      rw [Matrix.le_iff, hN_eq, add_sub_cancel_left]
      exact ((hKpsd.smul (sub_nonneg.mpr ht.2)).add (hKhat_psd.smul ht.1)).smul (by positivity)
    have hinv_norm : ‖N⁻¹‖ ≤ Real.sqrt ((T * K : ℕ) : ℝ) := by
      have hcard := frobenius_norm_inv_le_sqrt_card_of_one_le hN_pd h1N
      simpa only [Fintype.card_prod, Fintype.card_fin] using hcard
    have htr_eq : Matrix.trace (N⁻¹ * (B - A)) = (1 / lam) * ⟪N⁻¹, Δ⟫_ℝ := by
      rw [hBA, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        show (N⁻¹)ᵀ = N⁻¹ from by simpa using hN_pd.posSemidef.inv.isHermitian.eq]
    rw [htr_eq]
    calc (1 / lam) * ⟪N⁻¹, Δ⟫_ℝ
        ≤ (1 / lam) * |⟪N⁻¹, Δ⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (1 / lam) * (‖N⁻¹‖ * ‖Δ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm N⁻¹ Δ) (by positivity)
      _ ≤ (1 / lam) * (Real.sqrt ((T * K : ℕ) : ℝ) * ‖Δ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg Δ)) (by positivity)
      _ = (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * ‖Δ‖ := by ring
  have hint_lhs :
      IntervalIntegrable (fun t : ℝ ↦ Matrix.trace ((A + t • (B - A))⁻¹ * (B - A))) volume 0 1 :=
    (continuousOn_trace_inv_mul_segment hA hB).intervalIntegrable_of_Icc zero_le_one
  have hint_le :
      (∫ t in (0 : ℝ)..1, Matrix.trace ((A + t • (B - A))⁻¹ * (B - A))) ≤
        (Real.sqrt ((T * K : ℕ) : ℝ) / lam) * ‖Δ‖ := by
    have hm := intervalIntegral.integral_mono_on zero_le_one hint_lhs
      intervalIntegrable_const hbound
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hm
  linarith

/-- **QNTK log-determinant bound via quantum effective dimension** (`sn-article.tex`,
Lemma `lem:logdet-qntk`): adding `0 < T` and `0 < K`,
`log (det Z_T / det (λ I)) ≤ d̃_q(λ) * log(1 + TK / λ) + (√(TK) / λ) * ‖K̂ - K̄‖_F`. -/
theorem lem_logdet_qntk {Ω : Type*} {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) {m : ℕ} (hm : 0 < m) (hT : 0 < T) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    (hKpsd : (kernelGramMatrix kLim contexts).PosSemidef)
    (actions : Ω → Fin T → Fin K) (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (ω : Ω) :
    Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam T ω).det /
        (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) ≤
      quantumEffectiveDim kLim contexts lam * Real.log (1 + ((T * K : ℕ) : ℝ) / lam) +
        (Real.sqrt ((T * K : ℕ) : ℝ) / lam) *
          ‖qnnEmpiricalGram arch m contexts (θ₀ ω) - kernelGramMatrix kLim contexts‖ := by
  rw [← log_det_one_add_smul_kernelGramMatrix_eq hT hK hlam kLim contexts]
  exact lem_logdet_qntk_raw harch hm hlam hKpsd actions θ₀ ω

end LogDetBound

end Papers.arxiv_2601_02870

end
