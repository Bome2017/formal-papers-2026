module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2607_13382.ChristoffelSampling

import PaperLib.Analysis.Matrix.EffectiveRank
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Finite-Candidate Residual-Christoffel Sampling, Ridge Regularization, and Sampler Design

Formalizes the finite-candidate discrete residual-Christoffel probability mass function, inverse
sampling weights, conditional target Grams and quadrature specializations, ridge-regularized
residual-Christoffel scores and finite effective dimension, and the unified finite-candidate
residual-Christoffel sampling design of Linghu and Wang (2026) under
standard Lean axioms.

## Main declarations

- Finite-candidate target Grams & sampler: `candidateScoreSum`, `candidateGram`,
  `trace_candidateGram`, `systemCandidateGram`, `trace_systemCandidateGram`, `finitePoolWeight`,
  `candidateScoreSum_nonneg`, `candidateGram_quadrature_eq_one`,
  `systemCandidateGram_quadrature_eq_one`, `finitePoolPMF`, `finitePoolSampleMeasure`,
  `l2_opNorm_finitePool_summand_le`, `integral_empiricalWhitenedGram_finitePoolSampleMeasure`,
  `integral_systemEmpiricalWhitenedGram_finitePoolSampleMeasure`.
- Ridge residual-Christoffel & effective dimension: `ridgeResidualChristoffel`,
  `ridgeWhiteningMatrix`, `isSymm_ridgeWhiteningMatrix`, `finiteEffectiveDim`,
  `systemRidgeChristoffel`, `systemRidgeChristoffel_eq_sum`, `ridgeCandidateScoreSum`,
  `ridgeCandidateGram`, `ridgeResidualChristoffel_nonneg`,
  `ridgeResidualChristoffel_eq_zero_iff`, `ridgeWhiteningMatrix_mul_transpose`,
  `ridgeWhiteningMatrix_eq_inv_sqrt`, `ridgeResidualChristoffel_eq_norm_sq`,
  `finiteEffectiveDim_nonneg`, `finiteEffectiveDim_le_card`, `trace_ridgeCandidateGram`,
  `integral_ridgeEmpiricalGram_finitePoolSampleMeasure`, `integral_ridgeResidualChristoffel`.
- Finite-candidate sampler design: `ChristoffelDesign`,
  `algChristoffelRank`, `algChristoffelScore`, `algChristoffelTruncated`, `algChristoffelRidge`,
  `algChristoffel`, `algChristoffel_isProbabilityMeasure_and_sum_probs`,
  `algSystemChristoffelRank`, `algSystemChristoffelScore`, `algSystemChristoffel`,
  `algSystemChristoffel_isProbabilityMeasure_and_sum_probs`.

## Source correspondence

Section 3 (`\label{sec:algorithms}`, lines 370–437) and Algorithm 1 (`\label{alg:christoffel}`,
`algorithm_christoffel.tex`) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:finite-pool-probability}`–`\eqref{eq:ridge-christoffel-score}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Finite-Candidate Target Grams and Discrete Residual-Christoffel Sampler -/

section Helpers

open scoped Matrix.Norms.L2Operator

private noncomputable def matrixMulTraceCLM {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (A * B).trace
      map_add' := fun _ _ ↦ by simp only [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply] }
    ((Fintype.card (Fin m) : ℝ) * ‖B‖) fun A ↦
      calc ‖(A * B).trace‖ ≤ (Fintype.card (Fin m) : ℝ) * ‖A * B‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm _
        _ ≤ (Fintype.card (Fin m) : ℝ) * (‖A‖ * ‖B‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul A B) (Nat.cast_nonneg _)
        _ = (Fintype.card (Fin m) : ℝ) * ‖B‖ * ‖A‖ := by ring

private lemma vecMulVec_transpose_mulVec {m r : ℕ} (T : Matrix (Fin m) (Fin r) ℝ) (v : Fin m → ℝ) :
    Matrix.vecMulVec (Tᵀ *ᵥ v) (Tᵀ *ᵥ v) = Tᵀ * Matrix.vecMulVec v v * T := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_vecMulVec_mul {m : ℕ} (v : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.vecMulVec v v * B).trace = v ⬝ᵥ B *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma guardedDiv_nonneg {c k : ℝ} {N : ℕ} (hc : 0 ≤ c) (hk : 0 ≤ k) :
    0 ≤ (if k = 0 then 0 else c / ((N : ℝ) * k)) := by
  split_ifs
  exacts [le_rfl, div_nonneg hc (mul_nonneg (Nat.cast_nonneg _) hk)]

private lemma guardedDiv_mul_le {c k : ℝ} {N : ℕ} (hc : 0 ≤ c) :
    (if k = 0 then 0 else c / ((N : ℝ) * k)) * k ≤ c / (N : ℝ) := by
  by_cases hk0 : k = 0
  · rw [hk0, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), zero_mul]
    exact div_nonneg hc (Nat.cast_nonneg _)
  · by_cases hN : (N : ℝ) = 0
    · simp [hN]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk0 h),
      show c / ((N : ℝ) * k) * k = c / (N : ℝ) by field_simp [hN, hk0]]

private lemma integral_sum_eval_pi {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N r : ℕ} {f : X → Matrix (Fin r) (Fin r) ℝ} (hf : Integrable f ν) :
    ∫ idx : Fin N → X, ∑ i : Fin N, f (idx i) ∂(Measure.pi fun _ : Fin N ↦ ν) =
      (N : ℝ) • ∫ x, f x ∂ν := by
  have hterm (i : Fin N) :
      Integrable (fun idx : Fin N → X ↦ f (idx i)) (Measure.pi fun _ : Fin N ↦ ν) ∧
      ∫ idx : Fin N → X, f (idx i) ∂(Measure.pi fun _ : Fin N ↦ ν) = ∫ x, f x ∂ν := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) i
    refine ⟨(integrable_map_measure (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
        (measurable_pi_apply i).aemeasurable).mp (hmp.map_eq.symm ▸ hf), ?_⟩
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        (hmp.map_eq.symm ▸ hf.aestronglyMeasurable), hmp.map_eq]
  rw [integral_finsetSum _ fun i _ ↦ (hterm i).1]
  simp_rw [fun i ↦ (hterm i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]

end Helpers

section FiniteCandidatePool

open scoped Matrix.Norms.L2Operator

section

variable {d s M P : ℕ} (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))

/-- Finite-candidate score normalizer `S_P = ∑ q, ϖ_q K(z_q)`. -/
def candidateScoreSum (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∑ q : Fin P, ϖ q * K (z q)

theorem candidateScoreSum_def (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    candidateScoreSum ϖ z K = ∑ q : Fin P, ϖ q * K (z q) := by rfl

/-- Finite-candidate target Gram `H_P = ∑ q, ϖ_q ψ^⊥(z_q) ψ^⊥(z_q)^⊤`. -/
noncomputable def candidateGram (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  empiricalWhitenedGram G r ψ z ϖ

theorem candidateGram_def (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    candidateGram ϖ z G r ψ = empiricalWhitenedGram G r ψ z ϖ := by rfl

/-- Trace identity `H_P.trace = S_P`. -/
theorem trace_candidateGram (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    (candidateGram ϖ z G r ψ).trace = candidateScoreSum ϖ z (residualChristoffel G r ψ) := by
  rw [candidateGram_def, empiricalWhitenedGram_def, Matrix.trace_sum, candidateScoreSum_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, residualChristoffel_eq_sum_sq]
  congr 1; simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq]

/-- System finite-candidate target Gram `H_{P,sys} = ∑ q, ϖ_q T_r^⊤ Ψ(z_q)^⊤ Ψ(z_q) T_r`. -/
noncomputable def systemCandidateGram (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  systemEmpiricalWhitenedGram G r Ψ z ϖ

theorem systemCandidateGram_def (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) :
    systemCandidateGram ϖ z G r Ψ = systemEmpiricalWhitenedGram G r Ψ z ϖ := by rfl

/-- System trace identity `H_{P,sys}.trace = S_{P,sys}`. -/
theorem trace_systemCandidateGram (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) :
    (systemCandidateGram ϖ z G r Ψ).trace = candidateScoreSum ϖ z (systemChristoffel G r Ψ) := by
  rw [systemCandidateGram_def, trace_systemEmpiricalWhitenedGram, candidateScoreSum_def]

/-- Finite-candidate sampling weight `ω(q) = S_P / (N K(z_q))` (guarded at `K(z_q) = 0`). -/
noncomputable def finitePoolWeight (K : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) (q : Fin P) : ℝ :=
  if K (z q) = 0 then 0 else candidateScoreSum ϖ z K / ((N : ℝ) * K (z q))

theorem finitePoolWeight_def (K : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) (q : Fin P) :
    finitePoolWeight ϖ z K N q =
      if K (z q) = 0 then 0 else candidateScoreSum ϖ z K / ((N : ℝ) * K (z q)) := by rfl

end

section

variable {d s M Q P : ℕ}

/-- `candidateScoreSum ϖ z K` is nonnegative whenever `ϖ q ≥ 0` and `K (z q) ≥ 0`. -/
theorem candidateScoreSum_nonneg {ϖ : Fin P → ℝ} (hϖ : ∀ q, 0 ≤ ϖ q)
    {z : Fin P → EuclideanSpace ℝ (Fin d)} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ q, 0 ≤ K (z q)) : 0 ≤ candidateScoreSum ϖ z K :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (hϖ q) (hK q)

section

variable {r : ℕ} (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ} (hwQ : ∀ q, 0 ≤ wQ q)
  (hr1 : 1 ≤ r) (hrM : r ≤ M)

/-- When `(ϖ, z) = (wQ, xQ)` is the reference quadrature used for whitening, `H_P = I_r` and
`S_P = r`. -/
theorem candidateGram_quadrature_eq_one (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (hpos : 0 < eigenval0 (posSemidef_quadratureGram xQ hwQ ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    candidateGram wQ xQ (quadratureGram xQ wQ ψ) r ψ = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      candidateScoreSum wQ xQ (residualChristoffel (quadratureGram xQ wQ ψ) r ψ) = (r : ℝ) := by
  let G := quadratureGram xQ wQ ψ
  let T := whiteningMatrix G r
  have hI : candidateGram wQ xQ G r ψ = 1 := by
    have hHP : candidateGram wQ xQ G r ψ = Tᵀ * G * T := by
      rw [candidateGram_def, empiricalWhitenedGram_def]
      conv_rhs => enter [1, 2]; dsimp only [G]
      rw [quadratureGram_def, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, whitenedResidual_def, vecMulVec_transpose_mulVec]
    exact hHP.trans (transpose_whiteningMatrix_mul_gram_mul
      (posSemidef_quadratureGram xQ hwQ ψ) hr1 hrM hpos)
  exact ⟨hI, by rw [← trace_candidateGram, hI, Matrix.trace_one, Fintype.card_fin]⟩

/-- When `(ϖ, z) = (wQ, xQ)` is the reference quadrature used for system whitening,
`H_{P,sys} = I_r` and `S_{P,sys} = r`. -/
theorem systemCandidateGram_quadrature_eq_one
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (hpos : 0 < eigenval0 (posSemidef_systemQuadratureGram xQ hwQ Ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    systemCandidateGram wQ xQ (systemQuadratureGram xQ wQ Ψ) r Ψ = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      candidateScoreSum wQ xQ (systemChristoffel (systemQuadratureGram xQ wQ Ψ) r Ψ) = (r : ℝ) := by
  let G := systemQuadratureGram xQ wQ Ψ
  let T := whiteningMatrix G r
  have hI : systemCandidateGram wQ xQ G r Ψ = 1 := by
    have hHP : systemCandidateGram wQ xQ G r Ψ = Tᵀ * G * T := by
      rw [systemCandidateGram_def, systemEmpiricalWhitenedGram_def]
      conv_rhs => enter [1, 2]; dsimp only [G]
      rw [systemQuadratureGram_def, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, T]
    exact hHP.trans (transpose_whiteningMatrix_mul_gram_mul
      (posSemidef_systemQuadratureGram xQ hwQ Ψ) hr1 hrM hpos)
  exact ⟨hI, by rw [← trace_systemCandidateGram, hI, Matrix.trace_one, Fintype.card_fin]⟩

end

section FinitePoolPMF

variable (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
  (K : EuclideanSpace ℝ (Fin d) → ℝ) (hϖ : ∀ q, 0 ≤ ϖ q) (hK : ∀ q, 0 ≤ K (z q))
  (hSP : 0 < candidateScoreSum ϖ z K)

/-- Finite-candidate sampling probability mass function `π_q = ϖ_q K(z_q) / S_P`. -/
noncomputable def finitePoolPMF : PMF (Fin P) :=
  PMF.ofFintype (fun q ↦ ENNReal.ofReal (ϖ q * K (z q) / candidateScoreSum ϖ z K)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ div_nonneg (mul_nonneg (hϖ q) (hK q)) hSP.le),
      ← Finset.sum_div, ← candidateScoreSum_def, div_self hSP.ne', ENNReal.ofReal_one])

@[simp, grind =]
theorem finitePoolPMF_apply (q : Fin P) :
    finitePoolPMF ϖ z K hϖ hK hSP q = ENNReal.ofReal (ϖ q * K (z q) / candidateScoreSum ϖ z K) := by
  simp [finitePoolPMF]

theorem finitePoolPMF_toReal (q : Fin P) :
    (finitePoolPMF ϖ z K hϖ hK hSP q).toReal = ϖ q * K (z q) / candidateScoreSum ϖ z K := by
  rw [finitePoolPMF_apply, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hϖ q) (hK q)) hSP.le)]

/-- I.i.d. `N`-sample product measure on `Fin N → Fin P` from `finitePoolPMF`. -/
noncomputable def finitePoolSampleMeasure (N : ℕ) : Measure (Fin N → Fin P) :=
  Measure.pi fun _ : Fin N ↦ (finitePoolPMF ϖ z K hϖ hK hSP).toMeasure

theorem finitePoolSampleMeasure_def (N : ℕ) : finitePoolSampleMeasure ϖ z K hϖ hK hSP N =
    Measure.pi fun _ : Fin N ↦ (finitePoolPMF ϖ z K hϖ hK hSP).toMeasure := by rfl

instance instIsProbabilityMeasureFinitePoolSampleMeasure (N : ℕ) :
    IsProbabilityMeasure (finitePoolSampleMeasure ϖ z K hϖ hK hSP N) := by
  rw [finitePoolSampleMeasure_def]; infer_instance

end FinitePoolPMF

theorem finitePoolWeight_nonneg {ϖ : Fin P → ℝ} (hϖ : ∀ s, 0 ≤ ϖ s)
    (z : Fin P → EuclideanSpace ℝ (Fin d)) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ s, 0 ≤ K (z s)) (N : ℕ) (q : Fin P) : 0 ≤ finitePoolWeight ϖ z K N q :=
  guardedDiv_nonneg (candidateScoreSum_nonneg hϖ hK) (hK q)

section

variable (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ)
  (N : ℕ) {q : Fin P}

theorem finitePoolWeight_of_pos (hq : 0 < K (z q)) :
    finitePoolWeight ϖ z K N q = candidateScoreSum ϖ z K / ((N : ℝ) * K (z q)) := by
  rw [finitePoolWeight_def, ite_eq_right_iff]; exact fun h ↦ False.elim (hq.ne' h)

@[simp, grind =]
theorem finitePoolWeight_of_eq_zero (hq : K (z q) = 0) :
    finitePoolWeight ϖ z K N q = 0 := by
  rw [finitePoolWeight_def, ite_eq_left_iff]; exact fun h ↦ False.elim (h hq)

end

/-- Spectral-norm bound `‖ω(q) ψ^⊥(z_q) ψ^⊥(z_q)^⊤‖ ≤ S_P / N` for finite-candidate rows. -/
theorem l2_opNorm_finitePool_summand_le (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) {ϖ : Fin P → ℝ} (hϖ : ∀ s, 0 ≤ ϖ s)
    (z : Fin P → EuclideanSpace ℝ (Fin d)) (N : ℕ) (q : Fin P) :
    ‖finitePoolWeight ϖ z (residualChristoffel G r ψ) N q •
        Matrix.vecMulVec (whitenedResidual G r ψ (z q)) (whitenedResidual G r ψ (z q))‖ ≤
      candidateScoreSum ϖ z (residualChristoffel G r ψ) / (N : ℝ) := by
  have hwt := finitePoolWeight_nonneg hϖ z (fun s ↦ residualChristoffel_nonneg G r ψ (z s)) N q
  have htr : (Matrix.vecMulVec (whitenedResidual G r ψ (z q))
      (whitenedResidual G r ψ (z q))).trace = residualChristoffel G r ψ (z q) := by
    rw [residualChristoffel_eq_sum_sq]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq]
  rw [norm_smul, Real.norm_of_nonneg hwt]
  refine (mul_le_mul_of_nonneg_left
    ((Matrix.posSemidef_vecMulVec_self_star _).l2_opNorm_le_trace.trans_eq htr) hwt).trans ?_
  rw [finitePoolWeight_def]
  exact guardedDiv_mul_le
    (candidateScoreSum_nonneg hϖ (fun s ↦ residualChristoffel_nonneg G r ψ (z s)))

private lemma integral_sum_eval_finitePoolSampleMeasure {r N : ℕ}
    (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hϖ : ∀ q, 0 ≤ ϖ q) (hK : ∀ q, 0 ≤ K (z q)) (hSP : 0 < candidateScoreSum ϖ z K)
    (hN : 1 ≤ N) (Mmat : Fin P → Matrix (Fin r) (Fin r) ℝ) (hzero : ∀ q, K (z q) = 0 → Mmat q = 0) :
    ∫ idx : Fin N → Fin P, ∑ i : Fin N, finitePoolWeight ϖ z K N (idx i) • Mmat (idx i)
      ∂(finitePoolSampleMeasure ϖ z K hϖ hK hSP N) = ∑ q : Fin P, ϖ q • Mmat q := by
  let p := finitePoolPMF ϖ z K hϖ hK hSP
  have hg_int : Integrable (fun q ↦ finitePoolWeight ϖ z K N q • Mmat q) p.toMeasure := by
    have : IsFiniteMeasure p.toMeasure := inferInstance
    exact Integrable.of_finite
  rw [finitePoolSampleMeasure_def, integral_sum_eval_pi hg_int, PMF.integral_eq_sum]
  have hterm (q : Fin P) :
      (p q).toReal • (finitePoolWeight ϖ z K N q • Mmat q) = ((N : ℝ)⁻¹) • (ϖ q • Mmat q) := by
    rw [finitePoolPMF_toReal]
    by_cases hKq : K (z q) = 0
    · simp only [hKq, hzero q hKq, mul_zero, zero_div, smul_zero]
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [finitePoolWeight_of_pos ϖ z K N ((hK q).lt_of_ne' hKq), smul_smul]
      congr 1; field_simp [hSP.ne', hN0, hKq]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.smul_sum, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

section

variable {r N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (ϖ : Fin P → ℝ)
  (z : Fin P → EuclideanSpace ℝ (Fin d)) (hϖ : ∀ q, 0 ≤ ϖ q) (hN : 1 ≤ N)

include hN

/-- Scalar finite-candidate unbiasedness: conditional on the candidate pool and whitening map,
`E[empiricalWhitenedGram ...] = H_P`. -/
theorem integral_empiricalWhitenedGram_finitePoolSampleMeasure
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (hSP : 0 < candidateScoreSum ϖ z (residualChristoffel G r ψ)) :
    ∫ idx, empiricalWhitenedGram G r ψ (fun i ↦ z (idx i))
        (fun i ↦ finitePoolWeight ϖ z (residualChristoffel G r ψ) N (idx i))
      ∂(finitePoolSampleMeasure ϖ z (residualChristoffel G r ψ) hϖ
        (fun q ↦ residualChristoffel_nonneg G r ψ (z q)) hSP N) = candidateGram ϖ z G r ψ := by
  simp_rw [empiricalWhitenedGram_def]
  rw [candidateGram_def, empiricalWhitenedGram_def]
  exact integral_sum_eval_finitePoolSampleMeasure ϖ z (residualChristoffel G r ψ) hϖ
    (fun q ↦ residualChristoffel_nonneg G r ψ (z q)) hSP hN
    (fun q ↦ Matrix.vecMulVec (whitenedResidual G r ψ (z q)) (whitenedResidual G r ψ (z q)))
    (fun q hq ↦ by rw [(residualChristoffel_eq_zero_iff G r ψ (z q)).mp hq, Matrix.vecMulVec_zero])

/-- System finite-candidate unbiasedness: conditional on the candidate pool and whitening map,
`E[systemEmpiricalWhitenedGram ...] = H_{P,sys}`. -/
theorem integral_systemEmpiricalWhitenedGram_finitePoolSampleMeasure
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (hSP : 0 < candidateScoreSum ϖ z (systemChristoffel G r Ψ)) :
    ∫ idx, systemEmpiricalWhitenedGram G r Ψ (fun i ↦ z (idx i))
        (fun i ↦ finitePoolWeight ϖ z (systemChristoffel G r Ψ) N (idx i))
      ∂(finitePoolSampleMeasure ϖ z (systemChristoffel G r Ψ) hϖ
        (fun q ↦ systemChristoffel_nonneg G r Ψ (z q)) hSP N) = systemCandidateGram ϖ z G r Ψ := by
  simp_rw [systemEmpiricalWhitenedGram_def]
  rw [systemCandidateGram_def, systemEmpiricalWhitenedGram_def]
  exact integral_sum_eval_finitePoolSampleMeasure ϖ z (systemChristoffel G r Ψ) hϖ
    (fun q ↦ systemChristoffel_nonneg G r Ψ (z q)) hSP hN
    (fun q ↦ (whiteningMatrix G r)ᵀ * (Ψ (z q))ᵀ * Ψ (z q) * whiteningMatrix G r)
    (fun q hq ↦ by
      rw [show (whiteningMatrix G r)ᵀ * (Ψ (z q))ᵀ * Ψ (z q) * whiteningMatrix G r =
          (Ψ (z q) * whiteningMatrix G r)ᵀ * (Ψ (z q) * whiteningMatrix G r) by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc],
        (systemChristoffel_eq_zero_iff G r Ψ (z q)).mp hq, Matrix.transpose_zero, Matrix.zero_mul])

end

end

end FiniteCandidatePool

/-! ### 2. Ridge Residual-Christoffel Score, Effective Dimension, and Sampler Design -/

section RidgeAndChristoffelDesign

open scoped Matrix.Norms.L2Operator

section

variable {d s M P : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ)

/-- Ridge-regularized residual-Christoffel score `K_{M,γ}(x) = ψ(x)^⊤ (G + γ I_M)^{-1} ψ(x)`. -/
noncomputable def ridgeResidualChristoffel (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ψ x ⬝ᵥ (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ ψ x

theorem ridgeResidualChristoffel_def (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ridgeResidualChristoffel G γ ψ x =
    ψ x ⬝ᵥ (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ ψ x := by rfl

/-- Ridge whitening matrix `T_γ = (G + γ I_M)^{-1/2}`. -/
noncomputable def ridgeWhiteningMatrix : Matrix (Fin M) (Fin M) ℝ :=
  CFC.sqrt (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹

theorem ridgeWhiteningMatrix_def :
    ridgeWhiteningMatrix G γ = CFC.sqrt (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ := by rfl

/-- `ridgeWhiteningMatrix G γ` is symmetric. -/
theorem isSymm_ridgeWhiteningMatrix : (ridgeWhiteningMatrix G γ).IsSymm := by
  rw [ridgeWhiteningMatrix_def, Matrix.IsSymm]
  have hpsd := Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹)
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    using hpsd.isHermitian

/-- Ridge effective dimension `d_eff^G(γ) = tr(G (G + γ I_M)^{-1})`. -/
noncomputable def finiteEffectiveDim : ℝ := (G * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹).trace

theorem finiteEffectiveDim_def :
    finiteEffectiveDim G γ = (G * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹).trace := by rfl

/-- System ridge residual-Christoffel score `tr(Ψ(x) (G + γ I_M)^{-1} Ψ(x)^⊤)`. -/
noncomputable def systemRidgeChristoffel (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Ψ x * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ * (Ψ x)ᵀ).trace

theorem systemRidgeChristoffel_def (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : systemRidgeChristoffel G γ Ψ x =
    (Ψ x * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ * (Ψ x)ᵀ).trace := by rfl

/-- `systemRidgeChristoffel` equals the sum of the scalar ridge scores over equation rows. -/
theorem systemRidgeChristoffel_eq_sum (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : systemRidgeChristoffel G γ Ψ x =
    ∑ j : Fin s, ridgeResidualChristoffel G γ (fun y ↦ Ψ y j) x := by
  rw [systemRidgeChristoffel_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ridgeResidualChristoffel_def, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Ridge finite-pool score normalizer `S_{P,γ} = ∑ q, ϖ_q K_{M,γ}(z_q)`. -/
noncomputable def ridgeCandidateScoreSum (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) : ℝ :=
  candidateScoreSum ϖ z (ridgeResidualChristoffel G γ ψ)

theorem ridgeCandidateScoreSum_def (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) : ridgeCandidateScoreSum G γ ϖ z ψ =
    candidateScoreSum ϖ z (ridgeResidualChristoffel G γ ψ) := by rfl

/-- Ridge finite-candidate target Gram `H_{P,γ} = ∑ q, ϖ_q (T_γ^⊤ ψ(z_q)) (T_γ^⊤ ψ(z_q))^⊤`. -/
noncomputable def ridgeCandidateGram (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ∑ q : Fin P, ϖ q • Matrix.vecMulVec ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z q))
    ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z q))

theorem ridgeCandidateGram_def (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) : ridgeCandidateGram G γ ϖ z ψ = ∑ q : Fin P,
    ϖ q • Matrix.vecMulVec ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z q))
      ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z q)) := by rfl

end

section

variable {d M P : ℕ}

private lemma posDef_add_smul_one {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) {γ : ℝ}
    (hγ : 0 < γ) : (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef := by
  rw [add_comm]; exact (Matrix.PosDef.one.smul hγ).add_posSemidef hG

section

variable {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) {γ : ℝ} (hγ : 0 < γ)

include hG hγ

/-- `ridgeResidualChristoffel G γ ψ x ≥ 0` when `G.PosSemidef` and `0 < γ`. -/
theorem ridgeResidualChristoffel_nonneg (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ridgeResidualChristoffel G γ ψ x := by
  rw [ridgeResidualChristoffel_def]
  simpa only [star_trivial] using
    (posDef_add_smul_one hG hγ).inv.posSemidef.dotProduct_mulVec_nonneg (ψ x)

/-- `ridgeResidualChristoffel G γ ψ x = 0 ↔ ψ x = 0` when `G.PosSemidef` and `0 < γ`. -/
theorem ridgeResidualChristoffel_eq_zero_iff (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ridgeResidualChristoffel G γ ψ x = 0 ↔ ψ x = 0 := by
  rw [ridgeResidualChristoffel_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hpos := (posDef_add_smul_one hG hγ).inv.dotProduct_mulVec_pos hne
  rw [star_trivial] at hpos; linarith

/-- Exact factorization `T_γ T_γ^⊤ = (G + γ I_M)^{-1}` when `G.PosSemidef` and `0 < γ`. -/
theorem ridgeWhiteningMatrix_mul_transpose :
    ridgeWhiteningMatrix G γ * (ridgeWhiteningMatrix G γ)ᵀ =
      (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ := by
  rw [(isSymm_ridgeWhiteningMatrix G γ).eq, ridgeWhiteningMatrix_def]
  exact CFC.sqrt_mul_sqrt_self _ (posDef_add_smul_one hG hγ).inv.posSemidef.nonneg

/-- `ridgeWhiteningMatrix G γ = (CFC.sqrt (G + γ • 1))⁻¹` when `G.PosSemidef` and `0 < γ`. -/
theorem ridgeWhiteningMatrix_eq_inv_sqrt :
    ridgeWhiteningMatrix G γ = (CFC.sqrt (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)))⁻¹ :=
  (posDef_add_smul_one hG hγ).posSemidef.inv_sqrt.symm

/-- `K_{M,γ}(x) = ‖T_γ^⊤ ψ(x)‖_2^2` when `G.PosSemidef` and `0 < γ`. -/
theorem ridgeResidualChristoffel_eq_norm_sq (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ridgeResidualChristoffel G γ ψ x =
      ‖WithLp.toLp 2 ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x)‖ ^ 2 := by
  rw [ridgeResidualChristoffel_def, ← ridgeWhiteningMatrix_mul_transpose hG hγ,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- `0 ≤ finiteEffectiveDim G γ` whenever `G.PosSemidef` and `0 < γ`. -/
theorem finiteEffectiveDim_nonneg : 0 ≤ finiteEffectiveDim G γ :=
  Matrix.PosSemidef.trace_mul_nonneg hG (posDef_add_smul_one hG hγ).inv.posSemidef

/-- `finiteEffectiveDim G γ ≤ M` whenever `G.PosSemidef` and `0 < γ`. -/
theorem finiteEffectiveDim_le_card : finiteEffectiveDim G γ ≤ (M : ℝ) := by
  let A := G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)
  have hA := posDef_add_smul_one hG hγ
  have hdiff : ((A - G) * A⁻¹).trace ≥ 0 := Matrix.PosSemidef.trace_mul_nonneg
    (show (A - G).PosSemidef by simpa [A] using Matrix.PosSemidef.one.smul hγ.le) hA.inv.posSemidef
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.trace_one, Fintype.card_fin] at hdiff
  change 0 ≤ (M : ℝ) - finiteEffectiveDim G γ at hdiff; linarith

/-- Trace identity `tr(H_{P,γ}) = S_{P,γ}` when `G.PosSemidef` and `0 < γ`. -/
theorem trace_ridgeCandidateGram (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    (ridgeCandidateGram G γ ϖ z ψ).trace = ridgeCandidateScoreSum G γ ϖ z ψ := by
  rw [ridgeCandidateGram_def, Matrix.trace_sum, ridgeCandidateScoreSum_def, candidateScoreSum_def]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Matrix.trace_smul, smul_eq_mul, ridgeResidualChristoffel_eq_norm_sq hG hγ,
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq]

/-- Conditional unbiasedness of the ridge finite-candidate sampler. -/
theorem integral_ridgeEmpiricalGram_finitePoolSampleMeasure {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (ϖ : Fin P → ℝ)
    (z : Fin P → EuclideanSpace ℝ (Fin d)) (hϖ : ∀ q, 0 ≤ ϖ q)
    (hSP : 0 < ridgeCandidateScoreSum G γ ϖ z ψ) (hN : 1 ≤ N) :
    ∫ idx, ∑ i : Fin N, finitePoolWeight ϖ z (ridgeResidualChristoffel G γ ψ) N (idx i) •
        Matrix.vecMulVec ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z (idx i)))
          ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z (idx i)))
      ∂(finitePoolSampleMeasure ϖ z (ridgeResidualChristoffel G γ ψ) hϖ
        (fun q ↦ ridgeResidualChristoffel_nonneg hG hγ ψ (z q))
        (ridgeCandidateScoreSum_def G γ ϖ z ψ ▸ hSP) N) = ridgeCandidateGram G γ ϖ z ψ := by
  rw [ridgeCandidateGram_def]
  exact integral_sum_eval_finitePoolSampleMeasure ϖ z (ridgeResidualChristoffel G γ ψ) hϖ
    (fun q ↦ ridgeResidualChristoffel_nonneg hG hγ ψ (z q))
    (ridgeCandidateScoreSum_def G γ ϖ z ψ ▸ hSP) hN
    (fun q ↦ Matrix.vecMulVec ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z q))
      ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ (z q)))
    (fun q hq ↦ by
      rw [(ridgeResidualChristoffel_eq_zero_iff hG hγ ψ (z q)).mp hq,
        Matrix.mulVec_zero, Matrix.vecMulVec_zero])

end

/-- Normalization identity `∫ x, K_{M,γ}(x) dμ = d_eff^G(γ)` under `L²(μ)` regularity. -/
theorem integral_ridgeResidualChristoffel {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (γ : ℝ) :
    ∫ x, ridgeResidualChristoffel (residualGram ψ μ) γ ψ x ∂μ =
      finiteEffectiveDim (residualGram ψ μ) γ := by
  let G := residualGram ψ μ
  let B := (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹
  have htr (x : EuclideanSpace ℝ (Fin d)) :
      ridgeResidualChristoffel G γ ψ x = matrixMulTraceCLM B (Matrix.vecMulVec (ψ x) (ψ x)) := by
    rw [ridgeResidualChristoffel_def]; exact (trace_vecMulVec_mul (ψ x) B).symm
  rw [integral_congr_ae (ae_of_all _ htr),
    (matrixMulTraceCLM B).integral_comp_comm (integrable_vecMulVec_residual hψ),
    show (matrixMulTraceCLM B) (∫ x, Matrix.vecMulVec (ψ x) (ψ x) ∂μ) =
        (residualGram ψ μ * B).trace by rw [← residualGram_def]; rfl, ← finiteEffectiveDim_def]

end

/-- Finite-candidate residual-Christoffel sampling design: reference Gram, coefficient whitening
map, candidate scores/probabilities/weights, sampling law, and sampled point/weight maps. -/
@[ext]
structure ChristoffelDesign (d M P N mTr : ℕ) where
  /-- Reference residual Gram `G_Q`. -/
  refGram : Matrix (Fin M) (Fin M) ℝ
  /-- Coefficient whitening map (`T_r` or `T_γ`). -/
  coefMap : Matrix (Fin M) (Fin mTr) ℝ
  /-- Pointwise Christoffel scores `K_q` on the candidate pool. -/
  scores : Fin P → ℝ
  /-- Candidate score normalizing constant `S_P`. -/
  scoreSum : ℝ
  /-- Discrete candidate sampling probabilities `π_q`. -/
  probs : Fin P → ℝ
  /-- Inverse-Christoffel sampling weights `ω(q)`. -/
  poolWeights : Fin P → ℝ
  /-- Candidate sampling probability mass function. -/
  samplePMF : PMF (Fin P)
  /-- Product sampling law on `N` i.i.d. candidate draws. -/
  sampleMeasure : Measure (Fin N → Fin P)
  /-- Selected interior collocation points `x_i`. -/
  sampledPoints : (Fin N → Fin P) → Fin N → EuclideanSpace ℝ (Fin d)
  /-- Unnormalized interior sampling weights `ω_i`. -/
  sampledWeights : (Fin N → Fin P) → Fin N → ℝ
  /-- Probability-normalized interior weights `ω̄_i` for system assembly. -/
  normalizedSampleWeights : (Fin N → Fin P) → Fin N → ℝ

private noncomputable def mkChristoffelDesign {d M P mTr N : ℕ}
    (G : Matrix (Fin M) (Fin M) ℝ) (T : Matrix (Fin M) (Fin mTr) ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (hϖ : ∀ q, 0 ≤ ϖ q) (hK : ∀ q, 0 ≤ K (z q)) (hSP : 0 < candidateScoreSum ϖ z K) :
    ChristoffelDesign d M P N mTr :=
  { refGram := G, coefMap := T, scores := fun q ↦ K (z q), scoreSum := candidateScoreSum ϖ z K,
    probs := fun q ↦ ϖ q * K (z q) / candidateScoreSum ϖ z K,
    poolWeights := finitePoolWeight ϖ z K N, samplePMF := finitePoolPMF ϖ z K hϖ hK hSP,
    sampleMeasure := finitePoolSampleMeasure ϖ z K hϖ hK hSP N,
    sampledPoints := fun idx i ↦ z (idx i),
    sampledWeights := fun idx i ↦ finitePoolWeight ϖ z K N (idx i),
    normalizedSampleWeights := fun idx ↦
      normalizedWeights (fun i ↦ finitePoolWeight ϖ z K N (idx i)) }

section SamplerConstruction

variable {d M Q P : ℕ} (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
  (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (xQ : Fin Q → EuclideanSpace ℝ (Fin d))
  (wQ : Fin Q → ℝ)

/-- Retained coefficient dimension for the residual-Christoffel sampler: `gapAwareRank G_Q` when
`γ = 0`, else `M`. -/
noncomputable def algChristoffelRank (γ : ℝ) : ℕ :=
  if γ = 0 then gapAwareRank (quadratureGram xQ wQ (residualVector L φ)) else M

theorem algChristoffelRank_def (γ : ℝ) :
    algChristoffelRank L φ xQ wQ γ =
      if γ = 0 then gapAwareRank (quadratureGram xQ wQ (residualVector L φ)) else M := by rfl

/-- Pointwise Christoffel score used by the residual-Christoffel sampler (`K_M` when `γ = 0`,
`K_{M,γ}` when `γ > 0`). -/
noncomputable def algChristoffelScore (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let ψ := residualVector L φ
  let G := quadratureGram xQ wQ ψ
  if γ = 0 then residualChristoffel G (gapAwareRank G) ψ x else ridgeResidualChristoffel G γ ψ x

theorem algChristoffelScore_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    algChristoffelScore L φ xQ wQ γ x =
      let ψ := residualVector L φ
      let G := quadratureGram xQ wQ ψ
      if γ = 0 then residualChristoffel G (gapAwareRank G) ψ x
      else ridgeResidualChristoffel G γ ψ x := by rfl

section

variable (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d)) (N : ℕ)

/-- Finite-candidate residual-Christoffel sampling design in the rank-truncated branch (`γ = 0`). -/
noncomputable def algChristoffelTruncated (hϖ : ∀ q, 0 ≤ ϖ q)
    (hSP : 0 < candidateScoreSum ϖ z
      (residualChristoffel (quadratureGram xQ wQ (residualVector L φ))
        (gapAwareRank (quadratureGram xQ wQ (residualVector L φ))) (residualVector L φ))) :
    ChristoffelDesign d M P N (gapAwareRank (quadratureGram xQ wQ (residualVector L φ))) :=
  let ψ := residualVector L φ
  let G := quadratureGram xQ wQ ψ
  let r := gapAwareRank G
  mkChristoffelDesign G (whiteningMatrix G r) (residualChristoffel G r ψ) ϖ z hϖ
    (fun q ↦ residualChristoffel_nonneg G r ψ (z q)) hSP

@[simp, grind =]
theorem algChristoffelTruncated_scoreSum (hϖ : ∀ q, 0 ≤ ϖ q)
    (hSP : 0 < candidateScoreSum ϖ z
      (residualChristoffel (quadratureGram xQ wQ (residualVector L φ))
        (gapAwareRank (quadratureGram xQ wQ (residualVector L φ))) (residualVector L φ))) :
    (algChristoffelTruncated L φ xQ wQ ϖ z N hϖ hSP).scoreSum =
      candidateScoreSum ϖ z
        (residualChristoffel (quadratureGram xQ wQ (residualVector L φ))
          (gapAwareRank (quadratureGram xQ wQ (residualVector L φ))) (residualVector L φ)) := by
  rfl

/-- Finite-candidate residual-Christoffel sampling design in the ridge branch (`γ > 0`). -/
noncomputable def algChristoffelRidge (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 < γ)
    (hϖ : ∀ q, 0 ≤ ϖ q) (hSP : 0 < ridgeCandidateScoreSum
      (quadratureGram xQ wQ (residualVector L φ)) γ ϖ z (residualVector L φ)) :
    ChristoffelDesign d M P N M :=
  let ψ := residualVector L φ
  let G := quadratureGram xQ wQ ψ
  mkChristoffelDesign G (ridgeWhiteningMatrix G γ) (ridgeResidualChristoffel G γ ψ) ϖ z hϖ
    (fun q ↦ ridgeResidualChristoffel_nonneg (posSemidef_quadratureGram xQ hwQ ψ) hγ ψ (z q))
    (ridgeCandidateScoreSum_def G γ ϖ z ψ ▸ hSP)

@[simp, grind =]
theorem algChristoffelRidge_scoreSum (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 < γ)
    (hϖ : ∀ q, 0 ≤ ϖ q) (hSP : 0 < ridgeCandidateScoreSum
      (quadratureGram xQ wQ (residualVector L φ)) γ ϖ z (residualVector L φ)) :
    (algChristoffelRidge L φ xQ wQ ϖ z N γ hwQ hγ hϖ hSP).scoreSum =
      ridgeCandidateScoreSum (quadratureGram xQ wQ (residualVector L φ)) γ ϖ z
        (residualVector L φ) := by
  dsimp only [algChristoffelRidge, mkChristoffelDesign]
  rw [← ridgeCandidateScoreSum_def]

/-- Unified finite-candidate residual-Christoffel sampling design for `γ ≥ 0`. -/
noncomputable def algChristoffel (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 ≤ γ) (hϖ : ∀ q, 0 ≤ ϖ q)
    (hSP : 0 < candidateScoreSum ϖ z (algChristoffelScore L φ xQ wQ γ)) :
    ChristoffelDesign d M P N (algChristoffelRank L φ xQ wQ γ) :=
  let ψ := residualVector L φ
  let G := quadratureGram xQ wQ ψ
  let T : Matrix (Fin M) (Fin (algChristoffelRank L φ xQ wQ γ)) ℝ :=
    if h0 : γ = 0 then (whiteningMatrix G (gapAwareRank G)).reindex (Equiv.refl _)
        (finCongr (by rw [algChristoffelRank, ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)]))
    else (ridgeWhiteningMatrix G γ).reindex (Equiv.refl _)
        (finCongr (by rw [algChristoffelRank, ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)]))
  mkChristoffelDesign G T (algChristoffelScore L φ xQ wQ γ) ϖ z hϖ (fun q ↦ by
    dsimp only [algChristoffelScore]; split_ifs with h0
    exacts [residualChristoffel_nonneg G (gapAwareRank G) ψ (z q),
      ridgeResidualChristoffel_nonneg (posSemidef_quadratureGram xQ hwQ ψ)
        (hγ.lt_of_ne' h0) ψ (z q)]) hSP

@[simp, grind =]
theorem algChristoffel_scoreSum (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 ≤ γ)
    (hϖ : ∀ q, 0 ≤ ϖ q) (hSP : 0 < candidateScoreSum ϖ z (algChristoffelScore L φ xQ wQ γ)) :
    (algChristoffel L φ xQ wQ ϖ z N γ hwQ hγ hϖ hSP).scoreSum =
      candidateScoreSum ϖ z (algChristoffelScore L φ xQ wQ γ) := by
  rfl

/-- The residual-Christoffel design sampling law is a probability measure and its candidate
probabilities sum to `1`. -/
theorem algChristoffel_isProbabilityMeasure_and_sum_probs (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 ≤ γ)
    (hϖ : ∀ q, 0 ≤ ϖ q) (hSP : 0 < candidateScoreSum ϖ z (algChristoffelScore L φ xQ wQ γ)) :
    let des := algChristoffel L φ xQ wQ ϖ z N γ hwQ hγ hϖ hSP
    IsProbabilityMeasure des.sampleMeasure ∧ ∑ q : Fin P, des.probs q = 1 :=
  ⟨by dsimp only [algChristoffel, mkChristoffelDesign]; infer_instance, by
    dsimp only [algChristoffel, mkChristoffelDesign]
    rw [← Finset.sum_div, ← candidateScoreSum_def, div_self hSP.ne']⟩

end

end SamplerConstruction

section SystemSamplerConstruction

variable {d s M Q P : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
  (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) (wQ : Fin Q → ℝ)

/-- Nonnegativity of `systemRidgeChristoffel G γ Ψ x` when `G.PosSemidef` and `0 < γ`. -/
theorem systemRidgeChristoffel_nonneg {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ systemRidgeChristoffel G γ Ψ x := by
  rw [systemRidgeChristoffel_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ ridgeResidualChristoffel_nonneg hG hγ (fun y ↦ Ψ y j) x

/-- Retained coefficient dimension for the multi-equation system residual-Christoffel sampler:
`gapAwareRank G_Q` when `γ = 0`, else `M`. -/
noncomputable def algSystemChristoffelRank (γ : ℝ) : ℕ :=
  if γ = 0 then gapAwareRank (systemQuadratureGram xQ wQ Ψ) else M

theorem algSystemChristoffelRank_def (γ : ℝ) :
    algSystemChristoffelRank Ψ xQ wQ γ =
      if γ = 0 then gapAwareRank (systemQuadratureGram xQ wQ Ψ) else M := by rfl

/-- Pointwise system residual-Christoffel score (`K_{M,sys}` when `γ = 0`,
`systemRidgeChristoffel` when `γ > 0`). -/
noncomputable def algSystemChristoffelScore (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let G := systemQuadratureGram xQ wQ Ψ
  if γ = 0 then systemChristoffel G (gapAwareRank G) Ψ x else systemRidgeChristoffel G γ Ψ x

theorem algSystemChristoffelScore_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    algSystemChristoffelScore Ψ xQ wQ γ x =
      let G := systemQuadratureGram xQ wQ Ψ
      if γ = 0 then systemChristoffel G (gapAwareRank G) Ψ x
      else systemRidgeChristoffel G γ Ψ x := by rfl

/-- Unified multi-equation system finite-candidate residual-Christoffel sampling design for
`γ ≥ 0`. -/
noncomputable def algSystemChristoffel (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 ≤ γ) (hϖ : ∀ q, 0 ≤ ϖ q)
    (hSP : 0 < candidateScoreSum ϖ z (algSystemChristoffelScore Ψ xQ wQ γ)) :
    ChristoffelDesign d M P N (algSystemChristoffelRank Ψ xQ wQ γ) :=
  let G := systemQuadratureGram xQ wQ Ψ
  let T : Matrix (Fin M) (Fin (algSystemChristoffelRank Ψ xQ wQ γ)) ℝ :=
    if h0 : γ = 0 then (whiteningMatrix G (gapAwareRank G)).reindex (Equiv.refl _)
        (finCongr (by
          rw [algSystemChristoffelRank, ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)]))
    else (ridgeWhiteningMatrix G γ).reindex (Equiv.refl _)
        (finCongr (by
          rw [algSystemChristoffelRank, ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)]))
  mkChristoffelDesign G T (algSystemChristoffelScore Ψ xQ wQ γ) ϖ z hϖ (fun q ↦ by
    dsimp only [algSystemChristoffelScore]; split_ifs with h0
    exacts [systemChristoffel_nonneg G (gapAwareRank G) Ψ (z q),
      systemRidgeChristoffel_nonneg Ψ (posSemidef_systemQuadratureGram xQ hwQ Ψ)
        (hγ.lt_of_ne' h0) (z q)]) hSP

@[simp, grind =]
theorem algSystemChristoffel_scoreSum (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 ≤ γ) (hϖ : ∀ q, 0 ≤ ϖ q)
    (hSP : 0 < candidateScoreSum ϖ z (algSystemChristoffelScore Ψ xQ wQ γ)) :
    (algSystemChristoffel Ψ xQ wQ ϖ z N γ hwQ hγ hϖ hSP).scoreSum =
      candidateScoreSum ϖ z (algSystemChristoffelScore Ψ xQ wQ γ) := by
  rfl

/-- The multi-equation system residual-Christoffel design sampling law is a probability measure
and its candidate probabilities sum to `1`. -/
theorem algSystemChristoffel_isProbabilityMeasure_and_sum_probs (ϖ : Fin P → ℝ)
    (z : Fin P → EuclideanSpace ℝ (Fin d)) (N : ℕ) (γ : ℝ) (hwQ : ∀ q, 0 ≤ wQ q) (hγ : 0 ≤ γ)
    (hϖ : ∀ q, 0 ≤ ϖ q)
    (hSP : 0 < candidateScoreSum ϖ z (algSystemChristoffelScore Ψ xQ wQ γ)) :
    let des := algSystemChristoffel Ψ xQ wQ ϖ z N γ hwQ hγ hϖ hSP
    IsProbabilityMeasure des.sampleMeasure ∧ ∑ q : Fin P, des.probs q = 1 :=
  ⟨by dsimp only [algSystemChristoffel, mkChristoffelDesign]; infer_instance, by
    dsimp only [algSystemChristoffel, mkChristoffelDesign]
    rw [← Finset.sum_div, ← candidateScoreSum_def, div_self hSP.ne']⟩

end SystemSamplerConstruction

end RidgeAndChristoffelDesign

end Papers.arxiv_2607_13382
