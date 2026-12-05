module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.WeightStability
public import Papers.arxiv_2610_40070.Identifiability
public import PaperLib.Probability.Concentration.GaussianCovariance
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Asymptotic Estimation Error and Specification Error Decomposition

This module formalizes Section 4.1 (non-asymptotic estimation error) and Section 4.3
(specification error and estimation-specification decomposition) of
*Graphical Modeling from Marginal Information via Optimal Transport* (`arXiv:2610.40070v1`):

* Global Lipschitz constants `spectralLipschitzConst` (`L(\sigma_{\min}^2, \sigma_{\max}^2)`)
  and `estimationRateConst` (`K(\varepsilon, p, \delta_{\max})`), convexity of the spectral band
  `SpectralBandSet` in `SymTuple p d`, and the global Lipschitz estimate `lipschitz_graphSolMap`
  (`eq:Kset`, `eq:global-lipschitz`, `thm:nonasymptotic` Part 1).
* Sample covariance estimator `sampleCov` (`assum:sampling`, `eq:empirical_got`), matrix and tuple
  Frobenius-to-operator-norm bounds (`frobNorm_le_sqrt_card_mul_l2_opNorm`,
  `tupleFrobNorm_le_sqrt_card_mul_opNorm`), and the high-probability non-asymptotic estimation
  error bound `nonasymptotic_estimation_error` (`thm:nonasymptotic` Part 2, `eq:nonasymptotic`).
* Standard-axiom Case-1 disproof of the literal specification error bound (`eq:spec-error`,
  `cor:decomposition`) at `p = 5, d = 1, G = \top, \Sigma_i = 1, \varepsilon = 266/15` with
  equicorrelated `C_{\mathrm{true}}` (`not_specificationError_literal`,
  `not_specificationError_literal_forall`), together with both sharp repairs
  (`specificationError_bound_unconstrained`, `specificationError_bound_of_degree_le`) and
  corrected estimation-specification decompositions (`errorDecomposition_unconstrained`,
  `errorDecomposition_of_degree_le`).

## Main declarations

* `spectralLipschitzConst`, `estimationRateConst`, `convex_spectralBandSet_symTuple`,
  `spectralBandSet_symTuple_subset_posDefDomain`, `lipschitz_graphSolMap`
* `sampleCov`, `frobNorm_le_sqrt_card_mul_l2_opNorm`, `tupleFrobNorm_le_sqrt_card_mul_opNorm`,
  `nonasymptotic_estimation_error`
* `not_specificationError_literal`, `not_specificationError_literal_forall`,
  `specificationError_bound_unconstrained`, `specificationError_bound_of_degree_le`,
  `errorDecomposition_unconstrained`, `errorDecomposition_of_degree_le`

## Source correspondence

* Section 4.1 (`multimargins_main.tex:406-466`) and Appendix A.4 (`appendix.tex:548-570`):
  `assum:sampling`, `eq:empirical_got`, `eq:Kset`, `thm:nonasymptotic`, `eq:global-lipschitz`,
  `eq:nonasymptotic`.
* Section 4.3 (`multimargins_main.tex:501-535`): `eq:spec-error`, `cor:decomposition`.

## Formalization notes

* In `multimargins_main.tex:514,530`, `eq:spec-error` and `cor:decomposition` state the first
  specification bound using `\lambda_+` (`lambdaPlus p δMax σMaxSq ε`)
  evaluated at the graph's degree `\delta_{\max}`. This is false in general because
  `\underline{w}^{\mathrm{true}}` can have row-sum weight norm exceeding `\delta_{\max}`, so
  intermediate weights along the segment to `\mathbf{1}_E \otimes I_d` can violate the
  `\delta_{\max}` bound. See `not_specificationError_literal` and the sharp repairs
  `specificationError_bound_unconstrained` and `specificationError_bound_of_degree_le`.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace MatrixOrder ENNReal

public section

/-! ### Global Lipschitz Constant and Estimate (`eq:Kset`, `eq:global-lipschitz`) -/

/-- Global Lipschitz constant
`L(\sigma_{\min}^2, \sigma_{\max}^2) = (\lambda_+ / \sigma_{\min}^2)
\sqrt{1 + 2 \delta_{\max} \sigma_{\max}^2 / \varepsilon}` (`multimargins_main.tex:440`). -/
noncomputable def spectralLipschitzConst (p : ℕ) (δMax σMinSq σMaxSq ε : ℝ) : ℝ :=
  (lambdaPlus p δMax σMaxSq ε / σMinSq) * Real.sqrt (1 + 2 * δMax * σMaxSq / ε)

lemma spectralLipschitzConst_def (p : ℕ) (δMax σMinSq σMaxSq ε : ℝ) :
    spectralLipschitzConst p δMax σMinSq σMaxSq ε =
      (lambdaPlus p δMax σMaxSq ε / σMinSq) * Real.sqrt (1 + 2 * δMax * σMaxSq / ε) := by
  rfl

lemma spectralLipschitzConst_nonneg {p : ℕ} {δMax σMinSq σMaxSq ε : ℝ}
    (hσMin : 0 ≤ σMinSq) (hσMax : 0 ≤ σMaxSq) (hε : 0 ≤ ε) :
    0 ≤ spectralLipschitzConst p δMax σMinSq σMaxSq ε := by
  rw [spectralLipschitzConst_def]
  exact mul_nonneg (div_nonneg (lambdaPlus_nonneg hσMax hε) hσMin) (Real.sqrt_nonneg _)

/-- Estimation-rate constant `K(\varepsilon, p, \delta_{\max}) =
L(\frac{1}{2}\sigma_{\min}^2, 2\sigma_{\max}^2)` (`multimargins_main.tex:438`). -/
noncomputable def estimationRateConst (p : ℕ) (δMax σMinSq σMaxSq ε : ℝ) : ℝ :=
  spectralLipschitzConst p δMax (2⁻¹ * σMinSq) (2 * σMaxSq) ε

lemma estimationRateConst_def (p : ℕ) (δMax σMinSq σMaxSq ε : ℝ) :
    estimationRateConst p δMax σMinSq σMaxSq ε =
      spectralLipschitzConst p δMax (2⁻¹ * σMinSq) (2 * σMaxSq) ε := by
  rfl

lemma estimationRateConst_nonneg {p : ℕ} {δMax σMinSq σMaxSq ε : ℝ}
    (hσMin : 0 ≤ σMinSq) (hσMax : 0 ≤ σMaxSq) (hε : 0 ≤ ε) :
    0 ≤ estimationRateConst p δMax σMinSq σMaxSq ε :=
  spectralLipschitzConst_nonneg (by positivity) (by positivity) hε

private lemma posDef_of_spectralBand {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {σMinSq σMaxSq : ℝ} (hσMin : 0 < σMinSq) (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) :
    ∀ i : Fin p, (S i).PosDef := fun i ↦ by
  obtain ⟨hSymm, hLow, _⟩ := (mem_spectralBandSet_iff.mp hS) i
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have h0 := hLow.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h0
  exact lt_of_lt_of_le (mul_pos hσMin (by simpa using Matrix.dotProduct_star_self_pos_iff.mpr hx))
    h0

private lemma σMinSq_le_σMaxSq_of_spectralBand {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {σMinSq σMaxSq : ℝ}
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) : σMinSq ≤ σMaxSq := by
  obtain ⟨_, hLow, hHigh⟩ := (mem_spectralBandSet_iff.mp hS) ⟨0, hp⟩
  let e : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
  have h1 := hLow.dotProduct_mulVec_nonneg e
  have h2 := hHigh.dotProduct_mulVec_nonneg e
  have hee : star e ⬝ᵥ e = 1 := by
    rw [star_trivial, dotProduct,
      Finset.sum_eq_single ⟨0, hd⟩ (fun b _ hb ↦ by simp [e, hb]) (by simp)]
    simp [e]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hee, mul_one, sub_nonneg] at h1 h2
  linarith

/-- The spectral-band set `\mathcal{K}(\sigma_{\min}^2, \sigma_{\max}^2)` embedded in
`SymTuple p d` is convex (`multimargins_main.tex:429`). -/
theorem convex_spectralBandSet_symTuple (p d : ℕ) (σMinSq σMaxSq : ℝ) :
    Convex ℝ {S : SymTuple p d | (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq} := by
  intro U hU V hV a b ha hb hab
  rw [Set.mem_ofPred_eq, mem_spectralBandSet_iff]
  intro i
  obtain ⟨_, hU_low, hU_high⟩ := (mem_spectralBandSet_iff.mp hU) i
  obtain ⟨_, hV_low, hV_high⟩ := (mem_spectralBandSet_iff.mp hV) i
  have hS_val : ((a • U + b • V) i).val = a • (U i).val + b • (V i).val := rfl
  refine ⟨((a • U + b • V) i).isSymm, ?_, ?_⟩
  · have hlow_eq : ((a • U + b • V) i).val - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ) =
        a • ((U i).val - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          b • ((V i).val - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [hS_val]
      calc (a • (U i).val + b • (V i).val) - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)
          = a • (U i).val + b • (V i).val - (a + b) • (σMinSq • 1) := by rw [hab, one_smul]
        _ = a • ((U i).val - σMinSq • 1) + b • ((V i).val - σMinSq • 1) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlow_eq]
    exact (hU_low.smul ha).add (hV_low.smul hb)
  · have hhigh_eq : σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) - ((a • U + b • V) i).val =
        a • (σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) - (U i).val) +
          b • (σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) - (V i).val) := by
      rw [hS_val]
      calc σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) - (a • (U i).val + b • (V i).val)
          = (a + b) • (σMaxSq • 1) - (a • (U i).val + b • (V i).val) := by rw [hab, one_smul]
        _ = a • (σMaxSq • 1 - (U i).val) + b • (σMaxSq • 1 - (V i).val) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    rw [hhigh_eq]
    exact (hU_high.smul ha).add (hV_high.smul hb)

/-- Every marginal tuple in the positive-lower-bound spectral band belongs to
`SymTuple.posDefDomain p d`. -/
theorem spectralBandSet_symTuple_subset_posDefDomain {p d : ℕ} {σMinSq σMaxSq : ℝ}
    (hσMin : 0 < σMinSq) :
    {S : SymTuple p d | (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq} ⊆
      SymTuple.posDefDomain p d :=
  fun _ hS ↦ mem_posDefDomain_iff.mpr (posDef_of_spectralBand hσMin hS)

/-- Global Lipschitz bound on `\mathcal{K}(\sigma_{\min}^2, \sigma_{\max}^2)`
(`thm:nonasymptotic` Part 1, `eq:global-lipschitz`). -/
theorem lipschitz_graphSolMap {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S₁ S₂ : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε σMinSq σMaxSq δMax : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq)
    (hS₁ : S₁ ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hS₂ : S₂ ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ : ∀ i : Fin p, (G.degree i : ℝ) ≤ δMax) :
    frobNorm (graphSolution G S₁ ε - graphSolution G S₂ ε) ≤
      spectralLipschitzConst p δMax σMinSq σMaxSq ε * tupleFrobNorm (S₁ - S₂) := by
  by_cases hpd : 0 < p ∧ 0 < d
  · have hσle : σMinSq ≤ σMaxSq := σMinSq_le_σMaxSq_of_spectralBand hpd.1 hpd.2 hS₁
    have hσMax : 0 ≤ σMaxSq := hσMin.le.trans hσle
    have hδ0 : 0 ≤ δMax := (Nat.cast_nonneg (G.degree ⟨0, hpd.1⟩)).trans (hδ ⟨0, hpd.1⟩)
    let U₁ : SymTuple p d := WithLp.toLp 2 fun i ↦ ⟨S₁ i, ((mem_spectralBandSet_iff.mp hS₁) i).1⟩
    let U₂ : SymTuple p d := WithLp.toLp 2 fun i ↦ ⟨S₂ i, ((mem_spectralBandSet_iff.mp hS₂) i).1⟩
    have hU₁ : (fun i ↦ (U₁.ofLp i).val) = S₁ := rfl
    have hU₂ : (fun i ↦ (U₂.ofLp i).val) = S₂ := rfl
    have hU₁₂ : (fun i ↦ ((U₁ - U₂).ofLp i).val) = S₁ - S₂ := rfl
    have hU₁_mem : U₁ ∈ {S : SymTuple p d |
        (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq} := by
      simpa only [Set.mem_ofPred_eq, hU₁] using hS₁
    have hU₂_mem : U₂ ∈ {S : SymTuple p d |
        (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq} := by
      simpa only [Set.mem_ofPred_eq, hU₂] using hS₂
    have hderiv_le : ∀ S ∈ {S : SymTuple p d |
        (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq},
        ‖marginalDeriv (defaultGraphWeights G d) S ε‖ ≤
          spectralLipschitzConst p δMax σMinSq σMaxSq ε := by
      intro S hS
      have h1 := opNorm_graphMarginalDeriv_le G d hε hσMin hσMax hδ0 hS hδ
      have hrad : Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε) ≤
          Real.sqrt (1 + 2 * δMax * σMaxSq / ε) := by
        refine Real.sqrt_le_sqrt (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hε.le))
        nlinarith
      rw [spectralLipschitzConst_def]
      exact h1.trans (mul_le_mul_of_nonneg_left hrad
        (div_nonneg (lambdaPlus_nonneg hσMax hε.le) hσMin.le))
    have hconv := convex_spectralBandSet_symTuple p d σMinSq σMaxSq
    have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := graphSolMap G d ε) (f' := fun S ↦ marginalDeriv (defaultGraphWeights G d) S ε)
      (C := spectralLipschitzConst p δMax σMinSq σMaxSq ε)
      (fun S hS ↦ (hasFDerivAt_graphSolMap G d hε
        (spectralBandSet_symTuple_subset_posDefDomain hσMin hS)).hasFDerivWithinAt)
      hderiv_le hU₂_mem hU₁_mem
    have hdom₁ := spectralBandSet_symTuple_subset_posDefDomain hσMin hU₁_mem
    have hdom₂ := spectralBandSet_symTuple_subset_posDefDomain hσMin hU₂_mem
    rw [symMat_norm_eq_frobNorm, Matrix.SymMatrix.val_sub, graphSolMap_val G d hε hdom₁,
      graphSolMap_val G d hε hdom₂, hU₁, hU₂, SymTuple.norm_eq_tupleFrobNorm, hU₁₂] at hmv
    exact hmv
  · have hEmpty : IsEmpty (Fin p × Fin d) := by
      simp only [not_and_or, not_lt, Nat.le_zero] at hpd
      rcases hpd with rfl | rfl <;> infer_instance
    have hLHS : graphSolution G S₁ ε - graphSolution G S₂ ε = 0 := Subsingleton.elim _ _
    have hRHS : tupleFrobNorm (S₁ - S₂) = 0 := by
      rw [tupleFrobNorm_eq_zero_iff]
      ext i a b
      exact False.elim (hEmpty.false (i, a))
    rw [hLHS, frobNorm_zero, hRHS, mul_zero]

/-! ### Sample Covariance and Non-Asymptotic Error (`assum:sampling`, `thm:nonasymptotic`) -/

/-- Empirical sample covariance matrix `\widehat{\Sigma} = n^{-1} \sum_{k=1}^n X^{(k)}
(X^{(k)})^\top` for `n` samples in `\mathbb{R}^d` (`assum:sampling`). -/
noncomputable def sampleCov {Ω : Type*} {d n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (n : ℝ)) • ∑ k : Fin n, Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp

lemma sampleCov_def {Ω : Type*} {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleCov X ω = (1 / (n : ℝ)) • ∑ k : Fin n, Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp := by
  rfl

lemma sampleCov_isSymm {Ω : Type*} {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) : (sampleCov X ω).IsSymm := by
  rw [sampleCov_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

lemma sampleCov_posSemidef {Ω : Type*} {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) : (sampleCov X ω).PosSemidef := by
  rw [sampleCov_def]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (X k ω).ofLp

@[simp]
lemma sampleCov_eq_zero_of_zero {Ω : Type*} {d : ℕ}
    (X : Fin 0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : sampleCov X ω = 0 := by
  simp [sampleCov_def]

section SpectralEstimation

open scoped Matrix.Norms.L2Operator

/-- Frobenius-to-operator-norm inequality `\|A\|_{\mathrm{F}} \leq \sqrt{d}\,\|A\|` for
`d × d` real matrices (`appendix.tex:562`). -/
theorem frobNorm_le_sqrt_card_mul_l2_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A ≤ Real.sqrt (d : ℝ) * ‖A‖ := by
  have hcol : ∀ j : Fin d, ∑ i : Fin d, (A i j) ^ 2 ≤ ‖A‖ ^ 2 := fun j ↦ by
    let ej : EuclideanSpace ℝ (Fin d) := PiLp.single 2 j 1
    have hej : ‖ej‖ ≤ 1 := by
      by_cases hd : 0 < d
      · have : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
        exact this.le
      · have : IsEmpty (Fin d) := ⟨fun x ↦ hd x.pos⟩
        simp [Subsingleton.elim ej 0]
    have hmul : ‖A.toEuclideanLin ej‖ ≤ ‖A‖ :=
      (Matrix.l2_opNorm_mulVec A ej).trans
        ((mul_le_of_le_one_right (norm_nonneg A) hej))
    have hL : (∑ i : Fin d, (A i j) ^ 2) = ‖A.toEuclideanLin ej‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ej, Matrix.mulVec_single, Real.norm_eq_abs, sq_abs]
    rw [hL]
    exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
  have hsq : frobNormSq A ≤ (d : ℝ) * ‖A‖ ^ 2 := by
    rw [frobNormSq_apply, Finset.sum_comm]
    calc ∑ j : Fin d, ∑ i : Fin d, (A i j) ^ 2
        ≤ ∑ _j : Fin d, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (d : ℝ) * ‖A‖ ^ 2 := by simp
  rw [frobNorm_def]
  calc Real.sqrt (frobNormSq A) ≤ Real.sqrt ((d : ℝ) * ‖A‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d : ℝ) * Real.sqrt (‖A‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt (d : ℝ) * ‖A‖ := by rw [Real.sqrt_sq (norm_nonneg A)]

/-- Tuple Frobenius-to-operator-norm inequality `\|\underline{A}\|_{\mathcal{X}} \leq
\sqrt{pd}\,M` when `\|A_i\| \leq M` for all `i` (`appendix.tex:566`). -/
theorem tupleFrobNorm_le_sqrt_card_mul_opNorm {p d : ℕ}
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : Fin p, ‖A i‖ ≤ M) :
    tupleFrobNorm A ≤ Real.sqrt ((p : ℝ) * (d : ℝ)) * M := by
  have hsq : tupleFrobNormSq A ≤ ((p : ℝ) * (d : ℝ)) * M ^ 2 := by
    rw [tupleFrobNormSq_def, tupleFrobInner_def]
    simp_rw [← frobNormSq_def, ← frobNorm_sq]
    have hterm : ∀ i : Fin p, frobNorm (A i) ^ 2 ≤ (d : ℝ) * M ^ 2 := fun i ↦ by
      have h1 : frobNorm (A i) ≤ Real.sqrt (d : ℝ) * M :=
        (frobNorm_le_sqrt_card_mul_l2_opNorm (A i)).trans
          (mul_le_mul_of_nonneg_left (hM i) (Real.sqrt_nonneg _))
      calc frobNorm (A i) ^ 2 ≤ (Real.sqrt (d : ℝ) * M) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
        _ = (d : ℝ) * M ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin p, frobNorm (A i) ^ 2 ≤ ∑ _i : Fin p, (d : ℝ) * M ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((p : ℝ) * (d : ℝ)) * M ^ 2 := by simp [mul_assoc]
  rw [tupleFrobNorm_def]
  calc Real.sqrt (tupleFrobNormSq A) ≤ Real.sqrt (((p : ℝ) * (d : ℝ)) * M ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((p : ℝ) * (d : ℝ)) * Real.sqrt (M ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt ((p : ℝ) * (d : ℝ)) * M := by rw [Real.sqrt_sq hM0]

private lemma inner_toEuclideanLin_symm {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, R.toEuclideanLin y⟫ = ⟪y, R.toEuclideanLin x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, mulVec,
    dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hR.apply i j]; ring

private lemma l2_opNorm_le_of_symm_quad {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin d), |⟪x, R.toEuclideanLin x⟫| ≤ M * ‖x‖ ^ 2) :
    ‖R‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_
  change ‖R.toEuclideanLin x‖ ≤ M * ‖x‖
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hunit : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    set x₀ : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hx₀ : ‖x₀‖ = 1 := hunit x hx0
    suffices h1 : ‖R.toEuclideanLin x₀‖ ≤ M by
      have hx_eq : x = ‖x‖ • x₀ := by
        simp [x₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      calc ‖R.toEuclideanLin x‖ = ‖R.toEuclideanLin (‖x‖ • x₀)‖ := by rw [← hx_eq]
        _ = ‖x‖ * ‖R.toEuclideanLin x₀‖ := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        _ ≤ M * ‖x‖ := (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_comm _ _)
    set y : EuclideanSpace ℝ (Fin d) := R.toEuclideanLin x₀
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp [hy0, hM0]
    · set u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
      have hu : ‖u‖ = 1 := hunit y hy0
      have hpol : 4 * ⟪u, y⟫ = ⟪u + x₀, R.toEuclideanLin (u + x₀)⟫ -
          ⟪u - x₀, R.toEuclideanLin (u - x₀)⟫ := by
        simp only [y, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        rw [inner_toEuclideanLin_symm hR x₀ u]; ring
      have huy : ⟪u, y⟫ = ‖y‖ := by
        simp only [u, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
        field_simp
      have h4 : 4 * ‖y‖ ≤ 4 * M := by
        calc 4 * ‖y‖ = |4 * ⟪u, y⟫| := by rw [huy, abs_of_nonneg (by positivity)]
          _ ≤ |⟪u + x₀, R.toEuclideanLin (u + x₀)⟫| +
                |⟪u - x₀, R.toEuclideanLin (u - x₀)⟫| := by rw [hpol]; exact abs_sub _ _
          _ ≤ M * (‖u + x₀‖ ^ 2 + ‖u - x₀‖ ^ 2) :=
              (add_le_add (hquad _) (hquad _)).trans_eq (by ring)
          _ = 4 * M := by rw [parallelogram_law_with_norm ℝ u x₀, hu, hx₀]; ring
      linarith

private lemma quad_eq_inner_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mulVec, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma l2_opNorm_le_of_spectralBand {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {σMinSq σMaxSq : ℝ} (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) (i : Fin p) : ‖S i‖ ≤ σMaxSq := by
  have hS_pd := posDef_of_spectralBand hσMin hS i
  refine l2_opNorm_le_of_symm_quad hS_pd.isHermitian.isSymm hσMax fun x ↦ ?_
  have hin : ⟪x, (S i).toEuclideanLin x⟫ = x.ofLp ⬝ᵥ ((S i) *ᵥ x.ofLp) :=
    (quad_eq_inner_toEuclideanLin (S i) x.ofLp).symm
  have h0 : 0 ≤ ⟪x, (S i).toEuclideanLin x⟫ := by
    rw [hin]
    simpa only [star_trivial] using hS_pd.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hup := ((mem_spectralBandSet_iff.mp hS) i).2.2.dotProduct_mulVec_nonneg x.ofLp
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial, sub_nonneg, hnorm, ← hin] at hup
  exact abs_le.mpr ⟨by linarith [mul_nonneg hσMax (sq_nonneg ‖x‖)], hup⟩

private lemma spectralBand_and_posDef_of_opNorm_sub {p d : ℕ}
    {A Sstar : Fin p → Matrix (Fin d) (Fin d) ℝ} {σMinSq σMaxSq : ℝ}
    (hσMin : 0 < σMinSq) (hσle : σMinSq ≤ σMaxSq)
    (hSstar : Sstar ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hAsymm : ∀ i, (A i).IsSymm)
    (hdiff : ∀ i, ‖A i - Sstar i‖ ≤ 2⁻¹ * σMinSq) :
    (∀ i, (A i).PosDef) ∧ A ∈ SpectralBandSet p d (2⁻¹ * σMinSq) (2 * σMaxSq) := by
  have hquad_bound : ∀ i : Fin p, ∀ x : Fin d → ℝ,
      |x ⬝ᵥ ((A i - Sstar i) *ᵥ x)| ≤ (2⁻¹ * σMinSq) * (x ⬝ᵥ x) := fun i x ↦ by
    let vx : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hvx : x ⬝ᵥ x = ‖vx‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [vx, dotProduct, sq]
    rw [quad_eq_inner_toEuclideanLin (A i - Sstar i) x, hvx]
    change |⟪vx, (A i - Sstar i).toEuclideanLin vx⟫| ≤ (2⁻¹ * σMinSq) * ‖vx‖ ^ 2
    have hmul : ‖(A i - Sstar i).toEuclideanLin vx‖ ≤ ‖A i - Sstar i‖ * ‖vx‖ :=
      Matrix.l2_opNorm_mulVec (A i - Sstar i) vx
    calc |⟪vx, (A i - Sstar i).toEuclideanLin vx⟫|
        ≤ ‖vx‖ * ‖(A i - Sstar i).toEuclideanLin vx‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖vx‖ * (‖A i - Sstar i‖ * ‖vx‖) :=
          mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
      _ = ‖A i - Sstar i‖ * ‖vx‖ ^ 2 := by ring
      _ ≤ (2⁻¹ * σMinSq) * ‖vx‖ ^ 2 := mul_le_mul_of_nonneg_right (hdiff i) (sq_nonneg _)
  have hband : A ∈ SpectralBandSet p d (2⁻¹ * σMinSq) (2 * σMaxSq) := by
    rw [mem_spectralBandSet_iff]
    intro i
    obtain ⟨_, hLow, hHigh⟩ := (mem_spectralBandSet_iff.mp hSstar) i
    refine ⟨hAsymm i, ?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((hAsymm i).sub (Matrix.isSymm_one.smul _)),
        fun x ↦ ?_⟩
      have hcs := hquad_bound i x
      have hq := hLow.dotProduct_mulVec_nonneg x
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, star_trivial] at hq ⊢
      have hdiff_q : x ⬝ᵥ ((A i - Sstar i) *ᵥ x) = x ⬝ᵥ (A i *ᵥ x) - x ⬝ᵥ (Sstar i *ᵥ x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith [(abs_le.mp hcs).1]
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul _).sub (hAsymm i)),
        fun x ↦ ?_⟩
      have hcs := hquad_bound i x
      have hq := hHigh.dotProduct_mulVec_nonneg x
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, star_trivial] at hq ⊢
      have hdiff_q : x ⬝ᵥ ((A i - Sstar i) *ᵥ x) = x ⬝ᵥ (A i *ᵥ x) - x ⬝ᵥ (Sstar i *ᵥ x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (x a)
      have hbd : (2⁻¹ * σMinSq) * (x ⬝ᵥ x) ≤ σMaxSq * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right (by linarith) hxx
      linarith [(abs_le.mp hcs).2]
  exact ⟨posDef_of_spectralBand (by positivity : 0 < 2⁻¹ * σMinSq) hband, hband⟩

universe u in
/-- High-probability non-asymptotic estimation error bound for the plug-in graph entropic OT
estimator (`thm:nonasymptotic` Part 2, `eq:nonasymptotic`). -/
theorem nonasymptotic_estimation_error :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {p d : ℕ}, 0 < p → 0 < d →
        ∀ (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
        {Sstar : Fin p → Matrix (Fin d) (Fin d) ℝ}
        {σMinSq σMaxSq ε δMax α γMin : ℝ},
        0 < σMinSq → Sstar ∈ SpectralBandSet p d σMinSq σMaxSq → 0 < ε →
        (∀ i : Fin p, (G.degree i : ℝ) ≤ δMax) → 0 < α → α < 1 →
        {γ : Fin p → ℝ} → 0 < γMin → (∀ i : Fin p, γMin ≤ γ i) →
        ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
          ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
            (X : ∀ i : Fin p,
              Fin (Nat.ceil (γ i * (n : ℝ))) → Ω → EuclideanSpace ℝ (Fin d)),
            (∀ i, iIndepFun (X i) P) →
            (∀ i k, HasLaw (X i k) (multivariateGaussian 0 (Sstar i)) P) →
            let Shat : Fin p → Ω → Matrix (Fin d) (Fin d) ℝ :=
              fun i ω ↦ sampleCov (X i) ω
            let u : ℝ := Real.log (2 * (p : ℝ) / α)
            ENNReal.ofReal (1 - α) ≤ P {ω |
              (∀ i, (Shat i ω).PosDef) ∧
                frobNorm (graphSolution G (fun i ↦ Shat i ω) ε -
                    graphSolution G Sstar ε) ≤
                  c₀ * estimationRateConst p δMax σMinSq σMaxSq ε * σMaxSq *
                    Real.sqrt ((p : ℝ) * (d : ℝ) * ((d : ℝ) + u) / (γMin * (n : ℝ)))} := by
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := subgaussian_sampleCovariance_opNorm_bound.{u}
  refine ⟨c₀, hc₀_pos, ?_⟩
  intro p d hp hd G _ Sstar σMinSq σMaxSq ε δMax α γMin hσMin hSstar hε hδ hα0 hα1 γ hγ0 hγ
  have hσle : σMinSq ≤ σMaxSq := σMinSq_le_σMaxSq_of_spectralBand hp hd hSstar
  have hσMax : 0 < σMaxSq := lt_of_lt_of_le hσMin hσle
  have hSstar_pd : ∀ i, (Sstar i).PosDef := posDef_of_spectralBand hσMin hSstar
  have hSstar_norm : ∀ i, ‖Sstar i‖ ≤ σMaxSq :=
    l2_opNorm_le_of_spectralBand hσMin hσMax.le hSstar
  let uVal : ℝ := Real.log (2 * (p : ℝ) / α)
  have hu_pos : 0 < uVal := by
    apply Real.log_pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [lt_div_iff₀ hα0]
    linarith
  let B : ℝ := max 1 (max (((d : ℝ) + uVal) / γMin)
    (4 * (c₀ * σMaxSq) ^ 2 * ((d : ℝ) + uVal) / (γMin * σMinSq ^ 2)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge B
  refine ⟨N₀, fun {n} hn Ω _ P X hindep hX ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) :=
    (le_max_left 1 _).trans (hN₀.trans (by exact_mod_cast hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdu_le : (d : ℝ) + uVal ≤ γMin * (n : ℝ) := by
    have h1 : ((d : ℝ) + uVal) / γMin ≤ (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hN₀.trans (by exact_mod_cast hn))
    rw [mul_comm]
    exact (div_le_iff₀ hγ0).mp h1
  have hni_pos : ∀ i : Fin p, 0 < Nat.ceil (γ i * (n : ℝ)) := fun i ↦ by
    have hγi_pos : 0 < γ i * (n : ℝ) := mul_pos (lt_of_lt_of_le hγ0 (hγ i)) hn_pos
    exact Nat.ceil_pos.mpr hγi_pos
  have hni_ge : ∀ i : Fin p, γMin * (n : ℝ) ≤ (Nat.ceil (γ i * (n : ℝ)) : ℝ) := fun i ↦
    (mul_le_mul_of_nonneg_right (hγ i) hn_pos.le).trans (Nat.le_ceil _)
  have hdev_half :
      c₀ * σMaxSq * Real.sqrt (((d : ℝ) + uVal) / (γMin * (n : ℝ))) ≤ 2⁻¹ * σMinSq := by
    have h1 : 4 * (c₀ * σMaxSq) ^ 2 * ((d : ℝ) + uVal) / (γMin * σMinSq ^ 2) ≤ (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hN₀.trans (by exact_mod_cast hn))
    have hsq : (c₀ * σMaxSq * Real.sqrt (((d : ℝ) + uVal) / (γMin * (n : ℝ)))) ^ 2 ≤
        (2⁻¹ * σMinSq) ^ 2 := by
      have hden : 0 < γMin * σMinSq ^ 2 := mul_pos hγ0 (sq_pos_of_pos hσMin)
      have hmul : 4 * (c₀ * σMaxSq) ^ 2 * ((d : ℝ) + uVal) ≤ (n : ℝ) * (γMin * σMinSq ^ 2) :=
        (div_le_iff₀ hden).mp h1
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hdiv : (c₀ * σMaxSq) ^ 2 * (((d : ℝ) + uVal) / (γMin * (n : ℝ))) ≤
          4⁻¹ * σMinSq ^ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (mul_pos hγ0 hn_pos)]
        nlinarith
      nlinarith
    have hnonneg1 : 0 ≤ c₀ * σMaxSq * Real.sqrt (((d : ℝ) + uVal) / (γMin * (n : ℝ))) := by
      positivity
    have hnonneg2 : 0 ≤ 2⁻¹ * σMinSq := by positivity
    nlinarith
  let _ : IsProbabilityMeasure P := (hX ⟨0, hp⟩ ⟨0, hni_pos ⟨0, hp⟩⟩).isProbabilityMeasure
  let Shat : Fin p → Ω → Matrix (Fin d) (Fin d) ℝ := fun i ω ↦ sampleCov (X i) ω
  let rDev : ℝ := c₀ * σMaxSq * Real.sqrt (((d : ℝ) + uVal) / (γMin * (n : ℝ)))
  let good : Set Ω := {ω | ∀ i : Fin p, ‖Shat i ω - Sstar i‖ ≤ rDev}
  let bad : Fin p → Set Ω := fun i ↦
    {ω | c₀ * ‖Sstar i‖ *
        max (Real.sqrt (((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ)))
          (((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ)) <
      ‖Shat i ω - Sstar i‖}
  have hbad_le : ∀ i : Fin p, P (bad i) ≤ ENNReal.ofReal (2 * Real.exp (-uVal)) := fun i ↦ by
    simpa only [bad, Shat, sampleCov_def] using hc₀_bound (hSstar_pd i).posSemidef
      (hindep i) (hX i) (hni_pos i) hu_pos
  have hcomp_sub : goodᶜ ⊆ ⋃ i : Fin p, bad i := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, good] at hω
    obtain ⟨i, hi⟩ := hω
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hni_r : (0 : ℝ) < (Nat.ceil (γ i * (n : ℝ)) : ℝ) := by exact_mod_cast hni_pos i
    have hratio_le : ((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ) ≤
        ((d : ℝ) + uVal) / (γMin * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hγ0 hn_pos) (hni_ge i)
    have hratio_le1 : ((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ) ≤ 1 :=
      hratio_le.trans ((div_le_one (mul_pos hγ0 hn_pos)).mpr hdu_le)
    have hmax_le : max (Real.sqrt (((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ)))
        (((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ)) ≤
        Real.sqrt (((d : ℝ) + uVal) / (γMin * (n : ℝ))) := by
      refine max_le (Real.sqrt_le_sqrt hratio_le) ?_
      have hx0 : 0 ≤ ((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ) := by positivity
      have hx_sqrt : ((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ) ≤
          Real.sqrt (((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact (mul_le_mul_of_nonneg_left hratio_le1 hx0).trans_eq (mul_one _)
      exact hx_sqrt.trans (Real.sqrt_le_sqrt hratio_le)
    have hconst_le : c₀ * ‖Sstar i‖ *
        max (Real.sqrt (((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ)))
          (((d : ℝ) + uVal) / (Nat.ceil (γ i * (n : ℝ)) : ℝ)) ≤ rDev :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hSstar_norm i) hc₀_pos.le) hmax_le
        (le_trans (by positivity) (le_max_left _ _)) (by positivity)
    exact lt_of_le_of_lt hconst_le hi
  have hcomp_prob : P goodᶜ ≤ ENNReal.ofReal α := by
    calc P goodᶜ ≤ P (⋃ i : Fin p, bad i) := measure_mono hcomp_sub
      _ ≤ ∑ i : Fin p, P (bad i) := measure_iUnion_fintype_le P bad
      _ ≤ ∑ _i : Fin p, ENNReal.ofReal (2 * Real.exp (-uVal)) :=
          Finset.sum_le_sum fun i _ ↦ hbad_le i
      _ = ENNReal.ofReal ((p : ℝ) * (2 * Real.exp (-uVal))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast p, ENNReal.ofReal_mul (Nat.cast_nonneg p)]
      _ = ENNReal.ofReal α := by
          congr 1
          have hexp : Real.exp (-uVal) = α / (2 * (p : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          rw [hexp]
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          field_simp
  have hgood_prob : ENNReal.ofReal (1 - α) ≤ P good := by
    have huniv : (1 : ℝ≥0∞) ≤ P good + P goodᶜ := by
      have hsub : (Set.univ : Set Ω) ⊆ good ∪ goodᶜ := fun ω _ ↦ em _
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ ≤ P (good ∪ goodᶜ) := measure_mono hsub
        _ ≤ P good + P goodᶜ := measure_union_le good goodᶜ
    have h1 : (1 : ℝ≥0∞) ≤ P good + ENNReal.ofReal α := huniv.trans (add_le_add le_rfl hcomp_prob)
    rw [ENNReal.ofReal_sub 1 hα0.le, ENNReal.ofReal_one]
    exact tsub_le_iff_right.mpr h1
  have hgood_sub : good ⊆ {ω | (∀ i, (Shat i ω).PosDef) ∧
      frobNorm (graphSolution G (fun i ↦ Shat i ω) ε - graphSolution G Sstar ε) ≤
        c₀ * estimationRateConst p δMax σMinSq σMaxSq ε * σMaxSq *
          Real.sqrt ((p : ℝ) * (d : ℝ) * ((d : ℝ) + uVal) / (γMin * (n : ℝ)))} := by
    intro ω hω
    have hdiff : ∀ i : Fin p, ‖Shat i ω - Sstar i‖ ≤ 2⁻¹ * σMinSq := fun i ↦
      (hω i).trans hdev_half
    have ⟨hShat_pd, hShat_band⟩ := spectralBand_and_posDef_of_opNorm_sub hσMin hσle hSstar
      (fun i ↦ sampleCov_isSymm (X i) ω) hdiff
    have hSstar_band2 : Sstar ∈ SpectralBandSet p d (2⁻¹ * σMinSq) (2 * σMaxSq) := by
      rw [mem_spectralBandSet_iff]
      intro i
      obtain ⟨hSymm, hLow, hHigh⟩ := (mem_spectralBandSet_iff.mp hSstar) i
      refine ⟨hSymm, ?_, ?_⟩
      · have heq : Sstar i - (2⁻¹ * σMinSq) • (1 : Matrix (Fin d) (Fin d) ℝ) =
            (Sstar i - σMinSq • 1) + (2⁻¹ * σMinSq) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext a b; simp; ring
        rw [heq]
        exact hLow.add (Matrix.PosSemidef.one.smul (by positivity))
      · have heq : (2 * σMaxSq) • (1 : Matrix (Fin d) (Fin d) ℝ) - Sstar i =
            (σMaxSq • 1 - Sstar i) + σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext a b; simp; ring
        rw [heq]
        exact hHigh.add (Matrix.PosSemidef.one.smul hσMax.le)
    have hLip := lipschitz_graphSolMap G hε (by positivity : 0 < 2⁻¹ * σMinSq)
      hShat_band hSstar_band2 hδ
    have hEst := @estimationRateConst_nonneg p δMax σMinSq σMaxSq ε
      hσMin.le hσMax.le hε.le
    have hTuple := tupleFrobNorm_le_sqrt_card_mul_opNorm ((fun i ↦ Shat i ω) - Sstar)
      (by positivity : 0 ≤ rDev) hω
    have hsqrt_alg :
        Real.sqrt ((p : ℝ) * (d : ℝ)) * rDev =
          c₀ * σMaxSq * Real.sqrt ((p : ℝ) * (d : ℝ) * ((d : ℝ) + uVal) / (γMin * (n : ℝ))) := by
      dsimp only [rDev]
      have hsub : ((p : ℝ) * (d : ℝ)) * (((d : ℝ) + uVal) / (γMin * (n : ℝ))) =
          (p : ℝ) * (d : ℝ) * ((d : ℝ) + uVal) / (γMin * (n : ℝ)) := by ring
      calc Real.sqrt ((p : ℝ) * (d : ℝ)) *
            (c₀ * σMaxSq * Real.sqrt (((d : ℝ) + uVal) / (γMin * (n : ℝ))))
          = c₀ * σMaxSq * (Real.sqrt ((p : ℝ) * (d : ℝ)) *
              Real.sqrt (((d : ℝ) + uVal) / (γMin * (n : ℝ)))) := by ring
        _ = c₀ * σMaxSq *
              Real.sqrt (((p : ℝ) * (d : ℝ)) * (((d : ℝ) + uVal) / (γMin * (n : ℝ)))) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = c₀ * σMaxSq * Real.sqrt ((p : ℝ) * (d : ℝ) * ((d : ℝ) + uVal) / (γMin * (n : ℝ))) := by
            rw [hsub]
    refine ⟨hShat_pd, ?_⟩
    calc frobNorm (graphSolution G (fun i ↦ Shat i ω) ε - graphSolution G Sstar ε)
        ≤ estimationRateConst p δMax σMinSq σMaxSq ε *
            tupleFrobNorm ((fun i ↦ Shat i ω) - Sstar) := hLip
      _ ≤ estimationRateConst p δMax σMinSq σMaxSq ε * (Real.sqrt ((p : ℝ) * (d : ℝ)) * rDev) :=
          mul_le_mul_of_nonneg_left hTuple hEst
      _ = c₀ * estimationRateConst p δMax σMinSq σMaxSq ε * σMaxSq *
            Real.sqrt ((p : ℝ) * (d : ℝ) * ((d : ℝ) + uVal) / (γMin * (n : ℝ))) := by
          rw [hsqrt_alg]; ring
  exact hgood_prob.trans (measure_mono hgood_sub)

end SpectralEstimation

/-! ### Specification Error Disproof & Sharp Repairs (`eq:spec-error`, `cor:decomposition`) -/

private lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by
  rw [← neg_one_smul ℝ A, frobNorm_smul, abs_neg, abs_one, one_mul]

private lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let toV (M : Matrix m n ℝ) : EuclideanSpace ℝ (m × n) := WithLp.toLp 2 fun q ↦ M q.1 q.2
  have hnorm (M : Matrix m n ℝ) : ‖toV M‖ = frobNorm M := by
    rw [EuclideanSpace.norm_eq, frobNorm_def, frobNormSq_apply, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [toV, Real.norm_eq_abs, sq_abs]
  have hadd : toV (A + B) = toV A + toV B := rfl
  rw [← hnorm (A + B), ← hnorm A, ← hnorm B, hadd]
  exact norm_add_le _ _

private lemma frobNorm_sub_le_add {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) : frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using frobNorm_add_le (A - B) (B - C)

private def equicorr5 (r : ℝ) : Matrix (Fin 5 × Fin 1) (Fin 5 × Fin 1) ℝ :=
  Matrix.of fun (i, _) (j, _) ↦ if i = j then 1 else r

private noncomputable def equicorr5Inv (r : ℝ) : Matrix (Fin 5 × Fin 1) (Fin 5 × Fin 1) ℝ :=
  Matrix.of fun (i, _) (j, _) ↦
    if i = j then (1 + 3 * r) / ((1 - r) * (1 + 4 * r)) else -r / ((1 - r) * (1 + 4 * r))

private lemma equicorr5_isSymm (r : ℝ) : (equicorr5 r).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [equicorr5, eq_comm]

private lemma equicorr5_posDef {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : (equicorr5 r).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (equicorr5_isSymm r), fun {x} hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (equicorr5 r) *ᵥ x =
      (1 - r) * (∑ i : Fin 5, (x (i, 0)) ^ 2) + r * (∑ i : Fin 5, x (i, 0)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_one,
      equicorr5, Matrix.of_apply, sq]
    simp only [Finset.mul_sum]
    have hsplit : ∀ i : Fin 5,
        (∑ j : Fin 5, x (i, 0) * ((if i = j then (1 : ℝ) else r) * x (j, 0))) =
          (1 - r) * (x (i, 0) * x (i, 0)) + r * (x (i, 0) * ∑ j : Fin 5, x (j, 0)) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
      have herase :
          (∑ j ∈ Finset.univ.erase i, x (i, 0) * ((if i = j then (1 : ℝ) else r) * x (j, 0))) =
            r * (x (i, 0) * ∑ j ∈ Finset.univ.erase i, x (j, 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]; ring
      have hfull := Finset.add_sum_erase Finset.univ (fun j ↦ x (j, 0)) (Finset.mem_univ i)
      rw [herase, ← hfull]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hne : ∃ i : Fin 5, x (i, 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext ⟨i, a⟩
    fin_cases a
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hne
  have hsum_pos : 0 < ∑ i : Fin 5, (x (i, 0)) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  rw [hquad]
  nlinarith [sq_nonneg (∑ i : Fin 5, x (i, 0))]

private lemma equicorr5_mul_inv {r : ℝ} (hr1 : 1 - r ≠ 0) (hr4 : 1 + 4 * r ≠ 0) :
    equicorr5 r * equicorr5Inv r = 1 := by
  have hden : (1 - r) * (1 + 4 * r) ≠ 0 := mul_ne_zero hr1 hr4
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a; fin_cases b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, equicorr5, equicorr5Inv,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left (rfl : i = i)]
    have herase :
        (∑ k ∈ Finset.univ.erase i,
          (if i = k then (1 : ℝ) else r) *
            (if k = i then (1 + 3 * r) / ((1 - r) * (1 + 4 * r))
            else -r / ((1 - r) * (1 + 4 * r)))) =
          4 * (r * (-r / ((1 - r) * (1 + 4 * r)))) := by
      have hcon :
          (∑ k ∈ Finset.univ.erase i,
            (if i = k then (1 : ℝ) else r) *
              (if k = i then (1 + 3 * r) / ((1 - r) * (1 + 4 * r))
              else -r / ((1 - r) * (1 + 4 * r)))) =
            ∑ _k ∈ Finset.univ.erase i, r * (-r / ((1 - r) * (1 + 4 * r))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki := Finset.ne_of_mem_erase hk
        rw [ite_eq_right hki.symm, ite_eq_right hki]
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [herase, ite_eq_left (rfl : i = i)]
    have halg : 1 * ((1 + 3 * r) / ((1 - r) * (1 + 4 * r))) +
        4 * (r * (-r / ((1 - r) * (1 + 4 * r)))) =
        ((1 + 3 * r) - 4 * r ^ 2) / ((1 - r) * (1 + 4 * r)) := by ring
    rw [halg, div_eq_one_iff_eq hden]
    ring
  · simp only [hij, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hcard : ((Finset.univ.erase i).erase j).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcon :
        (∑ k ∈ (Finset.univ.erase i).erase j,
          (if i = k then (1 : ℝ) else r) *
            (if k = j then (1 + 3 * r) / ((1 - r) * (1 + 4 * r))
            else -r / ((1 - r) * (1 + 4 * r)))) =
          3 * (r * (-r / ((1 - r) * (1 + 4 * r)))) := by
      have h1 :
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (if i = k then (1 : ℝ) else r) *
              (if k = j then (1 + 3 * r) / ((1 - r) * (1 + 4 * r))
              else -r / ((1 - r) * (1 + 4 * r)))) =
            ∑ _k ∈ (Finset.univ.erase i).erase j, r * (-r / ((1 - r) * (1 + 4 * r))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2
        rw [ite_eq_right hki.symm, ite_eq_right hkj]
      rw [h1, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    rw [ite_eq_left (rfl : i = i), ite_eq_right hij, ite_eq_left (rfl : j = j),
      ite_eq_right hij, hcon]
    have halg : 1 * (-r / ((1 - r) * (1 + 4 * r))) +
        (r * ((1 + 3 * r) / ((1 - r) * (1 + 4 * r))) +
          3 * (r * (-r / ((1 - r) * (1 + 4 * r))))) =
        (-r + r * (1 + 3 * r) - 3 * r ^ 2) / ((1 - r) * (1 + 4 * r)) := by ring
    rw [halg, div_eq_zero_iff]
    left; ring

private lemma equicorr5_inv {r : ℝ} (hr1 : 1 - r ≠ 0) (hr4 : 1 + 4 * r ≠ 0) :
    (equicorr5 r)⁻¹ = equicorr5Inv r :=
  Matrix.inv_eq_right_inv (equicorr5_mul_inv hr1 hr4)

private lemma frobNorm_equicorr5_sub (r₁ r₂ : ℝ) :
    frobNorm (equicorr5 r₁ - equicorr5 r₂) = Real.sqrt 20 * |r₁ - r₂| := by
  have hsq : frobNormSq (equicorr5 r₁ - equicorr5 r₂) = 20 * (r₁ - r₂) ^ 2 := by
    rw [frobNormSq_apply, Fintype.sum_prod_type]
    simp only [Matrix.sub_apply]
    have hrow : ∀ i : Fin 5,
        (∑ a : Fin 1, ∑ x : Fin 5 × Fin 1, (equicorr5 r₁ (i, a) x - equicorr5 r₂ (i, a) x) ^ 2) =
          4 * (r₁ - r₂) ^ 2 := fun i ↦ by
      rw [Fin.sum_univ_one, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, equicorr5, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hzero : ((if i = i then (1 : ℝ) else r₁) - (if i = i then (1 : ℝ) else r₂)) ^ 2 = 0 := by
        simp
      rw [hzero, zero_add]
      have hcon :
          (∑ j ∈ Finset.univ.erase i,
            ((if i = j then (1 : ℝ) else r₁) - (if i = j then (1 : ℝ) else r₂)) ^ 2) =
            ∑ _j ∈ Finset.univ.erase i, (r₁ - r₂) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm,
          ite_eq_right (Finset.ne_of_mem_erase hj).symm]
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [frobNorm_def, hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

/-- Case-1 disproof of the literal specification error bound (`eq:spec-error`,
`cor:decomposition`) under standard Lean axioms (`multimargins_main.tex:514,530`). -/
theorem not_specificationError_literal :
    let G : SimpleGraph (Fin 5) := ⊤
    let S : Fin 5 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let ε : ℝ := 266 / 15
    let Ctrue : Matrix (Fin 5 × Fin 1) (Fin 5 × Fin 1) ℝ :=
      Matrix.of fun (i, _) (j, _) ↦ if i = j then (1 : ℝ) else (1 / 3 : ℝ)
    let wtrue : WeightTuple 5 1 := iotaMap ε Ctrue
    0 < ε ∧
      S ∈ SpectralBandSet 5 1 1 1 ∧
      (∀ i : Fin 5, (G.degree i : ℝ) ≤ 4) ∧
      Ctrue ∈ GraphicalModelClass G S ∧
      (∀ i j : Fin 5, ¬ G.Adj i j → wtrue.val i j = 0) ∧
      Ctrue = weightedSolution wtrue S ε ∧
      frobNorm (graphSolution G S ε - Ctrue) = Real.sqrt (64 / 45) ∧
      min ((Real.sqrt 2 * (lambdaPlus 5 4 1 ε) ^ 2 / ε) *
          weightNorm (wtrue - defaultGraphWeights G 1))
        (identifiabilityRadius G S ε) <
        frobNorm (graphSolution G S ε - Ctrue) := by
  intro G S ε Ctrue wtrue
  have hε : 0 < ε := by norm_num [ε]
  have hS_pd : ∀ i : Fin 5, (S i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hS_band : S ∈ SpectralBandSet 5 1 1 1 := by
    rw [mem_spectralBandSet_iff]
    intro i
    refine ⟨Matrix.isSymm_one, ?_, ?_⟩ <;> simp [S, sub_self, Matrix.PosSemidef.zero]
  have hdeg : ∀ i : Fin 5, (G.degree i : ℝ) ≤ 4 := fun i ↦ by
    have hd : G.degree i = 4 := by
      change (⊤ : SimpleGraph (Fin 5)).degree i = 4
      fin_cases i <;> decide
    simp [hd]
  have hCtrue_eq : Ctrue = equicorr5 (1 / 3) := rfl
  have hCtrue_pd : Ctrue.PosDef := hCtrue_eq ▸ equicorr5_posDef (by norm_num) (by norm_num)
  have hCtrue_diag : blockDiag Ctrue = S := by
    ext i a b; fin_cases a; fin_cases b; simp [Ctrue, S, blockDiag_apply]
  have hCtrue_inv : Ctrue⁻¹ = equicorr5Inv (1 / 3) :=
    hCtrue_eq ▸ equicorr5_inv (by norm_num) (by norm_num)
  have hCtrue_mem_M : Ctrue ∈ GraphicalModelClass G S := by
    refine mem_graphicalModelClass_iff.mpr ⟨hCtrue_pd, hCtrue_diag, fun i j hij hnadj ↦ ?_⟩
    exact absurd hij (by simpa [G] using hnadj)
  have hwtrue_supp : ∀ i j : Fin 5, ¬ G.Adj i j → wtrue.val i j = 0 := fun i j hnadj ↦ by
    have hij : i = j := by simpa [G] using hnadj
    subst hij; exact wtrue.diag_zero i
  have hwtrue_chi : Ctrue = weightedSolution wtrue S ε := by
    have hcov : Ctrue ∈ CovConstraintSet S :=
      mem_covConstraintSet_iff.mpr ⟨hCtrue_pd.posSemidef, hCtrue_diag⟩
    simpa [wtrue, chiMap_def] using (chiMap_iotaMap hε hS_pd hcov hCtrue_pd).symm
  let Cstar : Matrix (Fin 5 × Fin 1) (Fin 5 × Fin 1) ℝ := equicorr5 (1 / 15)
  have hCstar_pd : Cstar.PosDef := equicorr5_posDef (by norm_num) (by norm_num)
  have hCstar_diag : blockDiag Cstar = S := by
    ext i a b; fin_cases a; fin_cases b; simp [Cstar, equicorr5, S, blockDiag_apply]
  have hCstar_inv : Cstar⁻¹ = equicorr5Inv (1 / 15) := equicorr5_inv (by norm_num) (by norm_num)
  have hCstar_eq : Cstar = graphSolution G S ε := by
    let Λ : Fin 5 → Matrix (Fin 1) (Fin 1) ℝ :=
      blockDiag (ε • Cstar⁻¹ - tensorLaplacian G 1)
    have hΛ_symm : ∀ i, (Λ i).IsSymm := fun i ↦ by ext a b; fin_cases a; fin_cases b; rfl
    refine graphSolution_of_kkt G hε hS_pd
      (mem_covConstraintSet_iff.mpr ⟨hCstar_pd.posSemidef, hCstar_diag⟩) hCstar_pd ⟨Λ, hΛ_symm, ?_⟩
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases a; fin_cases b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blockDiagAdj_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Λ, blockDiag_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · rw [ite_eq_right hij, add_zero, hCstar_inv]
      simp [G, hij, equicorr5Inv, ε]
      norm_num
  have hdiff_norm : frobNorm (graphSolution G S ε - Ctrue) = Real.sqrt (64 / 45) := by
    rw [← hCstar_eq, hCtrue_eq, frobNorm_equicorr5_sub (1 / 15) (1 / 3)]
    have h1 : |((1 / 15 : ℝ) - 1 / 3)| = 4 / 15 := by norm_num
    rw [h1, show Real.sqrt 20 * (4 / 15) = Real.sqrt (64 / 45) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 15), ← Real.sqrt_mul (by norm_num)]
      congr 1; norm_num]
  have hwtrue_val : ∀ {i j : Fin 5}, i ≠ j → wtrue.val i j 0 0 = 19 / 5 := fun {i j} hij ↦ by
    have hsymm : Ctrue.IsSymm := Matrix.isHermitian_iff_isSymm.mp hCtrue_pd.isHermitian
    rw [show wtrue = iotaMap ε Ctrue from rfl, iotaMap_val_of_isSymm ε hsymm hij]
    simp only [Matrix.smul_apply, smul_eq_mul, blockOffDiag_apply, hCtrue_inv, equicorr5Inv,
      Matrix.of_apply, hij, ↓reduceIte, ε]
    norm_num
  have hwnorm : weightNorm (wtrue - defaultGraphWeights G 1) = Real.sqrt 10 * (14 / 5) := by
    have hsq : weightNormSq (wtrue - defaultGraphWeights G 1) = 10 * (14 / 5) ^ 2 := by
      rw [weightNormSq_eq_sum_lt]
      have hterm : ∀ i j : Fin 5,
          (if i < j then frobNormSq ((wtrue - defaultGraphWeights G 1).val i j) else 0) =
            if i < j then (14 / 5 : ℝ) ^ 2 else 0 := fun i j ↦ by
        by_cases hij : i < j
        · have hne : i ≠ j := hij.ne
          have hadj : G.Adj i j := by simpa [G] using hne
          simp only [hij, ↓reduceIte, frobNormSq_apply, Fin.sum_univ_one, WeightTuple.val_sub,
            Matrix.sub_apply, defaultGraphWeights_val, hadj, Matrix.one_apply_eq, hwtrue_val hne]
          norm_num
        · simp [hij]
      simp_rw [hterm]
      norm_num [Fin.sum_univ_five]
    rw [weightNorm_def, hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlam : lambdaPlus 5 4 1 ε = 133 / 103 := by
    rw [lambdaPlus_def, ite_eq_left (by norm_num [ε])]
    have heq : ε / (ε - 4 * 1) = 133 / 103 := by norm_num [ε]
    rw [heq, one_mul, min_eq_right (by norm_num)]
  have hrhs_lt : (Real.sqrt 2 * (lambdaPlus 5 4 1 ε) ^ 2 / ε) *
      weightNorm (wtrue - defaultGraphWeights G 1) < frobNorm (graphSolution G S ε - Ctrue) := by
    rw [hlam, hwnorm, hdiff_norm]
    have hsqrt20 : Real.sqrt 2 * Real.sqrt 10 = Real.sqrt 20 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hLHS_eq :
        (Real.sqrt 2 * ((133 / 103 : ℝ)) ^ 2 / ε) * (Real.sqrt 10 * (14 / 5)) =
          (2793 / 10609) * Real.sqrt 20 := by
      have hmul : (Real.sqrt 2 * ((133 / 103 : ℝ)) ^ 2 / ε) * (Real.sqrt 10 * (14 / 5)) =
          (Real.sqrt 2 * Real.sqrt 10) * (((133 / 103 : ℝ)) ^ 2 / ε * (14 / 5)) := by ring
      rw [hmul, hsqrt20]
      have hcoef : ((133 / 103 : ℝ)) ^ 2 / ε * (14 / 5) = 2793 / 10609 := by norm_num [ε]
      rw [hcoef]; ring
    have hRHS_eq : Real.sqrt (64 / 45) = (4 / 15) * Real.sqrt 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 15), ← Real.sqrt_mul (by norm_num)]
      congr 1; norm_num
    rw [hLHS_eq, hRHS_eq]
    have hsqrt20_pos : 0 < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
    exact mul_lt_mul_of_pos_right (by norm_num) hsqrt20_pos
  exact ⟨hε, hS_band, hdeg, hCtrue_mem_M, hwtrue_supp, hwtrue_chi, hdiff_norm,
    (min_le_left _ _).trans_lt hrhs_lt⟩

/-- Universal negation of the literal specification error bound (`eq:spec-error`,
`cor:decomposition`) under standard Lean axioms (`multimargins_main.tex:514,530`). -/
theorem not_specificationError_literal_forall :
    ¬ ∀ (p d : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
        (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (σMinSq σMaxSq δMax ε : ℝ)
        (Ctrue : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ),
        0 < p → 0 < d → 0 < σMinSq → S ∈ SpectralBandSet p d σMinSq σMaxSq → 0 < ε →
        (∀ i : Fin p, (G.degree i : ℝ) ≤ δMax) →
        Ctrue ∈ GraphicalModelClass G S →
        frobNorm (graphSolution G S ε - Ctrue) ≤
          min ((Real.sqrt 2 * (lambdaPlus p δMax σMaxSq ε) ^ 2 / ε) *
              weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d))
            (identifiabilityRadius G S ε) := by
  intro hall
  let G : SimpleGraph (Fin 5) := ⊤
  let S : Fin 5 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ε : ℝ := 266 / 15
  let Ctrue : Matrix (Fin 5 × Fin 1) (Fin 5 × Fin 1) ℝ :=
    Matrix.of fun (i, _) (j, _) ↦ if i = j then (1 : ℝ) else (1 / 3 : ℝ)
  obtain ⟨hε, hS, hdeg, hC, _, _, _, hlt⟩ := not_specificationError_literal
  have hle := hall 5 1 G S 1 1 4 ε Ctrue (by norm_num) (by norm_num) (by norm_num) hS hε hdeg hC
  exact hlt.not_ge hle

section SpecificationBounds

open scoped Matrix.Norms.L2Operator

/-- Sharp unconstrained specification error bound using `\lambda_+ \leq p \sigma_{\max}^2`
(repaired `eq:spec-error`, `multimargins_main.tex:514`). -/
theorem specificationError_bound_unconstrained {p d : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {σMinSq σMaxSq ε : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq)
    {Ctrue : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : Ctrue ∈ GraphicalModelClass G S) :
    frobNorm (graphSolution G S ε - Ctrue) ≤
      min ((Real.sqrt 2 * ((p : ℝ) * σMaxSq) ^ 2 / ε) *
          weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d))
        (identifiabilityRadius G S ε) := by
  have hS_pd : ∀ i, (S i).PosDef := posDef_of_spectralBand hσMin hS
  obtain ⟨hC_pd, hC_diag, _⟩ := mem_graphicalModelClass_iff.mp hC
  have hC_mem : Ctrue ∈ CovConstraintSet S :=
    mem_covConstraintSet_iff.mpr ⟨hC_pd.posSemidef, hC_diag⟩
  have hCtrue_eq : weightedSolution (iotaMap ε Ctrue) S ε = Ctrue := by
    simpa only [chiMap_def] using
      (identifiability_bijection G hε hS_pd).2.2.2.1 Ctrue ⟨hC_mem, hC_pd⟩
  have h1 : frobNorm (graphSolution G S ε - Ctrue) ≤
      (Real.sqrt 2 * ((p : ℝ) * σMaxSq) ^ 2 / ε) *
        weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d) := by
    have hlip := lipschitz_weightSolMap (defaultGraphWeights G d) (iotaMap ε Ctrue)
      hε hσMin hσMax hS
    rw [← graphSolution_def G S ε, hCtrue_eq] at hlip
    have hneg : weightNorm (defaultGraphWeights G d - iotaMap ε Ctrue) =
        weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d) := by
      rw [← WeightTuple.norm_eq_weightNorm, ← WeightTuple.norm_eq_weightNorm, norm_sub_rev]
    rwa [hneg] at hlip
  have h2 : frobNorm (graphSolution G S ε - Ctrue) ≤ identifiabilityRadius G S ε := by
    let instComp : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let instSupp : ∀ c : G.ConnectedComponent, Fintype c.supp := fun _ ↦ Fintype.ofFinite _
    have hS_norm : ∀ i, ‖S i‖ ≤ σMaxSq :=
      l2_opNorm_le_of_spectralBand hσMin hσMax hS
    have hBdd := (@identifiabilityRadius_bounds p d G _ instComp instSupp S ε hε hS_pd
      σMaxSq hS_norm hσMax).1
    have hrev : frobNorm (graphSolution G S ε - Ctrue) =
        frobNorm (Ctrue - graphSolution G S ε) := by
      rw [← neg_sub, frobNorm_neg]
    rw [hrev, identifiabilityRadius_def]
    exact le_csSup hBdd ⟨Ctrue, hC, rfl⟩
  exact le_min h1 h2

/-- Sharp degree-constrained specification error bound replacing `\delta_{\max}` by
`\max(\delta_{\max}, \delta_{\mathrm{true}})` (repaired `eq:spec-error`,
`multimargins_main.tex:514`). -/
theorem specificationError_bound_of_degree_le {p d : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {σMinSq σMaxSq δMax δTrue ε : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδG : ∀ i : Fin p, (G.degree i : ℝ) ≤ δMax)
    {Ctrue : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : Ctrue ∈ GraphicalModelClass G S)
    (hδTrue : ∀ i : Fin p,
      ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(iotaMap ε Ctrue).val i j‖ ≤ δTrue) :
    frobNorm (graphSolution G S ε - Ctrue) ≤
      min ((Real.sqrt 2 * (lambdaPlus p (max δMax δTrue) σMaxSq ε) ^ 2 / ε) *
          weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d))
        (identifiabilityRadius G S ε) := by
  have hS_pd : ∀ i, (S i).PosDef := posDef_of_spectralBand hσMin hS
  obtain ⟨hC_pd, hC_diag, _⟩ := mem_graphicalModelClass_iff.mp hC
  have hC_mem : Ctrue ∈ CovConstraintSet S :=
    mem_covConstraintSet_iff.mpr ⟨hC_pd.posSemidef, hC_diag⟩
  have hCtrue_eq : weightedSolution (iotaMap ε Ctrue) S ε = Ctrue := by
    simpa only [chiMap_def] using
      (identifiability_bijection G hε hS_pd).2.2.2.1 Ctrue ⟨hC_mem, hC_pd⟩
  have hδ₁ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i),
      ‖(defaultGraphWeights G d).val i j‖ ≤ max δMax δTrue := fun i ↦ by
    calc ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(defaultGraphWeights G d).val i j‖
        ≤ ∑ j : Fin p, if G.Adj i j then (1 : ℝ) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hadj : G.Adj i j <;> by_cases hne : j ≠ i <;>
            simp [defaultGraphWeights_val, hadj, hne, Matrix.l2_opNorm_one_le]
      _ = (G.degree i : ℝ) := by simp [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      _ ≤ δMax := hδG i
      _ ≤ max δMax δTrue := le_max_left _ _
  have hδ₂ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i),
      ‖(iotaMap ε Ctrue).val i j‖ ≤ max δMax δTrue := fun i ↦
    (hδTrue i).trans (le_max_right _ _)
  have h1 : frobNorm (graphSolution G S ε - Ctrue) ≤
      (Real.sqrt 2 * (lambdaPlus p (max δMax δTrue) σMaxSq ε) ^ 2 / ε) *
        weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d) := by
    have hlip := lipschitz_weightSolMap_of_degree_le (defaultGraphWeights G d) (iotaMap ε Ctrue)
      hε hσMin hσMax hS hδ₁ hδ₂
    rw [← graphSolution_def G S ε, hCtrue_eq] at hlip
    have hneg : weightNorm (defaultGraphWeights G d - iotaMap ε Ctrue) =
        weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d) := by
      rw [← WeightTuple.norm_eq_weightNorm, ← WeightTuple.norm_eq_weightNorm, norm_sub_rev]
    rwa [hneg] at hlip
  have h2 := (specificationError_bound_unconstrained G hε hσMin hσMax hS hC).trans
    (min_le_right _ _)
  exact le_min h1 h2

universe u in
/-- Repaired estimation-specification error decomposition using the unconstrained specification
bound (`cor:decomposition`, `multimargins_main.tex:521-533`). -/
theorem errorDecomposition_unconstrained :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {p d : ℕ}, 0 < p → 0 < d →
        ∀ (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
        {Sstar : Fin p → Matrix (Fin d) (Fin d) ℝ}
        {σMinSq σMaxSq ε δMax α γMin : ℝ},
        0 < σMinSq → Sstar ∈ SpectralBandSet p d σMinSq σMaxSq → 0 < ε →
        (∀ i : Fin p, (G.degree i : ℝ) ≤ δMax) → 0 < α → α < 1 →
        {γ : Fin p → ℝ} → 0 < γMin → (∀ i : Fin p, γMin ≤ γ i) →
        {Ctrue : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} →
        Ctrue ∈ GraphicalModelClass G Sstar →
        ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
          ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
            (X : ∀ i : Fin p,
              Fin (Nat.ceil (γ i * (n : ℝ))) → Ω → EuclideanSpace ℝ (Fin d)),
            (∀ i, iIndepFun (X i) P) →
            (∀ i k, HasLaw (X i k) (multivariateGaussian 0 (Sstar i)) P) →
            let Shat : Fin p → Ω → Matrix (Fin d) (Fin d) ℝ :=
              fun i ω ↦ sampleCov (X i) ω
            let u : ℝ := Real.log (2 * (p : ℝ) / α)
            ENNReal.ofReal (1 - α) ≤ P {ω |
              (∀ i, (Shat i ω).PosDef) ∧
                frobNorm (graphSolution G (fun i ↦ Shat i ω) ε - Ctrue) ≤
                  c₀ * estimationRateConst p δMax σMinSq σMaxSq ε * σMaxSq *
                    Real.sqrt ((p : ℝ) * (d : ℝ) * ((d : ℝ) + u) / (γMin * (n : ℝ))) +
                  min ((Real.sqrt 2 * ((p : ℝ) * σMaxSq) ^ 2 / ε) *
                      weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d))
                    (identifiabilityRadius G Sstar ε)} := by
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := nonasymptotic_estimation_error.{u}
  refine ⟨c₀, hc₀_pos, ?_⟩
  intro p d hp hd G _ Sstar σMinSq σMaxSq ε δMax α γMin hσMin hSstar hε hδ hα0 hα1 γ hγ0 hγ
    Ctrue hC
  have hσMax : 0 ≤ σMaxSq :=
    le_trans (le_of_lt hσMin) (σMinSq_le_σMaxSq_of_spectralBand hp hd hSstar)
  have hspec := specificationError_bound_unconstrained G hε hσMin hσMax hSstar hC
  obtain ⟨N₀, hN₀⟩ := hc₀_bound hp hd G hσMin hSstar hε hδ hα0 hα1 hγ0 hγ
  refine ⟨N₀, fun hn Ω _ P X hindep hX ↦ ?_⟩
  refine (hN₀ hn X hindep hX).trans (measure_mono fun ω ⟨hpd, hest⟩ ↦ ⟨hpd, ?_⟩)
  exact (frobNorm_sub_le_add _ (graphSolution G Sstar ε) Ctrue).trans (add_le_add hest hspec)

universe u in
/-- Repaired estimation-specification error decomposition using the degree-constrained
specification bound with `\max(\delta_{\max}, \delta_{\mathrm{true}})`
(`cor:decomposition`, `multimargins_main.tex:521-533`). -/
theorem errorDecomposition_of_degree_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {p d : ℕ}, 0 < p → 0 < d →
        ∀ (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
        {Sstar : Fin p → Matrix (Fin d) (Fin d) ℝ}
        {σMinSq σMaxSq ε δMax α γMin : ℝ},
        0 < σMinSq → Sstar ∈ SpectralBandSet p d σMinSq σMaxSq → 0 < ε →
        (∀ i : Fin p, (G.degree i : ℝ) ≤ δMax) → 0 < α → α < 1 →
        {γ : Fin p → ℝ} → 0 < γMin → (∀ i : Fin p, γMin ≤ γ i) →
        {Ctrue : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} →
        Ctrue ∈ GraphicalModelClass G Sstar →
        {δTrue : ℝ} →
        (∀ i : Fin p,
          ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(iotaMap ε Ctrue).val i j‖ ≤ δTrue) →
        ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
          ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
            (X : ∀ i : Fin p,
              Fin (Nat.ceil (γ i * (n : ℝ))) → Ω → EuclideanSpace ℝ (Fin d)),
            (∀ i, iIndepFun (X i) P) →
            (∀ i k, HasLaw (X i k) (multivariateGaussian 0 (Sstar i)) P) →
            let Shat : Fin p → Ω → Matrix (Fin d) (Fin d) ℝ :=
              fun i ω ↦ sampleCov (X i) ω
            let u : ℝ := Real.log (2 * (p : ℝ) / α)
            ENNReal.ofReal (1 - α) ≤ P {ω |
              (∀ i, (Shat i ω).PosDef) ∧
                frobNorm (graphSolution G (fun i ↦ Shat i ω) ε - Ctrue) ≤
                  c₀ * estimationRateConst p δMax σMinSq σMaxSq ε * σMaxSq *
                    Real.sqrt ((p : ℝ) * (d : ℝ) * ((d : ℝ) + u) / (γMin * (n : ℝ))) +
                  min ((Real.sqrt 2 * (lambdaPlus p (max δMax δTrue) σMaxSq ε) ^ 2 / ε) *
                      weightNorm (iotaMap ε Ctrue - defaultGraphWeights G d))
                    (identifiabilityRadius G Sstar ε)} := by
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := nonasymptotic_estimation_error.{u}
  refine ⟨c₀, hc₀_pos, ?_⟩
  intro p d hp hd G _ Sstar σMinSq σMaxSq ε δMax α γMin hσMin hSstar hε hδ hα0 hα1 γ hγ0 hγ
    Ctrue hC δTrue hδTrue
  have hσMax : 0 ≤ σMaxSq :=
    le_trans (le_of_lt hσMin) (σMinSq_le_σMaxSq_of_spectralBand hp hd hSstar)
  have hspec := specificationError_bound_of_degree_le G hε hσMin hσMax hSstar hδ hC hδTrue
  obtain ⟨N₀, hN₀⟩ := hc₀_bound hp hd G hσMin hSstar hε hδ hα0 hα1 hγ0 hγ
  refine ⟨N₀, fun hn Ω _ P X hindep hX ↦ ?_⟩
  refine (hN₀ hn X hindep hX).trans (measure_mono fun ω ⟨hpd, hest⟩ ↦ ⟨hpd, ?_⟩)
  exact (frobNorm_sub_le_add _ (graphSolution G Sstar ε) Ctrue).trans (add_le_add hest hspec)

end SpecificationBounds

end

end Papers.arxiv_2610_40070
