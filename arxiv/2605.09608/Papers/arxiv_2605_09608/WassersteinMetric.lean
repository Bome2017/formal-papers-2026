module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyi Wang, Yifan Yang, Su Lu, Yanggan Gu,
   Pengkai Wang, Wenjun Wang, Zhaoyi Yan, Congkai Xie, Jianmin Wu, Jialun Cao, Shing-Chi Cheung,
   Hongxia Yang, "Geometry Conflict: Explaining and Controlling Forgetting in LLM Continual
   Post-Training", arXiv:2605.09608 (v1), https://arxiv.org/abs/2605.09608. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2605_09608.TaskGeometry
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.FixedPoint

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

/-!
# Shared Bures–Wasserstein Metric, Full-Space Whitening/Recoloring, and Center Mismatch

Formalizes Sections 4.2–4.3, Appendix B (`\label{app:algorithm}`, Algorithm 1
`\label{alg:rcwm_impl}`), and Appendix C Lemma 1 of
Wang et al., *Geometry Conflict: Explaining and Controlling Forgetting in LLM Continual
Post-Training* (`arXiv:2605.09608v1`):

- Constructive Gaussian Wasserstein barycenter `\bar B` solving the fixed-point equation
  `\bar B = ∑ i, ω_i • (\bar B^{1/2} B_i \bar B^{1/2})^{1/2}` and proved to minimize the
  Bures–Wasserstein Fréchet functional `F(M) = ∑ i, ω_i d_B^2(B_i, M)` over `M ≽ 0`, together
  with the arithmetic-mean shared metric `∑ i, ω_i B_i`;
- Implementation-aligned full-space regularized metric
  `\widetilde B = Q \bar B Qᵀ + λ (I - Q Qᵀ)`, its whitening/recoloring transforms `T⁻`, `T⁺`,
  and the induced metric norm `‖X‖_M^2 = tr(X M Xᵀ)`;
- Conflict-gated blended merge `Δ_{merge}`, incremental update `Δ_{inc}`, and telescoping
  property;
- Normalized pairwise task weights `w_{ij} = ω_i ω_j / Z` and Lemma 1 bounding the center
  mismatch `r` by `M * g` (`centerMismatch_le_traceScale_mul_layerConflict_of_isMinOn` and
  `centerMismatch_buresBarycenter_le`), plus the trivial `m = 1` case.

## Main declarations

- `Papers.arxiv_2605_09608.buresFrechetFunctional`, `Papers.arxiv_2605_09608.centerMismatch`,
  `Papers.arxiv_2605_09608.buresBarycenter`,
  `Papers.arxiv_2605_09608.isMinOn_buresFrechetFunctional_buresBarycenter`,
  `Papers.arxiv_2605_09608.sharedMeanMatrix`.
- `Papers.arxiv_2605_09608.fullSpaceMetric`,
  `Papers.arxiv_2605_09608.fullSpaceWhiten`, `Papers.arxiv_2605_09608.fullSpaceRecolor`,
  `Papers.arxiv_2605_09608.metricNormSq`, `Papers.arxiv_2605_09608.metricNorm`.
- `Papers.arxiv_2605_09608.blendedMerge`, `Papers.arxiv_2605_09608.incrementalUpdate`,
  `Papers.arxiv_2605_09608.pairWeightNorm`, `Papers.arxiv_2605_09608.pairWeights`,
  `Papers.arxiv_2605_09608.traceScaleConstant`.
- `Papers.arxiv_2605_09608.centerMismatch_le_traceScale_mul_layerConflict_of_isMinOn`,
  `Papers.arxiv_2605_09608.centerMismatch_buresBarycenter_le`.

## Source correspondence

- `main.tex` (`arXiv:2605.09608v1`), Section 4.2–4.3,
  Appendix B (`\label{app:algorithm}`, Algorithm 1 `\label{alg:rcwm_impl}`), and Appendix C.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_09608

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius NNReal ENNReal

/-! ### 1. Bures–Wasserstein Fréchet Functional and Constructive Barycenter -/

section WassersteinBarycenter

/-- Weighted Bures–Wasserstein Fréchet objective `F(M) = ∑ i, ω_i d_B^2(B_i, M)`. -/
def buresFrechetFunctional {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    (B : Fin m → Matrix r r ℝ) (ω : Fin m → ℝ) (M : Matrix r r ℝ) : ℝ :=
  ∑ i : Fin m, ω i * buresDistSq (B i) M

/-- Definitional expansion of `buresFrechetFunctional`. -/
lemma buresFrechetFunctional_def {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    (B : Fin m → Matrix r r ℝ) (ω : Fin m → ℝ) (M : Matrix r r ℝ) :
    buresFrechetFunctional B ω M = ∑ i : Fin m, ω i * buresDistSq (B i) M := rfl

/-- Symmetry rewrite matching `∑ i, ω_i d_B^2(M, B_i)` on PSD matrices. -/
lemma buresFrechetFunctional_eq_sum_comm {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef) (ω : Fin m → ℝ)
    {M : Matrix r r ℝ} (hM : M.PosSemidef) :
    buresFrechetFunctional B ω M = ∑ i : Fin m, ω i * buresDistSq M (B i) := by
  rw [buresFrechetFunctional_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [buresDistSq_comm (hB i) hM]

/-- Center mismatch `r = ∑ i, ω_i d_B^2(B_i, \bar B)` relative to a candidate shared matrix
`\bar B`. -/
def centerMismatch {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    (B : Fin m → Matrix r r ℝ) (ω : Fin m → ℝ) (Bbar : Matrix r r ℝ) : ℝ :=
  buresFrechetFunctional B ω Bbar

/-- Definitional expansion of `centerMismatch`. -/
lemma centerMismatch_def {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    (B : Fin m → Matrix r r ℝ) (ω : Fin m → ℝ) (Bbar : Matrix r r ℝ) :
    centerMismatch B ω Bbar = ∑ i : Fin m, ω i * buresDistSq (B i) Bbar := rfl

/-- Nonnegativity of `centerMismatch` on PSD matrices with nonnegative weights. -/
lemma centerMismatch_nonneg {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef)
    {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosSemidef) :
    0 ≤ centerMismatch B ω Bbar := by
  rw [centerMismatch_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (buresDistSq_nonneg (hB i) hBbar)

/-- Existence and uniqueness of the positive-definite Gaussian Wasserstein barycenter solving
the matrix fixed-point equation `S = ∑ i, ω_i • (S^{1/2} B_i S^{1/2})^{1/2}`. -/
lemma existsUnique_buresBarycenter {m : ℕ} {r : Type*} [Fintype r]
    {B : Fin m → Matrix r r ℝ} {ω : Fin m → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef) :
    let _ : DecidableEq r := Classical.decEq r
    ∃! S : Matrix r r ℝ, S.PosDef ∧
      S = ∑ i : Fin m, ω i • CFC.sqrt (CFC.sqrt S * B i * CFC.sqrt S) := by
  let _ : DecidableEq r := Classical.decEq r
  let w : Fin m → ℝ≥0 := fun i ↦ NNReal.mk (ω i) (hω0 i)
  have hw : ∑ i : Fin m, w i = 1 := by
    apply NNReal.coe_injective
    simpa [w] using hω1
  have hwi₀ : w i₀ ≠ 0 := by
    intro h
    have : ω i₀ = 0 := congrArg NNReal.toReal h
    linarith
  simpa [w] using
    TauCeti.existsUnique_posDef_eq_sum_smul_sqrt_sqrt_mul_mul_sqrt hw hB hwi₀ hBi₀

/-- Constructive Gaussian Wasserstein barycenter `\bar B` of positive semidefinite matrices
`B_1, ..., B_m` with weights `ω`, defined as the unique positive-definite fixed point of
`S = ∑ i, ω_i • (S^{1/2} B_i S^{1/2})^{1/2}`. -/
def buresBarycenter {m : ℕ} {r : Type*} [Fintype r]
    {B : Fin m → Matrix r r ℝ} {ω : Fin m → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef) :
    Matrix r r ℝ :=
  Classical.choose (existsUnique_buresBarycenter hω0 hω1 hB hi₀ hBi₀).exists

/-- The Gaussian Wasserstein barycenter `buresBarycenter` is positive definite. -/
lemma buresBarycenter_posDef {m : ℕ} {r : Type*} [Fintype r]
    {B : Fin m → Matrix r r ℝ} {ω : Fin m → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef) :
    (buresBarycenter hω0 hω1 hB hi₀ hBi₀).PosDef := by
  rw [buresBarycenter]
  exact (Classical.choose_spec (existsUnique_buresBarycenter hω0 hω1 hB hi₀ hBi₀).exists).1

/-- Fixed-point equation satisfied by `buresBarycenter`. -/
lemma buresBarycenter_fixedPt {m : ℕ} {r : Type*} [Fintype r]
    {B : Fin m → Matrix r r ℝ} {ω : Fin m → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef) :
    let _ : DecidableEq r := Classical.decEq r
    buresBarycenter hω0 hω1 hB hi₀ hBi₀ =
      ∑ i : Fin m, ω i • CFC.sqrt
        (CFC.sqrt (buresBarycenter hω0 hω1 hB hi₀ hBi₀) * B i *
          CFC.sqrt (buresBarycenter hω0 hω1 hB hi₀ hBi₀)) := by
  let _ : DecidableEq r := Classical.decEq r
  rw [buresBarycenter]
  exact (Classical.choose_spec (existsUnique_buresBarycenter hω0 hω1 hB hi₀ hBi₀).exists).2

/-- Any positive-definite solution of the fixed-point equation equals `buresBarycenter`. -/
lemma buresBarycenter_eq_of_fixedPt {m : ℕ} {r : Type*} [Fintype r]
    {B : Fin m → Matrix r r ℝ} {ω : Fin m → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef)
    {S : Matrix r r ℝ} (hS : S.PosDef)
    (hfix : let _ : DecidableEq r := Classical.decEq r
      S = ∑ i : Fin m, ω i • CFC.sqrt (CFC.sqrt S * B i * CFC.sqrt S)) :
    S = buresBarycenter hω0 hω1 hB hi₀ hBi₀ := by
  let _ : DecidableEq r := Classical.decEq r
  exact (existsUnique_buresBarycenter hω0 hω1 hB hi₀ hBi₀).unique ⟨hS, hfix⟩
    ⟨buresBarycenter_posDef hω0 hω1 hB hi₀ hBi₀, buresBarycenter_fixedPt hω0 hω1 hB hi₀ hBi₀⟩

/-- Optimality of `buresBarycenter`: it minimizes `buresFrechetFunctional B ω` over the positive
semidefinite cone `{M | M.PosSemidef}`. -/
theorem isMinOn_buresFrechetFunctional_buresBarycenter {m : ℕ} {r : Type*} [Fintype r]
    [DecidableEq r] {B : Fin m → Matrix r r ℝ} {ω : Fin m → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef) :
    IsMinOn (buresFrechetFunctional B ω) {M : Matrix r r ℝ | M.PosSemidef}
      (buresBarycenter hω0 hω1 hB hi₀ hBi₀) := by
  intro M hM
  change buresFrechetFunctional B ω (buresBarycenter hω0 hω1 hB hi₀ hBi₀) ≤
    buresFrechetFunctional B ω M
  set S := buresBarycenter hω0 hω1 hB hi₀ hBi₀
  have hS : S.PosDef := buresBarycenter_posDef hω0 hω1 hB hi₀ hBi₀
  have hfix : S = ∑ i : Fin m, ω i • CFC.sqrt (CFC.sqrt S * B i * CFC.sqrt S) :=
    buresBarycenter_fixedPt hω0 hω1 hB hi₀ hBi₀
  let w : Fin m → ℝ≥0 := fun i ↦ NNReal.mk (ω i) (hω0 i)
  have hw : ∑ i : Fin m, w i = 1 := by
    apply NNReal.coe_injective
    simpa [w] using hω1
  let μ : Fin m → MeasureTheory.Measure (EuclideanSpace ℝ r) :=
    fun i ↦ ProbabilityTheory.multivariateGaussian 0 (B i)
  let ν : MeasureTheory.Measure (EuclideanSpace ℝ r) :=
    ProbabilityTheory.multivariateGaussian 0 M
  have hcov : ∀ j : Fin m, TauCeti.covMatrix (μ j) = B j := fun j ↦
    TauCeti.Probability.covMatrix_multivariateGaussian _ (hB j)
  have hfix_cov : S = ∑ j : Fin m, (w j : ℝ) •
      CFC.sqrt (CFC.sqrt S * TauCeti.covMatrix (μ j) * CFC.sqrt S) := by
    simpa [hcov, w] using hfix
  have hbound := TauCeti.sum_mul_ofReal_gaussianWassersteinSq_le (w := w) (μ := μ) hw
    (fun _ ↦ ProbabilityTheory.IsGaussian.memLp_two_id) hS hfix_cov ν
  have hmean : ∀ j, ∫ y, y ∂μ j = 0 := fun _ ↦
    ProbabilityTheory.integral_id_multivariateGaussian
  simp only [hmean, smul_zero, Finset.sum_const_zero] at hbound
  have hLHS : ∑ j : Fin m, (w j : ℝ≥0∞) *
        ENNReal.ofReal (TauCeti.gaussianWassersteinSq 0 0 S (TauCeti.covMatrix (μ j))) =
      ENNReal.ofReal (buresFrechetFunctional B ω S) := by
    rw [buresFrechetFunctional_eq_sum_comm hB ω hS.posSemidef,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (hω0 i) (buresDistSq_nonneg hS.posSemidef (hB i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcov i, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (w i).coe_nonneg]
    rfl
  have hRHS : ∑ j : Fin m, (w j : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν (μ j) ^ 2 =
      ENNReal.ofReal (buresFrechetFunctional B ω M) := by
    rw [buresFrechetFunctional_eq_sum_comm hB ω hM,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hω0 i) (buresDistSq_nonneg hM (hB i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw2 := MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef
      hM (hB i) 0 0
    rw [← ENNReal.rpow_two, hw2, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (w i).coe_nonneg]
    rfl
  rw [hLHS, hRHS] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω0 i) (buresDistSq_nonneg (hB i) hM))).mp hbound

/-- When `m = 1` with unit weight, the Wasserstein barycenter coincides with `B 0`. -/
lemma buresBarycenter_fin_one {r : Type*} [Fintype r]
    {B : Fin 1 → Matrix r r ℝ} {ω : Fin 1 → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin 1, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) (hi₀ : 0 < ω 0) (hB0 : (B 0).PosDef) :
    buresBarycenter hω0 hω1 hB hi₀ hB0 = B 0 := by
  classical
  have hωval : ω 0 = 1 := by simpa [Fin.sum_univ_one] using hω1
  have hfix : B 0 = ∑ i : Fin 1,
      ω i • CFC.sqrt (CFC.sqrt (B 0) * B i * CFC.sqrt (B 0)) := by
    rw [Fin.sum_univ_one, hωval, one_smul]
    have hsq : CFC.sqrt (B 0) * B 0 * CFC.sqrt (B 0) = B 0 ^ 2 := by
      have hss : CFC.sqrt (B 0) * CFC.sqrt (B 0) = B 0 :=
        CFC.sqrt_mul_sqrt_self (B 0) hB0.posSemidef.nonneg
      calc CFC.sqrt (B 0) * B 0 * CFC.sqrt (B 0)
          = CFC.sqrt (B 0) * (CFC.sqrt (B 0) * CFC.sqrt (B 0)) * CFC.sqrt (B 0) := by rw [hss]
        _ = (CFC.sqrt (B 0) * CFC.sqrt (B 0)) * (CFC.sqrt (B 0) * CFC.sqrt (B 0)) := by
            simp only [Matrix.mul_assoc]
        _ = B 0 ^ 2 := by rw [hss, sq]
    rw [hsq, CFC.sqrt_sq (B 0) hB0.posSemidef.nonneg]
  exact (buresBarycenter_eq_of_fixedPt hω0 hω1 hB (i₀ := (0 : Fin 1))
    hi₀ hB0 hB0 hfix).symm

/-- Arithmetic-mean shared covariance matrix `B_{shared} = ∑ i, ω_i B_i`. -/
def sharedMeanMatrix {m : ℕ} {r : Type*} (B : Fin m → Matrix r r ℝ) (ω : Fin m → ℝ) :
    Matrix r r ℝ :=
  ∑ i : Fin m, ω i • B i

/-- Definitional expansion of `sharedMeanMatrix`. -/
lemma sharedMeanMatrix_def {m : ℕ} {r : Type*} (B : Fin m → Matrix r r ℝ) (ω : Fin m → ℝ) :
    sharedMeanMatrix B ω = ∑ i : Fin m, ω i • B i := rfl

/-- `sharedMeanMatrix` is positive semidefinite when weights are nonnegative and each `B_i` is
positive semidefinite. -/
lemma posSemidef_sharedMeanMatrix {m : ℕ} {r : Type*}
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef)
    {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (sharedMeanMatrix B ω).PosSemidef := by
  rw [sharedMeanMatrix_def]
  exact Finset.sum_induction (fun i ↦ ω i • B i) Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ (hB i).smul (hω i)

/-- `sharedMeanMatrix` is positive definite when all `B_i` are PSD, weights are nonnegative, and
some positively weighted `B_{i₀}` is positive definite. -/
lemma posDef_sharedMeanMatrix {m : ℕ} {r : Type*}
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef)
    {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef) :
    (sharedMeanMatrix B ω).PosDef := by
  classical
  rw [sharedMeanMatrix_def]
  have hterm : (ω i₀ • B i₀).PosDef := hBi₀.smul hi₀
  have hrest : (∑ i ∈ Finset.univ.erase i₀, ω i • B i).PosSemidef :=
    Finset.sum_induction (fun i ↦ ω i • B i) Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ (hB i).smul (hω i)
  have hsum : ∑ i : Fin m, ω i • B i =
      (∑ i ∈ Finset.univ.erase i₀, ω i • B i) + ω i₀ • B i₀ := by
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun i ↦ ω i • B i) (Finset.mem_univ i₀)]
  rw [hsum]
  exact Matrix.PosDef.posSemidef_add hrest hterm

end WassersteinBarycenter

/-! ### 2. Full-Space Regularized Metric, Whitening/Recoloring, and Metric Norm -/

section FullSpaceMetric

/-- Implementation-aligned full-space regularized metric
`\widetilde B = Q \bar B Qᵀ + λ (I - Q Qᵀ)`. -/
def fullSpaceMetric {dIn r : Type*} [Fintype r] [DecidableEq dIn]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) : Matrix dIn dIn ℝ :=
  Q * Bbar * Qᵀ + lam • (1 - Q * Qᵀ)

/-- Definitional expansion of `fullSpaceMetric`. -/
lemma fullSpaceMetric_def {dIn r : Type*} [Fintype r] [DecidableEq dIn]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) :
    fullSpaceMetric Q Bbar lam = Q * Bbar * Qᵀ + lam • (1 - Q * Qᵀ) := rfl

private lemma orthComplement_isSymm {dIn r : Type*} [Fintype r] [DecidableEq dIn]
    (Q : Matrix dIn r ℝ) : (1 - Q * Qᵀ : Matrix dIn dIn ℝ)ᵀ = 1 - Q * Qᵀ := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma orthComplement_idem {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r] {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) :
    (1 - Q * Qᵀ : Matrix dIn dIn ℝ) * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
  have hqq : (Q * Qᵀ) * (Q * Qᵀ) = Q * Qᵀ := by
    calc (Q * Qᵀ) * (Q * Qᵀ) = Q * (Qᵀ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [hQ, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hqq]
  simp only [Matrix.one_mul, Matrix.mul_one]
  abel

private lemma orthComplement_posSemidef {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r] {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) :
    (1 - Q * Qᵀ : Matrix dIn dIn ℝ).PosSemidef := by
  have heq : (1 - Q * Qᵀ)ᴴ * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, orthComplement_isSymm,
      orthComplement_idem hQ]
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Symmetry of `fullSpaceMetric` when `\bar B` is symmetric. -/
lemma isSymm_fullSpaceMetric {dIn r : Type*} [Fintype r] [DecidableEq dIn]
    (Q : Matrix dIn r ℝ) {Bbar : Matrix r r ℝ} (hBbar : Bbar.IsSymm) (lam : ℝ) :
    (fullSpaceMetric Q Bbar lam).IsSymm := by
  rw [fullSpaceMetric_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
    orthComplement_isSymm, hBbar.eq, Matrix.mul_assoc]

/-- `fullSpaceMetric` is positive semidefinite when `\bar B` is PSD, `0 ≤ λ`, and `Qᵀ Q = I`. -/
lemma posSemidef_fullSpaceMetric {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (fullSpaceMetric Q Bbar lam).PosSemidef := by
  rw [fullSpaceMetric_def]
  have hproj : (Q * Bbar * Qᵀ).PosSemidef := by
    have heq : (Qᵀ)ᴴ * Bbar * Qᵀ = Q * Bbar * Qᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [← heq]
    exact hBbar.conjTranspose_mul_mul_same Qᵀ
  exact hproj.add ((orthComplement_posSemidef hQ).smul hlam)

/-- `fullSpaceMetric` is positive definite when `\bar B` is PD, `0 < λ`, and `Qᵀ Q = I`. -/
lemma posDef_fullSpaceMetric {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    (fullSpaceMetric Q Bbar lam).PosDef := by
  classical
  refine (Matrix.posDef_iff_dotProduct_mulVec).2 ⟨isSymm_fullSpaceMetric Q hBbar.isHermitian lam,
    fun x hx ↦ ?_⟩
  set y : r → ℝ := Qᵀ *ᵥ x
  set P : Matrix dIn dIn ℝ := 1 - Q * Qᵀ
  have hP_posSemidef : P.PosSemidef := orthComplement_posSemidef hQ
  have hquad_P : star x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    calc star x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ ((P * P) *ᵥ x) := by
          rw [star_trivial, orthComplement_idem hQ]
      _ = x ⬝ᵥ (P *ᵥ (P *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
      _ = (Pᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [orthComplement_isSymm]
  have hquad_B : star x ⬝ᵥ ((Q * Bbar * Qᵀ) *ᵥ x) = star y ⬝ᵥ (Bbar *ᵥ y) := by
    calc star x ⬝ᵥ ((Q * Bbar * Qᵀ) *ᵥ x)
        = x ⬝ᵥ (Q *ᵥ (Bbar *ᵥ y)) := by
          simp only [y, star_trivial, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (Qᵀ *ᵥ x) ⬝ᵥ (Bbar *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = star y ⬝ᵥ (Bbar *ᵥ y) := rfl
  have hdecomp : star x ⬝ᵥ (fullSpaceMetric Q Bbar lam *ᵥ x) =
      star y ⬝ᵥ (Bbar *ᵥ y) + lam * (star x ⬝ᵥ (P *ᵥ x)) := by
    rw [fullSpaceMetric_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hquad_B]
  rw [hdecomp]
  by_cases hy : y = 0
  · have hPx : P *ᵥ x = x := by
      simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      change x - Q *ᵥ y = x
      rw [hy, Matrix.mulVec_zero, sub_zero]
    have hP_pos : 0 < star x ⬝ᵥ (P *ᵥ x) := by
      rw [hquad_P, hPx]
      simpa only [Matrix.one_mulVec, star_trivial] using
        (Matrix.PosDef.one (n := dIn) (R := ℝ)).dotProduct_mulVec_pos hx
    have hB0 : star y ⬝ᵥ (Bbar *ᵥ y) = 0 := by rw [hy, Matrix.mulVec_zero, dotProduct_zero]
    rw [hB0, zero_add]
    exact mul_pos hlam hP_pos
  · have hB_pos : 0 < star y ⬝ᵥ (Bbar *ᵥ y) := hBbar.dotProduct_mulVec_pos hy
    have hP_nonneg : 0 ≤ star x ⬝ᵥ (P *ᵥ x) := hP_posSemidef.dotProduct_mulVec_nonneg x
    linarith [mul_nonneg hlam.le hP_nonneg]

/-- Full-space recoloring matrix factor `Q \bar B^{1/2} Qᵀ + √λ (I - Q Qᵀ)`. -/
def fullSpaceRecolorFactor {dIn r : Type*} [Fintype r] [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) : Matrix dIn dIn ℝ :=
  Q * CFC.sqrt Bbar * Qᵀ + Real.sqrt lam • (1 - Q * Qᵀ)

/-- Definitional expansion of `fullSpaceRecolorFactor`. -/
lemma fullSpaceRecolorFactor_def {dIn r : Type*} [Fintype r] [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) :
    fullSpaceRecolorFactor Q Bbar lam =
      Q * CFC.sqrt Bbar * Qᵀ + Real.sqrt lam • (1 - Q * Qᵀ) := rfl

/-- Full-space whitening matrix factor `Q (\bar B^{1/2})⁻¹ Qᵀ + (√λ)⁻¹ (I - Q Qᵀ)`. -/
def fullSpaceWhitenFactor {dIn r : Type*} [Fintype r] [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) : Matrix dIn dIn ℝ :=
  Q * (CFC.sqrt Bbar)⁻¹ * Qᵀ + (Real.sqrt lam)⁻¹ • (1 - Q * Qᵀ)

/-- Definitional expansion of `fullSpaceWhitenFactor`. -/
lemma fullSpaceWhitenFactor_def {dIn r : Type*} [Fintype r] [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) :
    fullSpaceWhitenFactor Q Bbar lam =
      Q * (CFC.sqrt Bbar)⁻¹ * Qᵀ + (Real.sqrt lam)⁻¹ • (1 - Q * Qᵀ) := rfl

private lemma orth_block_mul_orthComplement {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r] {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) (M : Matrix r r ℝ) :
    (Q * M * Qᵀ) * (1 - Q * Qᵀ) = 0 := by
  calc (Q * M * Qᵀ) * (1 - Q * Qᵀ)
      = Q * M * Qᵀ - Q * M * (Qᵀ * Q) * Qᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hQ, Matrix.mul_one, sub_self]

private lemma orthComplement_mul_orth_block {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r] {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) (M : Matrix r r ℝ) :
    (1 - Q * Qᵀ) * (Q * M * Qᵀ) = 0 := by
  calc (1 - Q * Qᵀ) * (Q * M * Qᵀ)
      = Q * M * Qᵀ - Q * (Qᵀ * Q) * M * Qᵀ := by
        rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hQ, Matrix.mul_one, sub_self]

private lemma orth_block_mul_orth_block {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq r] {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) (M N : Matrix r r ℝ) :
    (Q * M * Qᵀ) * (Q * N * Qᵀ) = Q * (M * N) * Qᵀ := by
  calc (Q * M * Qᵀ) * (Q * N * Qᵀ)
      = Q * M * (Qᵀ * Q) * N * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (M * N) * Qᵀ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The recoloring factor squares to `fullSpaceMetric Q Bbar lam`. -/
lemma fullSpaceRecolorFactor_sq {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    fullSpaceRecolorFactor Q Bbar lam * fullSpaceRecolorFactor Q Bbar lam =
      fullSpaceMetric Q Bbar lam := by
  rw [fullSpaceRecolorFactor_def, fullSpaceMetric_def]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, orth_block_mul_orth_block hQ,
    orth_block_mul_orthComplement hQ, orthComplement_mul_orth_block hQ,
    orthComplement_idem hQ, CFC.sqrt_mul_sqrt_self Bbar hBbar.nonneg, smul_smul,
    Real.mul_self_sqrt hlam]
  simp only [smul_zero, add_zero, zero_add]

/-- The recoloring factor is positive semidefinite. -/
lemma posSemidef_fullSpaceRecolorFactor {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) (Bbar : Matrix r r ℝ) (lam : ℝ) :
    (fullSpaceRecolorFactor Q Bbar lam).PosSemidef := by
  rw [fullSpaceRecolorFactor_def]
  have hsqrtB : (CFC.sqrt Bbar).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hproj : (Q * CFC.sqrt Bbar * Qᵀ).PosSemidef := by
    have heq : (Qᵀ)ᴴ * CFC.sqrt Bbar * Qᵀ = Q * CFC.sqrt Bbar * Qᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [← heq]
    exact hsqrtB.conjTranspose_mul_mul_same Qᵀ
  exact hproj.add ((orthComplement_posSemidef hQ).smul (Real.sqrt_nonneg lam))

/-- `fullSpaceRecolorFactor` equals `CFC.sqrt (fullSpaceMetric Q Bbar lam)`. -/
lemma fullSpaceRecolorFactor_eq_sqrt {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    fullSpaceRecolorFactor Q Bbar lam = CFC.sqrt (fullSpaceMetric Q Bbar lam) := by
  symm
  rw [CFC.sqrt_eq_iff _ _ (posSemidef_fullSpaceMetric hQ hBbar hlam).nonneg
    (posSemidef_fullSpaceRecolorFactor hQ Bbar lam).nonneg,
    fullSpaceRecolorFactor_sq hQ hBbar hlam]

/-- Left-inverse relation `fullSpaceWhitenFactor * fullSpaceRecolorFactor = 1`. -/
lemma fullSpaceWhitenFactor_mul_recolorFactor {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    fullSpaceWhitenFactor Q Bbar lam * fullSpaceRecolorFactor Q Bbar lam = 1 := by
  have hunit : IsUnit (CFC.sqrt Bbar) := hBbar.isStrictlyPositive.isUnit_cfcSqrt Bbar
  let _ : Invertible (CFC.sqrt Bbar) := hunit.invertible
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [fullSpaceWhitenFactor_def, fullSpaceRecolorFactor_def]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, orth_block_mul_orth_block hQ,
    orth_block_mul_orthComplement hQ, orthComplement_mul_orth_block hQ,
    orthComplement_idem hQ, Matrix.inv_mul_of_invertible, smul_smul, mul_inv_cancel₀ hs]
  simp only [Matrix.mul_one, smul_zero, add_zero, zero_add, one_smul]
  abel

/-- Right-inverse relation `fullSpaceRecolorFactor * fullSpaceWhitenFactor = 1`. -/
lemma fullSpaceRecolorFactor_mul_whitenFactor {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    fullSpaceRecolorFactor Q Bbar lam * fullSpaceWhitenFactor Q Bbar lam = 1 := by
  have hunit : IsUnit (CFC.sqrt Bbar) := hBbar.isStrictlyPositive.isUnit_cfcSqrt Bbar
  let _ : Invertible (CFC.sqrt Bbar) := hunit.invertible
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [fullSpaceRecolorFactor_def, fullSpaceWhitenFactor_def]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, orth_block_mul_orth_block hQ,
    orth_block_mul_orthComplement hQ, orthComplement_mul_orth_block hQ,
    orthComplement_idem hQ, Matrix.mul_inv_of_invertible, smul_smul, inv_mul_cancel₀ hs]
  simp only [Matrix.mul_one, smul_zero, add_zero, zero_add, one_smul]
  abel

/-- Full-space whitening operator `\mathcal{T}^-_{Q, \bar B, \lambda}(\Delta)` acting on the
right by `fullSpaceWhitenFactor Q Bbar lam`. -/
def fullSpaceWhiten {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) (Δ : Matrix dOut dIn ℝ) :
    Matrix dOut dIn ℝ :=
  Δ * fullSpaceWhitenFactor Q Bbar lam

/-- Definitional expansion of `fullSpaceWhiten`. -/
lemma fullSpaceWhiten_def {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) (Δ : Matrix dOut dIn ℝ) :
    fullSpaceWhiten Q Bbar lam Δ = Δ * fullSpaceWhitenFactor Q Bbar lam := rfl

/-- Full-space recoloring operator `\mathcal{T}^+_{Q, \bar B, \lambda}(\tilde\Delta)` acting on
the right by `fullSpaceRecolorFactor Q Bbar lam`. -/
def fullSpaceRecolor {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) (Δtilde : Matrix dOut dIn ℝ) :
    Matrix dOut dIn ℝ :=
  Δtilde * fullSpaceRecolorFactor Q Bbar lam

/-- Definitional expansion of `fullSpaceRecolor`. -/
lemma fullSpaceRecolor_def {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    (Q : Matrix dIn r ℝ) (Bbar : Matrix r r ℝ) (lam : ℝ) (Δtilde : Matrix dOut dIn ℝ) :
    fullSpaceRecolor Q Bbar lam Δtilde = Δtilde * fullSpaceRecolorFactor Q Bbar lam := rfl

/-- Full-space recoloring followed by full-space whitening is the identity. -/
lemma fullSpaceWhiten_fullSpaceRecolor {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (Δ : Matrix dOut dIn ℝ) :
    fullSpaceWhiten Q Bbar lam (fullSpaceRecolor Q Bbar lam Δ) = Δ := by
  rw [fullSpaceWhiten_def, fullSpaceRecolor_def, Matrix.mul_assoc,
    fullSpaceRecolorFactor_mul_whitenFactor hQ hBbar hlam, Matrix.mul_one]

/-- Full-space whitening followed by full-space recoloring is the identity. -/
lemma fullSpaceRecolor_fullSpaceWhiten {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (Δ : Matrix dOut dIn ℝ) :
    fullSpaceRecolor Q Bbar lam (fullSpaceWhiten Q Bbar lam Δ) = Δ := by
  rw [fullSpaceRecolor_def, fullSpaceWhiten_def, Matrix.mul_assoc,
    fullSpaceWhitenFactor_mul_recolorFactor hQ hBbar hlam, Matrix.mul_one]

/-- Equivalence between full-space and projected whitening when `Qᵀ Q = 1`: projecting
`fullSpaceWhiten Q Bbar lam Δ` onto `Q` gives `(Δ * Q) * (\bar B^{1/2})⁻¹`. -/
lemma fullSpaceWhiten_mul_basis {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) (Bbar : Matrix r r ℝ) (lam : ℝ)
    (Δ : Matrix dOut dIn ℝ) :
    fullSpaceWhiten Q Bbar lam Δ * Q = Δ * Q * (CFC.sqrt Bbar)⁻¹ := by
  have hPQ : (1 - Q * Qᵀ) * Q = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, sub_self]
  rw [fullSpaceWhiten_def, fullSpaceWhitenFactor_def, Matrix.mul_assoc, Matrix.add_mul,
    Matrix.smul_mul, hPQ, smul_zero, add_zero]
  calc Δ * (Q * (CFC.sqrt Bbar)⁻¹ * Qᵀ * Q)
      = Δ * (Q * (CFC.sqrt Bbar)⁻¹ * (Qᵀ * Q)) := by simp only [Matrix.mul_assoc]
    _ = Δ * Q * (CFC.sqrt Bbar)⁻¹ := by
        rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Equivalence between full-space and projected recoloring when `Qᵀ Q = 1`: on matrices
`Δtilde * Qᵀ` in the row space of `Qᵀ`, `fullSpaceRecolor` equals `Δtilde * \bar B^{1/2} * Qᵀ`. -/
lemma fullSpaceRecolor_mul_transpose {dOut dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) (Bbar : Matrix r r ℝ) (lam : ℝ)
    (Δtilde : Matrix dOut r ℝ) :
    fullSpaceRecolor Q Bbar lam (Δtilde * Qᵀ) = Δtilde * CFC.sqrt Bbar * Qᵀ := by
  have hQP : Qᵀ * (1 - Q * Qᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
  rw [fullSpaceRecolor_def, fullSpaceRecolorFactor_def, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.mul_smul]
  calc Δtilde * (Qᵀ * (Q * CFC.sqrt Bbar * Qᵀ) + Real.sqrt lam • (Qᵀ * (1 - Q * Qᵀ)))
      = Δtilde * ((Qᵀ * Q) * CFC.sqrt Bbar * Qᵀ) := by
        rw [hQP, smul_zero, add_zero]; simp only [Matrix.mul_assoc]
    _ = Δtilde * CFC.sqrt Bbar * Qᵀ := by
        rw [hQ, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Squared metric-induced norm `‖X‖_M^2 = tr(X M Xᵀ)` for a matrix `X` and metric `M`. -/
def metricNormSq {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (X : Matrix dOut dIn ℝ) : ℝ :=
  (X * M * Xᵀ).trace

/-- Definitional expansion of `metricNormSq`. -/
lemma metricNormSq_def {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (X : Matrix dOut dIn ℝ) :
    metricNormSq M X = (X * M * Xᵀ).trace := rfl

/-- Nonnegativity of `metricNormSq` when `M` is positive semidefinite. -/
lemma metricNormSq_nonneg {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    {M : Matrix dIn dIn ℝ} (hM : M.PosSemidef) (X : Matrix dOut dIn ℝ) :
    0 ≤ metricNormSq M X := by
  rw [metricNormSq_def]
  have hpsd : (X * M * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.mul_mul_conjTranspose_same X
  exact hpsd.trace_nonneg

/-- Metric-induced norm `‖X‖_M = √(tr(X M Xᵀ))`. -/
def metricNorm {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (X : Matrix dOut dIn ℝ) : ℝ :=
  Real.sqrt (metricNormSq M X)

/-- Definitional expansion of `metricNorm`. -/
lemma metricNorm_def {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (X : Matrix dOut dIn ℝ) :
    metricNorm M X = Real.sqrt (metricNormSq M X) := rfl

/-- Nonnegativity of `metricNorm`. -/
lemma metricNorm_nonneg {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (X : Matrix dOut dIn ℝ) : 0 ≤ metricNorm M X :=
  Real.sqrt_nonneg _

/-- Squared identity `(metricNorm M X)^2 = metricNormSq M X` when `M` is PSD. -/
lemma metricNorm_sq {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    {M : Matrix dIn dIn ℝ} (hM : M.PosSemidef) (X : Matrix dOut dIn ℝ) :
    metricNorm M X ^ 2 = metricNormSq M X :=
  Real.sq_sqrt (metricNormSq_nonneg hM X)

/-- Scaling identity `metricNormSq M (c • X) = c^2 * metricNormSq M X`. -/
@[simp, grind =]
lemma metricNormSq_smul {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (c : ℝ) (X : Matrix dOut dIn ℝ) :
    metricNormSq M (c • X) = c ^ 2 * metricNormSq M X := by
  rw [metricNormSq_def, metricNormSq_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Absolute homogeneity `metricNorm M (c • X) = |c| * metricNorm M X`. -/
lemma metricNorm_smul {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (c : ℝ) (X : Matrix dOut dIn ℝ) :
    metricNorm M (c • X) = |c| * metricNorm M X := by
  rw [metricNorm_def, metricNorm_def, metricNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Positive homogeneity `metricNorm M (c • X) = c * metricNorm M X` for `0 ≤ c`. -/
lemma metricNorm_smul_of_nonneg {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) {c : ℝ} (hc : 0 ≤ c) (X : Matrix dOut dIn ℝ) :
    metricNorm M (c • X) = c * metricNorm M X := by
  rw [metricNorm_smul, abs_of_nonneg hc]

/-- Negation invariance `metricNorm M (-X) = metricNorm M X`. -/
@[simp, grind =]
lemma metricNorm_neg {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (X : Matrix dOut dIn ℝ) :
    metricNorm M (-X) = metricNorm M X := by
  rw [← neg_one_smul ℝ X, metricNorm_smul, abs_neg, abs_one, one_mul]

/-- Symmetry of metric distance `metricNorm M (X - Y) = metricNorm M (Y - X)`. -/
lemma metricNorm_sub_comm {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (X Y : Matrix dOut dIn ℝ) :
    metricNorm M (X - Y) = metricNorm M (Y - X) := by
  rw [← neg_sub Y X, metricNorm_neg]

/-- The squared metric norm under `fullSpaceMetric` equals the squared Frobenius norm of the
full-space recolored update: `‖T⁺(Δ)‖_F^2 = ‖Δ‖_{\widetilde B}^2`. -/
lemma frobenius_norm_sq_fullSpaceRecolor {dOut dIn r : Type*} [Fintype dOut] [Fintype dIn]
    [Fintype r] [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (Δ : Matrix dOut dIn ℝ) :
    ‖fullSpaceRecolor Q Bbar lam Δ‖ ^ 2 = metricNormSq (fullSpaceMetric Q Bbar lam) Δ := by
  have hsym : (fullSpaceRecolorFactor Q Bbar lam)ᵀ = fullSpaceRecolorFactor Q Bbar lam := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_fullSpaceRecolorFactor hQ Bbar lam).isHermitian.eq
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, fullSpaceRecolor_def,
    Matrix.transpose_mul, hsym, Matrix.mul_assoc,
    ← Matrix.mul_assoc (fullSpaceRecolorFactor Q Bbar lam),
    fullSpaceRecolorFactor_sq hQ hBbar hlam, ← Matrix.mul_assoc, ← metricNormSq_def]

/-- The squared metric norm of the full-space whitened update equals its squared Frobenius norm:
`‖T⁻(Δ)‖_{\widetilde B}^2 = ‖Δ‖_F^2`. -/
lemma metricNormSq_fullSpaceWhiten {dOut dIn r : Type*} [Fintype dOut] [Fintype dIn]
    [Fintype r] [DecidableEq dIn] [DecidableEq r]
    {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) {Bbar : Matrix r r ℝ} (hBbar : Bbar.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (Δ : Matrix dOut dIn ℝ) :
    metricNormSq (fullSpaceMetric Q Bbar lam) (fullSpaceWhiten Q Bbar lam Δ) = ‖Δ‖ ^ 2 := by
  rw [← frobenius_norm_sq_fullSpaceRecolor hQ hBbar.posSemidef hlam.le,
    fullSpaceRecolor_fullSpaceWhiten hQ hBbar hlam Δ]

end FullSpaceMetric

/-! ### 3. Blended Merge and Incremental Continual Update -/

section MergeAndIncremental

/-- Conflict-gated blended update `Δ_{merge} = α • Δ_{geo} + (1 - α) • Δ_{plain}`. -/
def blendedMerge {E : Type*} [SMul ℝ E] [Add E] (alpha : ℝ) (ΔGeo ΔPlain : E) : E :=
  alpha • ΔGeo + (1 - alpha) • ΔPlain

/-- Definitional expansion of `blendedMerge`. -/
lemma blendedMerge_def {E : Type*} [SMul ℝ E] [Add E] (alpha : ℝ) (ΔGeo ΔPlain : E) :
    blendedMerge alpha ΔGeo ΔPlain = alpha • ΔGeo + (1 - alpha) • ΔPlain := rfl

/-- Displacement from the plain merge:
`blendedMerge α Δ_{geo} Δ_{plain} - Δ_{plain} = α • (Δ_{geo} - Δ_{plain})`. -/
lemma blendedMerge_sub_plain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (alpha : ℝ) (ΔGeo ΔPlain : E) :
    blendedMerge alpha ΔGeo ΔPlain - ΔPlain = alpha • (ΔGeo - ΔPlain) := by
  rw [blendedMerge_def]
  calc alpha • ΔGeo + (1 - alpha) • ΔPlain - ΔPlain
      = alpha • ΔGeo + ((1 : ℝ) - alpha) • ΔPlain - (1 : ℝ) • ΔPlain := by rw [one_smul]
    _ = alpha • ΔGeo - alpha • ΔPlain := by
        rw [sub_smul, one_smul]; abel
    _ = alpha • (ΔGeo - ΔPlain) := (smul_sub alpha ΔGeo ΔPlain).symm

/-- Displacement from the geometry-aware merge:
`blendedMerge α Δ_{geo} Δ_{plain} - Δ_{geo} = (1 - α) • (Δ_{plain} - Δ_{geo})`. -/
lemma blendedMerge_sub_geo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (alpha : ℝ) (ΔGeo ΔPlain : E) :
    blendedMerge alpha ΔGeo ΔPlain - ΔGeo = (1 - alpha) • (ΔPlain - ΔGeo) := by
  rw [blendedMerge_def]
  calc alpha • ΔGeo + (1 - alpha) • ΔPlain - ΔGeo
      = alpha • ΔGeo + (1 - alpha) • ΔPlain - (alpha + (1 - alpha)) • ΔGeo := by
        rw [add_sub_cancel, one_smul]
    _ = (1 - alpha) • ΔPlain - (1 - alpha) • ΔGeo := by
        rw [add_smul]; abel
    _ = (1 - alpha) • (ΔPlain - ΔGeo) := (smul_sub (1 - alpha) ΔPlain ΔGeo).symm

/-- Incremental continual update `Δ_{inc,t} = Δ_{merge,t} - Δ_{merge,t-1}`. -/
def incrementalUpdate {E : Type*} [Sub E] (mergePrev mergeCurr : E) : E :=
  mergeCurr - mergePrev

/-- Definitional expansion of `incrementalUpdate`. -/
lemma incrementalUpdate_def {E : Type*} [Sub E] (mergePrev mergeCurr : E) :
    incrementalUpdate mergePrev mergeCurr = mergeCurr - mergePrev := rfl

/-- Telescoping property for the incremental continual update rule when step size `η` is constant
and `Δ_{merge,0} = 0`. -/
lemma continualUpdate_telescope {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℕ → E) (merge : ℕ → E) (η : ℝ) (hmerge0 : merge 0 = 0)
    (hstep : ∀ t : ℕ, θ (t + 1) = θ t + η • incrementalUpdate (merge t) (merge (t + 1)))
    (T : ℕ) :
    θ T = θ 0 + η • merge T := by
  induction T with
  | zero => simp [hmerge0]
  | succ T ih =>
    rw [hstep T, incrementalUpdate_def, ih, add_assoc, ← smul_add, add_sub_cancel]

end MergeAndIncremental

/-! ### 4. Pairwise Weight Normalization and Lemma 1 (Center Mismatch Bound) -/

section CenterMismatchLemma

/-- Normalization constant `Z = ∑_{i < j} ω_i ω_j`. -/
def pairWeightNorm {m : ℕ} (ω : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ω i * ω j

/-- Definitional expansion of `pairWeightNorm`. -/
lemma pairWeightNorm_def {m : ℕ} (ω : Fin m → ℝ) :
    pairWeightNorm ω = ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ω i * ω j := rfl

/-- Normalized pairwise weights `w_{ij} = ω_i ω_j / Z`. -/
def pairWeights {m : ℕ} (ω : Fin m → ℝ) (i j : Fin m) : ℝ :=
  ω i * ω j / pairWeightNorm ω

/-- Definitional expansion of `pairWeights`. -/
lemma pairWeights_def {m : ℕ} (ω : Fin m → ℝ) (i j : Fin m) :
    pairWeights ω i j = ω i * ω j / pairWeightNorm ω := rfl

private lemma sum_univ_univ_eq_two_mul_sum_Ioi {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, f i j = f j i) :
    ∑ i : Fin m, ∑ j : Fin m, f i j =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j := by
  have hsplit : ∀ i : Fin m,
      ∑ j : Fin m, f i j =
        f i i + ∑ j ∈ Finset.Ioi i, f i j + ∑ j ∈ Finset.Iio i, f i j := fun i ↦ by
    have hs1 : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_Ioi] at hj1
      rw [Finset.mem_Iio] at hj2
      exact (lt_asymm hj1 hj2).elim
    have hmem : i ∉ Finset.Ioi i ∪ Finset.Iio i := by
      simp [Finset.mem_Ioi, Finset.mem_Iio]
    have huniv : Finset.univ = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    conv_lhs => rw [huniv, Finset.sum_insert hmem, Finset.sum_union hs1]
    ring
  simp_rw [hsplit, hdiag, zero_add, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin m, ∑ j ∈ Finset.Iio i, f i j =
      ∑ j : Fin m, ∑ i ∈ Finset.Ioi j, f j i := by
    have hbij : ∑ i : Fin m, ∑ j ∈ Finset.Iio i, f i j =
        ∑ i : Fin m, ∑ j : Fin m, if j < i then f i j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [Finset.mem_Iio]
    have hbij2 : ∑ j : Fin m, ∑ i ∈ Finset.Ioi j, f j i =
        ∑ j : Fin m, ∑ i : Fin m, if j < i then f j i else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp [Finset.mem_Ioi]
    rw [hbij, hbij2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [exact hsym i j; rfl]
  rw [hswap]
  ring

/-- Identity `2 Z = (∑ i, ω_i)^2 - ∑ i, ω_i^2`. -/
lemma two_mul_pairWeightNorm {m : ℕ} (ω : Fin m → ℝ) :
    2 * pairWeightNorm ω = (∑ i : Fin m, ω i) ^ 2 - ∑ i : Fin m, ω i ^ 2 := by
  let f : Fin m → Fin m → ℝ := fun i j ↦ if i = j then 0 else ω i * ω j
  have hdiag : ∀ i, f i i = 0 := fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hsym : ∀ i j, f i j = f j i := fun i j ↦ by
    dsimp [f]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', mul_comm]
  have hmain := sum_univ_univ_eq_two_mul_sum_Ioi f hdiag hsym
  have hLHS : ∑ i : Fin m, ∑ j : Fin m, f i j =
      (∑ i : Fin m, ω i) ^ 2 - ∑ i : Fin m, ω i ^ 2 := by
    have hrow : ∀ i : Fin m, ∑ j : Fin m, f i j =
        (∑ j : Fin m, ω i * ω j) - ω i * ω i := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ω i * ω j) (Finset.mem_univ i)]
      have hf : ∑ j : Fin m, f i j = ∑ j ∈ Finset.univ.erase i, ω i * ω j := by
        rw [← Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i), hdiag i, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hji
      rw [hf]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hRHS : ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j = pairWeightNorm ω := by
    rw [pairWeightNorm_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt (Finset.mem_Ioi.mp hj))
  rw [hLHS, hRHS] at hmain
  exact hmain.symm

/-- When `∑ i, ω_i = 1`, `Z = (1 - ∑ i, ω_i^2) / 2 ≤ 1 / 2`. -/
lemma pairWeightNorm_le_half {m : ℕ} {ω : Fin m → ℝ} (hω1 : ∑ i : Fin m, ω i = 1) :
    pairWeightNorm ω ≤ 1 / 2 := by
  have h := two_mul_pairWeightNorm ω
  rw [hω1, one_pow] at h
  have hsq : 0 ≤ ∑ i : Fin m, ω i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (ω i)
  linarith

/-- Pairwise weights `w_{ij}` are nonnegative whenever `ω_i ≥ 0`. -/
lemma pairWeights_nonneg {m : ℕ} {ω : Fin m → ℝ} (hω0 : ∀ i, 0 ≤ ω i) (i j : Fin m) :
    0 ≤ pairWeights ω i j := by
  rw [pairWeights_def]
  exact div_nonneg (mul_nonneg (hω0 i) (hω0 j))
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hω0 a) (hω0 b))

/-- Normalized pairwise weights satisfy `∑_{i < j} w_{ij} = 1` whenever `0 < Z`. -/
lemma sum_pairWeights_eq_one {m : ℕ} {ω : Fin m → ℝ} (hZ : 0 < pairWeightNorm ω) :
    ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, pairWeights ω i j = 1 := by
  simp_rw [pairWeights_def, div_eq_mul_inv, ← Finset.sum_mul, ← pairWeightNorm_def]
  exact mul_inv_cancel₀ hZ.ne'

/-- Finset of ordered task pairs `(i, j)` with `i < j`. -/
def strictPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Nonemptiness of `strictPairs m` whenever `2 ≤ m`. -/
lemma strictPairs_nonempty {m : ℕ} (hm : 2 ≤ m) : (strictPairs m).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [strictPairs]

/-- Trace scale constant `M^{(l)} = max_{i < j} (tr(B_i) + tr(B_j) + ε)` for `2 ≤ m`. -/
def traceScaleConstant {m : ℕ} (hm : 2 ≤ m) {r : Type*} [Fintype r]
    (B : Fin m → Matrix r r ℝ) (eps : ℝ) : ℝ :=
  (strictPairs m).sup' (strictPairs_nonempty hm) fun p ↦ (B p.1).trace + (B p.2).trace + eps

/-- Definitional expansion of `traceScaleConstant`. -/
lemma traceScaleConstant_def {m : ℕ} (hm : 2 ≤ m) {r : Type*} [Fintype r]
    (B : Fin m → Matrix r r ℝ) (eps : ℝ) :
    traceScaleConstant hm B eps =
      (strictPairs m).sup' (strictPairs_nonempty hm) fun p ↦
        (B p.1).trace + (B p.2).trace + eps := rfl

/-- Upper bound `tr(B_i) + tr(B_j) + ε ≤ M^{(l)}` for every pair `i < j`. -/
lemma le_traceScaleConstant {m : ℕ} (hm : 2 ≤ m) {r : Type*} [Fintype r]
    (B : Fin m → Matrix r r ℝ) (eps : ℝ) {i j : Fin m} (hij : i < j) :
    (B i).trace + (B j).trace + eps ≤ traceScaleConstant hm B eps := by
  rw [traceScaleConstant_def]
  have hmem : (i, j) ∈ strictPairs m := by simpa [strictPairs] using hij
  exact Finset.le_sup' (fun p : Fin m × Fin m ↦ (B p.1).trace + (B p.2).trace + eps) hmem

/-- Nonnegativity of `traceScaleConstant` when all `B_i` are PSD and `0 ≤ ε`. -/
lemma traceScaleConstant_nonneg {m : ℕ} (hm : 2 ≤ m) {r : Type*} [Fintype r]
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef) {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ traceScaleConstant hm B eps := by
  have hij : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by simp
  have h01 := le_traceScaleConstant hm B eps hij
  linarith [(hB ⟨0, by omega⟩).trace_nonneg, (hB ⟨1, by omega⟩).trace_nonneg]

/-- Center-mismatch bound for any Fréchet minimizer `\bar B` over `{M | M.PosSemidef}`:
`r ≤ M^{(l)} g^{(l)}` whenever `2 ≤ m`, `0 < pairWeightNorm ω`, and `0 < ε`. -/
theorem centerMismatch_le_traceScale_mul_layerConflict_of_isMinOn {m : ℕ} (hm : 2 ≤ m)
    {r : Type*} [Fintype r] [DecidableEq r]
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef)
    {ω : Fin m → ℝ} (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hZ : 0 < pairWeightNorm ω) {eps : ℝ} (heps : 0 < eps)
    {Bbar : Matrix r r ℝ} (hmin : IsMinOn (buresFrechetFunctional B ω) {M | M.PosSemidef} Bbar) :
    centerMismatch B ω Bbar ≤
      traceScaleConstant hm B eps * layerGeometryConflict B (pairWeights ω) eps := by
  have h1 : centerMismatch B ω Bbar ≤
      ∑ j : Fin m, ω j * buresFrechetFunctional B ω (B j) := by
    calc centerMismatch B ω Bbar
        = ∑ j : Fin m, ω j * buresFrechetFunctional B ω Bbar := by
          rw [centerMismatch_def, ← Finset.sum_mul, hω1, one_mul]; rfl
      _ ≤ ∑ j : Fin m, ω j * buresFrechetFunctional B ω (B j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hmin (hB j)) (hω0 j)
  have h2 : ∑ j : Fin m, ω j * buresFrechetFunctional B ω (B j) =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ω i * ω j * buresDistSq (B i) (B j) := by
    let f : Fin m → Fin m → ℝ := fun i j ↦ ω i * ω j * buresDistSq (B i) (B j)
    have hdiag : ∀ i, f i i = 0 := fun i ↦ by simp [f, buresDistSq_self (hB i)]
    have hsym : ∀ i j, f i j = f j i := fun i j ↦ by
      simp only [f, buresDistSq_comm (hB i) (hB j)]
      ring
    have hsum := sum_univ_univ_eq_two_mul_sum_Ioi f hdiag hsym
    have hrewrite : ∑ j : Fin m, ω j * buresFrechetFunctional B ω (B j) =
        ∑ i : Fin m, ∑ j : Fin m, f i j := by
      simp_rw [buresFrechetFunctional_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f]; ring
    rw [hrewrite, hsum]
  have h3 : ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ω i * ω j * buresDistSq (B i) (B j) ≤
      traceScaleConstant hm B eps * pairWeightNorm ω *
        layerGeometryConflict B (pairWeights ω) eps := by
    have hpair : ∀ i : Fin m, ∀ j ∈ Finset.Ioi i,
        ω i * ω j * buresDistSq (B i) (B j) ≤
          traceScaleConstant hm B eps * pairWeightNorm ω *
            (pairWeights ω i j * geometryConflict (B i) (B j) eps) := fun i j hj ↦ by
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hscale : buresDistSq (B i) (B j) ≤
          traceScaleConstant hm B eps * geometryConflict (B i) (B j) eps := by
        rw [← geometryConflict_mul_denom (hB i) (hB j) heps, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_traceScaleConstant hm B eps hij)
          (geometryConflict_nonneg (hB i) (hB j) heps.le)
      have hw_eq : pairWeightNorm ω * pairWeights ω i j = ω i * ω j := by
        rw [pairWeights_def, mul_div_cancel₀ _ hZ.ne']
      calc ω i * ω j * buresDistSq (B i) (B j)
          ≤ ω i * ω j * (traceScaleConstant hm B eps * geometryConflict (B i) (B j) eps) :=
            mul_le_mul_of_nonneg_left hscale (mul_nonneg (hω0 i) (hω0 j))
        _ = traceScaleConstant hm B eps * (ω i * ω j) * geometryConflict (B i) (B j) eps := by
            ring
        _ = traceScaleConstant hm B eps * pairWeightNorm ω *
              (pairWeights ω i j * geometryConflict (B i) (B j) eps) := by
            rw [← hw_eq]; ring
    calc ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ω i * ω j * buresDistSq (B i) (B j)
        ≤ ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
            traceScaleConstant hm B eps * pairWeightNorm ω *
              (pairWeights ω i j * geometryConflict (B i) (B j) eps) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hpair i j hj
      _ = traceScaleConstant hm B eps * pairWeightNorm ω *
            layerGeometryConflict B (pairWeights ω) eps := by
          simp_rw [← Finset.mul_sum, layerGeometryConflict_def]
  have hMnn : 0 ≤ traceScaleConstant hm B eps := traceScaleConstant_nonneg hm hB heps.le
  have hg_nn : 0 ≤ layerGeometryConflict B (pairWeights ω) eps :=
    layerGeometryConflict_nonneg hB (fun i j _ ↦ pairWeights_nonneg hω0 i j) heps.le
  have h2Z : 2 * pairWeightNorm ω ≤ 1 := by
    have := pairWeightNorm_le_half hω1
    linarith
  calc centerMismatch B ω Bbar
      ≤ 2 * (traceScaleConstant hm B eps * pairWeightNorm ω *
          layerGeometryConflict B (pairWeights ω) eps) := by linarith
    _ = (2 * pairWeightNorm ω) *
          (traceScaleConstant hm B eps * layerGeometryConflict B (pairWeights ω) eps) := by ring
    _ ≤ 1 * (traceScaleConstant hm B eps * layerGeometryConflict B (pairWeights ω) eps) :=
        mul_le_mul_of_nonneg_right h2Z (mul_nonneg hMnn hg_nn)
    _ = traceScaleConstant hm B eps * layerGeometryConflict B (pairWeights ω) eps := one_mul _

/-- Center-mismatch bound `r ≤ M^{(l)} g^{(l)}` specialized to the constructive Wasserstein
barycenter `buresBarycenter`. -/
theorem centerMismatch_buresBarycenter_le {m : ℕ} (hm : 2 ≤ m)
    {r : Type*} [Fintype r] [DecidableEq r]
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef)
    {ω : Fin m → ℝ} (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : (B i₀).PosDef)
    (hZ : 0 < pairWeightNorm ω) {eps : ℝ} (heps : 0 < eps) :
    centerMismatch B ω (buresBarycenter hω0 hω1 hB hi₀ hBi₀) ≤
      traceScaleConstant hm B eps * layerGeometryConflict B (pairWeights ω) eps :=
  centerMismatch_le_traceScale_mul_layerConflict_of_isMinOn hm hB hω0 hω1 hZ heps
    (isMinOn_buresFrechetFunctional_buresBarycenter hω0 hω1 hB hi₀ hBi₀)

/-- Trivial `m = 1` case of the center-mismatch bound: both `centerMismatch` and
`layerGeometryConflict` vanish. -/
lemma centerMismatch_eq_zero_of_m_eq_one {r : Type*} [Fintype r] [DecidableEq r]
    {B : Fin 1 → Matrix r r ℝ} {ω : Fin 1 → ℝ}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin 1, ω i = 1)
    (hB : ∀ i, (B i).PosSemidef) (hi₀ : 0 < ω 0) (hB0 : (B 0).PosDef)
    (w : Fin 1 → Fin 1 → ℝ) (eps : ℝ) :
    centerMismatch B ω (buresBarycenter hω0 hω1 hB hi₀ hB0) = 0 ∧
      layerGeometryConflict B w eps = 0 := by
  refine ⟨?_, layerGeometryConflict_eq_zero_of_le_one le_rfl B w eps⟩
  rw [buresBarycenter_fin_one hω0 hω1 hB hi₀ hB0, centerMismatch_def, Fin.sum_univ_one,
    buresDistSq_self hB0.posSemidef, mul_zero]

end CenterMismatchLemma

end Papers.arxiv_2605_09608

end
end
