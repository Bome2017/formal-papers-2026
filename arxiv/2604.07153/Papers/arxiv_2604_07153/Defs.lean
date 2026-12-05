module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.PositiveDefinite.CharacteristicKernel
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Statistics.Asymptotic.SalicruTest
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# RKHS Embeddings, Covariance Operators, and Quantile Definitions

Core mathematical objects, spectral-gap predicates, and quantile functions for
`arXiv:2604.07153v1` under standard Lean axioms: RKHS feature maps (`RKHS.featureMap`) and scalar
reproducing kernels, population (`RKHS.meanEmbedding`) and empirical mean embeddings,
Hilbert–Schmidt covariance operators in `TauCeti.HilbertSchmidtOp ℝ H H`, nonincreasing
singular-value eigenvalues, spectral half-gaps, non-asymptotic quantile bounds
(`quantileTermK1`, `quantileTermK2`, `nonAsymptoticQuantile`, `simplifiedQuantile`), and
data-driven quantile calibration formulas.

## Main declarations

* `Papers.arxiv_2604_07153.featureMap`, `Papers.arxiv_2604_07153.scalarKernel`
* `Papers.arxiv_2604_07153.IsBoundedKernel`, `Papers.arxiv_2604_07153.IsCharacteristicKernel`,
  `Papers.arxiv_2604_07153.isCharacteristicKernel_of_signedMeasure_isCharacteristicKernel`
* `Papers.arxiv_2604_07153.meanEmbedding`,
  `Papers.arxiv_2604_07153.norm_meanEmbedding_sub_eq_rkhsMmd`,
  `Papers.arxiv_2604_07153.empiricalMeanEmbedding`,
  `Papers.arxiv_2604_07153.empiricalMeanEmbedding_eq_rkhsMeanEmbedding`
* `Papers.arxiv_2604_07153.covOp`, `Papers.arxiv_2604_07153.withinGroupCovOp`
* `Papers.arxiv_2604_07153.empiricalCovOp`,
  `Papers.arxiv_2604_07153.empiricalWithinGroupCovOp`
* `Papers.arxiv_2604_07153.opEigenvalue`, `Papers.arxiv_2604_07153.spectralHalfGap`,
  `Papers.arxiv_2604_07153.HasSimpleEigenvalues`
* `Papers.arxiv_2604_07153.nonAsymptoticQuantile`,
  `Papers.arxiv_2604_07153.simplifiedQuantile`
* `Papers.arxiv_2604_07153.averagedQuantile`, `Papers.arxiv_2604_07153.calibratedRho`,
  `Papers.arxiv_2604_07153.selectedTruncation`

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Sections 2–4:
  `\label{non_parametric_test}`, `\label{eq:choixT}`.

## Formalization notes

* For the truncation index `t = T`, line 280 defines `Δ_T = (1 / 2) min(λ_T, λ_{T-1} - λ_T)`,
  omitting `λ_{T+1}`; `spectralHalfGap` uses the uniform two-sided spectral half-gap
  `(1 / 2) min(λ_t - λ_{t+1}, λ_{t-1} - λ_t)` required by Corollary `P_V_theo` (line 1179), while
  `literalBoundarySpectralGap` records the unedited line-280 expression for comparison in
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. RKHS Feature Maps, Bounded & Characteristic Kernels, and Separability -/

section RKHSDefs

variable {Z : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- Canonical RKHS feature map `φ(z) = k(z, ·) ∈ H` associated to a real scalar RKHS `H` on `Z`,
recalled as a transparent abbreviation for `RKHS.featureMap`. -/
noncomputable abbrev featureMap (z : Z) : H :=
  RKHS.featureMap H z

/-- Definitional unfolding of `featureMap`. -/
theorem featureMap_def (z : Z) : featureMap H z = RKHS.kerFun H z 1 := by rfl

/-- Scalar reproducing kernel `k(z, z') = ⟪φ(z), φ(z')⟫_ℝ` of `H` on `Z`. -/
noncomputable def scalarKernel (z z' : Z) : ℝ :=
  RKHS.kernel H z' z 1

/-- Definitional unfolding of `scalarKernel`. -/
theorem scalarKernel_def (z z' : Z) : scalarKernel H z z' = RKHS.kernel H z' z 1 := by rfl

/-- Reproducing property on the right: `⟪f, φ(z)⟫ = f(z)`. -/
theorem inner_featureMap_right (f : H) (z : Z) : ⟪f, featureMap H z⟫_ℝ = f z := by
  rw [featureMap_def, RKHS.inner_kerFun, real_inner_comm]
  simp

/-- Reproducing property on the left: `⟪φ(z), f⟫ = f(z)`. -/
theorem inner_featureMap_left (z : Z) (f : H) : ⟪featureMap H z, f⟫_ℝ = f z := by
  rw [real_inner_comm, inner_featureMap_right]

@[simp]
theorem featureMap_apply (z z' : Z) : featureMap H z z' = scalarKernel H z z' := by
  rw [featureMap_def, scalarKernel_def, RKHS.kerFun_apply]

theorem inner_featureMap_featureMap (z z' : Z) :
    ⟪featureMap H z, featureMap H z'⟫_ℝ = scalarKernel H z z' := by
  rw [inner_featureMap_right, featureMap_apply]

/-- Symmetry of the scalar reproducing kernel: `k(z, z') = k(z', z)`. -/
theorem scalarKernel_symm (z z' : Z) : scalarKernel H z z' = scalarKernel H z' z := by
  rw [← inner_featureMap_featureMap, real_inner_comm, inner_featureMap_featureMap]

@[simp]
theorem norm_featureMap_sq (z : Z) : ‖featureMap H z‖ ^ 2 = scalarKernel H z z := by
  rw [← real_inner_self_eq_norm_sq, inner_featureMap_featureMap]

/-- Diagonal values `k(z, z)` of a reproducing kernel are nonnegative. -/
theorem scalarKernel_diag_nonneg (z : Z) : 0 ≤ scalarKernel H z z := by
  rw [← norm_featureMap_sq]
  exact sq_nonneg _

/-- Norm of `φ(z)` equals `√k(z, z)`. -/
theorem norm_featureMap_eq_sqrt (z : Z) : ‖featureMap H z‖ = √(scalarKernel H z z) := by
  rw [← norm_featureMap_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Boundedness assumption (`A₂`) on the reproducing kernel with bound `M_k`:
`0 ≤ M_k` and `k(z, z) ≤ M_k` for every `z ∈ Z`. -/
def IsBoundedKernel (Mk : ℝ) : Prop :=
  0 ≤ Mk ∧ ∀ z : Z, scalarKernel H z z ≤ Mk

@[simp]
theorem isBoundedKernel_iff {Mk : ℝ} :
    IsBoundedKernel H Mk ↔ 0 ≤ Mk ∧ ∀ z : Z, scalarKernel H z z ≤ Mk := by rfl

/-- Canonical diagonal supremum `M_k = sSup (range (fun z ↦ k(z, z)))` of the kernel. -/
noncomputable def kernelDiagSup : ℝ :=
  sSup (Set.range fun z : Z ↦ scalarKernel H z z)

/-- Definitional unfolding of `kernelDiagSup`. -/
theorem kernelDiagSup_def :
    kernelDiagSup H = sSup (Set.range fun z : Z ↦ scalarKernel H z z) := by rfl

/-- When `[Nonempty Z]` and `z ↦ k(z, z)` is bounded above, `kernelDiagSup H` satisfies
`IsBoundedKernel`. -/
theorem isBoundedKernel_kernelDiagSup [Nonempty Z]
    (hbdd : BddAbove (Set.range fun z : Z ↦ scalarKernel H z z)) :
    IsBoundedKernel H (kernelDiagSup H) := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine ⟨(scalarKernel_diag_nonneg H z₀).trans (le_csSup hbdd ⟨z₀, rfl⟩), fun z ↦ ?_⟩
  exact le_csSup hbdd ⟨z, rfl⟩

/-- Continuity of the scalar kernel on `Z × Z` is equivalent to continuity of `featureMap H`. -/
theorem continuous_scalarKernel_iff_continuous_featureMap [TopologicalSpace Z] :
    Continuous (fun p : Z × Z ↦ scalarKernel H p.1 p.2) ↔ Continuous (featureMap H) := by
  have hker : (fun p : Z × Z ↦ RKHS.kernel H p.1 p.2) =
      fun p : Z × Z ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (scalarKernel H p.2 p.1) := by
    ext ⟨x, y⟩
    simp [scalarKernel_def]
  constructor
  · intro hc
    have hsmul : Continuous (fun c : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight c) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous
    have hkerCont : Continuous (fun p : Z × Z ↦ RKHS.kernel H p.1 p.2) := by
      rw [hker]
      exact hsmul.comp (hc.comp continuous_swap)
    have hkerFun := (RKHS.continuous_kernel_iff_continuous_kerFun (H := H)).mp hkerCont
    exact (hkerFun.eval_const (1 : ℝ)).congr fun z ↦ (featureMap_def H z).symm
  · intro hφ
    have hkerFun : Continuous (RKHS.kerFun H) := by
      have heq : RKHS.kerFun H =
          fun z : Z ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (featureMap H z) := by
        ext z
        simp [featureMap_def]
      rw [heq]
      exact
        ((ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)).continuous).comp hφ
    have hkerCont := (RKHS.continuous_kernel_iff_continuous_kerFun (H := H)).mpr hkerFun
    have heval : Continuous (fun p : Z × Z ↦ RKHS.kernel H p.2 p.1 1) :=
      (hkerCont.comp continuous_swap).eval_const (1 : ℝ)
    exact heval.congr fun p ↦ (scalarKernel_def H p.1 p.2).symm

/-- A separable domain `Z` with a continuous reproducing kernel induces a separable RKHS `H`
(Section 2.1, line 230). -/
theorem separableSpace_of_continuous_scalarKernel [TopologicalSpace Z] [SeparableSpace Z]
    (hk : Continuous (fun p : Z × Z ↦ scalarKernel H p.1 p.2)) : SeparableSpace H := by
  have hφ : Continuous (featureMap H) :=
    (continuous_scalarKernel_iff_continuous_featureMap H).mp hk
  have hkerFun : Continuous (RKHS.kerFun H) := by
    have heq : RKHS.kerFun H =
        fun z : Z ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (featureMap H z) := by
      ext z
      simp [featureMap_def]
    rw [heq]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)).continuous).comp hφ
  have hcontProd : Continuous (fun p : Z × ℝ ↦ RKHS.kerFun H p.1 p.2) :=
    hkerFun.fst'.clm_apply continuous_snd
  have hrange : {RKHS.kerFun H x v | (x : Z) (v : ℝ)} =
      Set.range (fun p : Z × ℝ ↦ RKHS.kerFun H p.1 p.2) := by
    ext f
    simp [Prod.exists]
  have hsepRange : TopologicalSpace.IsSeparable {RKHS.kerFun H x v | (x : Z) (v : ℝ)} := by
    rw [hrange]
    exact TopologicalSpace.isSeparable_range hcontProd
  have hsepSpan : TopologicalSpace.IsSeparable
      (Submodule.span ℝ {RKHS.kerFun H x v | (x : Z) (v : ℝ)} : Set H) :=
    hsepRange.span
  have hsepClos : TopologicalSpace.IsSeparable
      ((Submodule.span ℝ {RKHS.kerFun H x v | (x : Z) (v : ℝ)}).topologicalClosure : Set H) := by
    rw [Submodule.topologicalClosure_coe]
    exact hsepSpan.closure
  rw [RKHS.kerFun_dense, Submodule.top_coe] at hsepClos
  exact TopologicalSpace.isSeparable_univ_iff.mp hsepClos

end RKHSDefs

/-! ### 2. Population & Empirical Embeddings and Hilbert–Schmidt Covariance Operators -/

section EmbeddingsAndOperators

/-- Rank-one symmetric tensor `u ⊗_H u : h ↦ ⟪u, h⟫_ℝ • u` as an element of
`TauCeti.HilbertSchmidtOp ℝ H H` (Appendix A). -/
noncomputable def outerSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) : TauCeti.HilbertSchmidtOp ℝ H H :=
  TauCeti.HilbertSchmidtOp.rankOne u u

/-- Definitional unfolding of `outerSq`. -/
theorem outerSq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : H) : outerSq u = TauCeti.HilbertSchmidtOp.rankOne u u := by rfl

/-- General rank-one operator `f ⊗_H g : h ↦ ⟪g, h⟫_ℝ • f` in `TauCeti.HilbertSchmidtOp ℝ H H`
(Appendix A). -/
noncomputable def rankOneTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f g : H) : TauCeti.HilbertSchmidtOp ℝ H H :=
  TauCeti.HilbertSchmidtOp.rankOne g f

/-- Definitional unfolding of `rankOneTensor`. -/
theorem rankOneTensor_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f g : H) :
    rankOneTensor f g = TauCeti.HilbertSchmidtOp.rankOne g f := by rfl

@[simp]
theorem rankOneTensor_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) : rankOneTensor u u = outerSq u := by rfl

@[simp]
theorem toContinuousLinearMap_rankOneTensor_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f g h : H) :
    (rankOneTensor f g).toContinuousLinearMap h = ⟪g, h⟫_ℝ • f := by
  simp [rankOneTensor_def]

@[simp]
theorem toContinuousLinearMap_outerSq_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u h : H) :
    (outerSq u).toContinuousLinearMap h = ⟪u, h⟫_ℝ • u := by
  simp [outerSq_def]

@[simp]
theorem norm_rankOneTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f g : H) : ‖rankOneTensor f g‖ = ‖f‖ * ‖g‖ := by
  rw [rankOneTensor_def, TauCeti.HilbertSchmidtOp.norm_rankOne, mul_comm]

@[simp]
theorem norm_outerSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : H) : ‖outerSq u‖ = ‖u‖ ^ 2 := by
  rw [outerSq_def, TauCeti.HilbertSchmidtOp.norm_rankOne, sq]

@[simp]
theorem outerSq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    outerSq (0 : H) = 0 := by
  simp [outerSq_def]

@[simp]
theorem outerSq_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : H) : outerSq (-u) = outerSq u := by
  ext h
  simp [toContinuousLinearMap_outerSq_apply]

theorem outerSq_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (c : ℝ) (u : H) : outerSq (c • u) = (c ^ 2) • outerSq u := by
  rw [outerSq_def, TauCeti.HilbertSchmidtOp.rankOne_smul_left,
    TauCeti.HilbertSchmidtOp.rankOne_smul_right, RCLike.conj_to_real, smul_smul, ← sq,
    ← outerSq_def]

@[simp]
theorem inner_outerSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u v : H) : ⟪outerSq u, outerSq v⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
  rw [outerSq_def, outerSq_def, TauCeti.HilbertSchmidtOp.inner_rankOne, real_inner_comm v u, sq]

theorem inner_apply_outerSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v u : H) : ⟪v, (outerSq u).toContinuousLinearMap v⟫_ℝ = ⟪v, u⟫_ℝ ^ 2 := by
  rw [toContinuousLinearMap_outerSq_apply, inner_smul_right, real_inner_comm u v, sq]

theorem continuous_outerSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Continuous (outerSq (H := H)) :=
  TauCeti.HilbertSchmidtOp.continuous_rankOne.comp (continuous_id.prodMk continuous_id)

/-- Finite-sum linearity of `toContinuousLinearMap` on `TauCeti.HilbertSchmidtOp ℝ H H`. -/
theorem toContinuousLinearMap_sum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (s : Finset ι) (f : ι → TauCeti.HilbertSchmidtOp ℝ H H) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty => exact TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, ih]

variable {Z : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- Population kernel mean embedding `μ_P = ∫ z, φ(z) ∂P ∈ H` (Section 2.1), recalled as a
transparent abbreviation for `RKHS.meanEmbedding`. -/
noncomputable abbrev meanEmbedding [MeasurableSpace Z] (P : Measure Z) : H :=
  RKHS.meanEmbedding H P

/-- Definitional unfolding of `meanEmbedding`. -/
theorem meanEmbedding_def [MeasurableSpace Z] (P : Measure Z) :
    meanEmbedding H P = ∫ z, featureMap H z ∂P := by rfl

/-- The RKHS norm `‖μ_P - μ_Q‖` of the difference of population mean embeddings equals the
canonical maximum mean discrepancy `RKHS.mmd H P Q`. -/
theorem norm_meanEmbedding_sub_eq_rkhsMmd [MeasurableSpace Z] (P Q : Measure Z) :
    ‖meanEmbedding H P - meanEmbedding H Q‖ = RKHS.mmd H P Q :=
  (RKHS.mmd_def H P Q).symm

/-- A kernel is characteristic if its mean embedding is injective on probability measures for
which `z ↦ k(z, z)` is integrable (Section 2.1). -/
def IsCharacteristicKernel [MeasurableSpace Z] : Prop :=
  ∀ ⦃P Q : Measure Z⦄, IsProbabilityMeasure P → IsProbabilityMeasure Q →
    Integrable (fun z ↦ scalarKernel H z z) P →
    Integrable (fun z ↦ scalarKernel H z z) Q →
    meanEmbedding H P = meanEmbedding H Q → P = Q

/-- Unfolding characterization of `IsCharacteristicKernel`. -/
theorem isCharacteristicKernel_iff [MeasurableSpace Z] :
    IsCharacteristicKernel H ↔
      ∀ ⦃P Q : Measure Z⦄, IsProbabilityMeasure P → IsProbabilityMeasure Q →
        Integrable (fun z ↦ scalarKernel H z z) P →
        Integrable (fun z ↦ scalarKernel H z z) Q →
        meanEmbedding H P = meanEmbedding H Q → P = Q := by rfl

/-- Bridge from `MeasureTheory.SignedMeasure.IsCharacteristicKernel` (the zero-mass signed-measure
integrally strictly positive-definite criterion) to `IsCharacteristicKernel H` for bounded
measurable kernels. -/
theorem isCharacteristicKernel_of_signedMeasure_isCharacteristicKernel [MeasurableSpace Z]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hmeas : Measurable (Function.uncurry (scalarKernel H)))
    (hchar : MeasureTheory.SignedMeasure.IsCharacteristicKernel (scalarKernel H)) :
    IsCharacteristicKernel H := by
  intro P Q _ _ _ _ hμ
  have hbdd : ∀ x y : Z, |scalarKernel H x y| ≤ Mk := fun x y ↦ by
    rw [← inner_featureMap_featureMap]
    calc |⟪featureMap H x, featureMap H y⟫_ℝ| ≤ ‖featureMap H x‖ * ‖featureMap H y‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ √Mk * √Mk := mul_le_mul
          (by rw [norm_featureMap_eq_sqrt]; exact Real.sqrt_le_sqrt (hMk.2 x))
          (by rw [norm_featureMap_eq_sqrt]; exact Real.sqrt_le_sqrt (hMk.2 y))
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Mk := Real.mul_self_sqrt hMk.1
  have hint_φ : ∀ R : Measure Z, IsProbabilityMeasure R → Integrable (featureMap H) R :=
    fun R _ ↦ Integrable.of_bound hφ.aestronglyMeasurable √Mk
      (Eventually.of_forall fun z ↦ by
        rw [norm_featureMap_eq_sqrt]; exact Real.sqrt_le_sqrt (hMk.2 z))
  set s : SignedMeasure Z := P.toSignedMeasure - Q.toSignedMeasure
  have hzero : MeasureTheory.SignedMeasure.isZeroMass s := by
    rw [MeasureTheory.SignedMeasure.isZeroMass_iff]
    simp [s, Measure.toSignedMeasure_apply, measureReal_def]
  have hmmd0 : meanEmbedding H P - meanEmbedding H Q = 0 := sub_eq_zero.mpr hμ
  have hquad0 : MeasureTheory.SignedMeasure.kernelQuadForm (scalarKernel H) s = 0 := by
    rw [MeasureTheory.SignedMeasure.kernelQuadForm_toSignedMeasure_sub hmeas hbdd P Q]
    have hinner_eq : ∀ R₁ R₂ : Measure Z, IsProbabilityMeasure R₁ → IsProbabilityMeasure R₂ →
        ⟪meanEmbedding H R₁, meanEmbedding H R₂⟫_ℝ =
          ∫ x, ∫ x', scalarKernel H x x' ∂R₁ ∂R₂ := fun R₁ R₂ _ _ ↦
      RKHS.inner_meanEmbedding_eq_double_integral (hint_φ R₁ ‹_›) (hint_φ R₂ ‹_›)
    have h0 : ⟪meanEmbedding H P - meanEmbedding H Q,
        meanEmbedding H P - meanEmbedding H Q⟫_ℝ = 0 := by
      rw [hmmd0, inner_zero_left]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      hinner_eq P P ‹_› ‹_›, hinner_eq P Q ‹_› ‹_›,
      hinner_eq Q P ‹_› ‹_›, hinner_eq Q Q ‹_› ‹_›] at h0
    linarith
  have hs0 : s = 0 := by
    by_contra hs_ne
    linarith [(MeasureTheory.SignedMeasure.isCharacteristicKernel_def (scalarKernel H)).mp
      hchar s hzero hs_ne]
  have hto : P.toSignedMeasure = Q.toSignedMeasure := sub_eq_zero.mp hs0
  ext E hE
  have hE' : P.toSignedMeasure E = Q.toSignedMeasure E := by rw [hto]
  simp only [Measure.toSignedMeasure_apply, hE, ↓reduceIte, measureReal_def] at hE'
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P E) (measure_ne_top Q E)).mp hE'

/-- Equivalence between distributional null hypothesis `H₀ : P_X = P_Y` and mean-embedding null
hypothesis `μ_X = μ_Y` for characteristic kernels. -/
theorem eq_iff_meanEmbedding_eq [MeasurableSpace Z] (hchar : IsCharacteristicKernel H)
    {P_X P_Y : Measure Z} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    (hX : Integrable (fun z ↦ scalarKernel H z z) P_X)
    (hY : Integrable (fun z ↦ scalarKernel H z z) P_Y) :
    P_X = P_Y ↔ meanEmbedding H P_X = meanEmbedding H P_Y :=
  ⟨fun h ↦ h ▸ rfl, hchar ‹_› ‹_› hX hY⟩

/-- Empirical kernel mean embedding `μ̂_X = n⁻¹ • ∑ i, φ(X_i)` (Section 2.2). -/
noncomputable def empiricalMeanEmbedding {n : ℕ} (X : Fin n → Z) : H :=
  (n : ℝ)⁻¹ • ∑ i, featureMap H (X i)

/-- Definitional unfolding of `empiricalMeanEmbedding`. -/
theorem empiricalMeanEmbedding_def {n : ℕ} (X : Fin n → Z) :
    empiricalMeanEmbedding H X = (n : ℝ)⁻¹ • ∑ i, featureMap H (X i) := by rfl

/-- The empirical mean embedding `μ̂_X` coincides with the population `RKHS.meanEmbedding` of
the empirical finite measure `TauCeti.Probability.empiricalFiniteMeasure X`. -/
theorem empiricalMeanEmbedding_eq_rkhsMeanEmbedding [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {n : ℕ} (X : Fin n → Z) :
    empiricalMeanEmbedding H X =
      RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure X : Measure Z) :=
  (RKHS.meanEmbedding_empirical X).symm

/-- Non-centered population covariance operator `C = ∫ z, φ(z) ⊗ φ(z) ∂P` in `HS(H)`
(Appendix E, Theorem `Blanchard_non_centered_C`). -/
noncomputable def nonCenteredCovOp [MeasurableSpace Z] (P : Measure Z) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  ∫ z, outerSq (featureMap H z) ∂P

/-- Definitional unfolding of `nonCenteredCovOp`. -/
theorem nonCenteredCovOp_def [MeasurableSpace Z] (P : Measure Z) :
    nonCenteredCovOp H P = ∫ z, outerSq (featureMap H z) ∂P := by rfl

/-- Non-centered empirical covariance operator `C_n = n⁻¹ • ∑ i, φ(X_i) ⊗ φ(X_i)` in `HS(H)`. -/
noncomputable def empiricalNonCenteredCovOp {n : ℕ} (X : Fin n → Z) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i))

/-- Definitional unfolding of `empiricalNonCenteredCovOp`. -/
theorem empiricalNonCenteredCovOp_def {n : ℕ} (X : Fin n → Z) :
    empiricalNonCenteredCovOp H X = (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i)) := by rfl

/-- Centered population covariance operator `Σ_P = ∫ z, (φ(z) - μ_P)^{\otimes 2} ∂P` in `HS(H)`
(Section 2.1 and Lemma `Blanchard_centered_C`). -/
noncomputable def covOp [MeasurableSpace Z] (P : Measure Z) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  ∫ z, outerSq (featureMap H z - meanEmbedding H P) ∂P

/-- Definitional unfolding of `covOp`. -/
theorem covOp_def [MeasurableSpace Z] (P : Measure Z) :
    covOp H P = ∫ z, outerSq (featureMap H z - meanEmbedding H P) ∂P := by rfl

/-- Homogeneous within-group covariance operator `Σ = (1 - p) Σ_X + p Σ_Y`. -/
noncomputable def withinGroupCovOp [MeasurableSpace Z] (p : ℝ) (P_X P_Y : Measure Z) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  (1 - p) • covOp H P_X + p • covOp H P_Y

/-- Definitional unfolding of `withinGroupCovOp`. -/
theorem withinGroupCovOp_def [MeasurableSpace Z] (p : ℝ) (P_X P_Y : Measure Z) :
    withinGroupCovOp H p P_X P_Y = (1 - p) • covOp H P_X + p • covOp H P_Y := by rfl

@[simp]
theorem withinGroupCovOp_self [MeasurableSpace Z] (p : ℝ) (P : Measure Z) :
    withinGroupCovOp H p P P = covOp H P := by
  rw [withinGroupCovOp_def, ← add_smul, sub_add_cancel, one_smul]

theorem withinGroupCovOp_of_covOp_eq [MeasurableSpace Z] (p : ℝ) {P_X P_Y : Measure Z}
    (hcov : covOp H P_X = covOp H P_Y) :
    withinGroupCovOp H p P_X P_Y = covOp H P_X := by
  rw [withinGroupCovOp_def, ← hcov, ← add_smul, sub_add_cancel, one_smul]

/-- Empirical centered covariance operator `Σ̂_X = n⁻¹ • ∑ i, (φ(X_i) - μ̂_X)^{\otimes 2}`
(Section 2.2). -/
noncomputable def empiricalCovOp {n : ℕ} (X : Fin n → Z) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i) - empiricalMeanEmbedding H X)

/-- Definitional unfolding of `empiricalCovOp`. -/
theorem empiricalCovOp_def {n : ℕ} (X : Fin n → Z) :
    empiricalCovOp H X =
      (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i) - empiricalMeanEmbedding H X) := by rfl

/-- Pooled empirical within-group covariance operator
`Σ̂ = (n_X / (n_X + n_Y)) Σ̂_X + (n_Y / (n_X + n_Y)) Σ̂_Y`. -/
noncomputable def empiricalWithinGroupCovOp {n_X n_Y : ℕ} (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  ((n_X : ℝ) / ((n_X : ℝ) + (n_Y : ℝ))) • empiricalCovOp H X +
    ((n_Y : ℝ) / ((n_X : ℝ) + (n_Y : ℝ))) • empiricalCovOp H Y

/-- Definitional unfolding of `empiricalWithinGroupCovOp`. -/
theorem empiricalWithinGroupCovOp_def {n_X n_Y : ℕ} (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    empiricalWithinGroupCovOp H X Y =
      ((n_X : ℝ) / ((n_X : ℝ) + (n_Y : ℝ))) • empiricalCovOp H X +
        ((n_Y : ℝ) / ((n_X : ℝ) + (n_Y : ℝ))) • empiricalCovOp H Y := by rfl

/-- Under balanced sample sizes `n_X = n_Y = n > 0` (`A₁`), `Σ̂ = (1 / 2) Σ̂_X + (1 / 2) Σ̂_Y`. -/
theorem empiricalWithinGroupCovOp_balanced {n : ℕ} (hn : 0 < n) (X Y : Fin n → Z) :
    empiricalWithinGroupCovOp H X Y =
      (1 / 2 : ℝ) • empiricalCovOp H X + (1 / 2 : ℝ) • empiricalCovOp H Y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiv : (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 := by
    rw [← two_mul]
    field_simp [hn']
  rw [empiricalWithinGroupCovOp_def, hdiv]

end EmbeddingsAndOperators

/-! ### 3. Eigenvalue Sequence, Spectral Half-Gaps, Quantile Bounds, and Calibration -/

section SymmNonnegDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Predicate that a Hilbert–Schmidt operator is symmetric and positive semidefinite. -/
def IsSymmNonnegHS (C : TauCeti.HilbertSchmidtOp ℝ H H) : Prop :=
  (C.toContinuousLinearMap : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ h : H, 0 ≤ ⟪h, C.toContinuousLinearMap h⟫_ℝ

@[simp]
theorem isSymmNonnegHS_iff {C : TauCeti.HilbertSchmidtOp ℝ H H} :
  IsSymmNonnegHS C ↔
    (C.toContinuousLinearMap : H →ₗ[ℝ] H).IsSymmetric ∧
      ∀ h : H, 0 ≤ ⟪h, C.toContinuousLinearMap h⟫_ℝ := by rfl

end SymmNonnegDef

/-- The empirical centered covariance operator `empiricalCovOp H X` is symmetric and positive
semidefinite. -/
theorem isSymmNonnegHS_empiricalCovOp {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (X : Fin n → Z) :
    IsSymmNonnegHS (empiricalCovOp H X) := by
  have hlin : (empiricalCovOp H X).toContinuousLinearMap =
      (n : ℝ)⁻¹ • ∑ i,
        (outerSq (featureMap H (X i) - empiricalMeanEmbedding H X)).toContinuousLinearMap := by
    rw [empiricalCovOp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_sum]
  refine ⟨fun u v ↦ ?_, fun h ↦ ?_⟩
  · change ⟪(empiricalCovOp H X).toContinuousLinearMap u, v⟫_ℝ =
      ⟪u, (empiricalCovOp H X).toContinuousLinearMap v⟫_ℝ
    rw [hlin, smul_apply, smul_apply, sum_apply, sum_apply, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum]
    simp only [RCLike.conj_to_real, toContinuousLinearMap_outerSq_apply, inner_smul_left,
      inner_smul_right]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm _ u, real_inner_comm u _]
    ring
  · rw [hlin, smul_apply, sum_apply, inner_smul_right, inner_sum]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [inner_apply_outerSq]
    exact sq_nonneg _

/-- `empiricalWithinGroupCovOp H X Y` is symmetric and positive semidefinite for all samples. -/
theorem isSymmNonnegHS_empiricalWithinGroupCovOp {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n_X n_Y : ℕ}
    (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    IsSymmNonnegHS (empiricalWithinGroupCovOp H X Y) := by
  have hX := isSymmNonnegHS_empiricalCovOp H X
  have hY := isSymmNonnegHS_empiricalCovOp H Y
  have hwX : 0 ≤ (n_X : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) := by positivity
  have hwY : 0 ≤ (n_Y : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) := by positivity
  refine ⟨fun u v ↦ ?_, fun h ↦ ?_⟩
  · change ⟪(empiricalWithinGroupCovOp H X Y).toContinuousLinearMap u, v⟫_ℝ =
      ⟪u, (empiricalWithinGroupCovOp H X Y).toContinuousLinearMap v⟫_ℝ
    rw [empiricalWithinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have h1 : ⟪(empiricalCovOp H X).toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, (empiricalCovOp H X).toContinuousLinearMap v⟫_ℝ := hX.1 u v
    have h2 : ⟪(empiricalCovOp H Y).toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, (empiricalCovOp H Y).toContinuousLinearMap v⟫_ℝ := hY.1 u v
    rw [h1, h2]
  · rw [empiricalWithinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_right, inner_smul_right]
    exact add_nonneg (mul_nonneg hwX (hX.2 h)) (mul_nonneg hwY (hY.2 h))

section QuantilesAndCalibration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical 0-indexed nonincreasing eigenvalue sequence `λ_t` of a Hilbert–Schmidt operator `C`,
defined via its singular values (`opEigenvalue C 0` corresponds to `λ_1` in 1-indexed source
notation). -/
noncomputable def opEigenvalue (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) : ℝ :=
  (C.toContinuousLinearMap.singularValue t : ℝ)

/-- Definitional unfolding of `opEigenvalue`. -/
theorem opEigenvalue_def (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) :
    opEigenvalue C t = (C.toContinuousLinearMap.singularValue t : ℝ) := by rfl

@[simp]
theorem opEigenvalue_nonneg (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) :
    0 ≤ opEigenvalue C t := by
  rw [opEigenvalue_def]
  exact NNReal.coe_nonneg _

theorem antitone_opEigenvalue (C : TauCeti.HilbertSchmidtOp ℝ H H) :
    Antitone (opEigenvalue C) := fun _ _ h ↦ by
  rw [opEigenvalue_def, opEigenvalue_def]
  exact_mod_cast C.toContinuousLinearMap.antitone_singularValue h

theorem tendsto_opEigenvalue_atTop (C : TauCeti.HilbertSchmidtOp ℝ H H) :
    Tendsto (opEigenvalue C) atTop (𝓝 0) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have hcomp : IsCompactOperator C.toContinuousLinearMap :=
    ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
      (C.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b)
  exact (NNReal.tendsto_coe.mpr hcomp.tendsto_singularValue).congr fun a ↦
    (opEigenvalue_def C a).symm

/-- Two-sided spectral half-gap `Δ_t` around the `t`-th eigenvalue (0-indexed: `Δ_0 = (λ_0 - λ_1)/2`
and `Δ_{t+1} = min(λ_{t+1} - λ_{t+2}, λ_t - λ_{t+1}) / 2`). -/
noncomputable def spectralHalfGapFromSeq (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1 / 2 : ℝ) * (lam 0 - lam 1)
  | t + 1 => (1 / 2 : ℝ) * min (lam (t + 1) - lam (t + 2)) (lam t - lam (t + 1))

@[simp]
theorem spectralHalfGapFromSeq_zero (lam : ℕ → ℝ) :
    spectralHalfGapFromSeq lam 0 = (1 / 2 : ℝ) * (lam 0 - lam 1) := by rfl

@[simp]
theorem spectralHalfGapFromSeq_succ (lam : ℕ → ℝ) (t : ℕ) :
    spectralHalfGapFromSeq lam (t + 1) =
      (1 / 2 : ℝ) * min (lam (t + 1) - lam (t + 2)) (lam t - lam (t + 1)) := by rfl

/-- Two-sided spectral half-gap `Δ_t` of a Hilbert–Schmidt operator `C`. -/
noncomputable def spectralHalfGap (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) : ℝ :=
  spectralHalfGapFromSeq (opEigenvalue C) t

/-- Definitional unfolding of `spectralHalfGap`. -/
theorem spectralHalfGap_def (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) :
    spectralHalfGap C t = spectralHalfGapFromSeq (opEigenvalue C) t := by rfl

@[simp]
theorem spectralHalfGap_nonneg (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) :
    0 ≤ spectralHalfGap C t := by
  have hant := antitone_opEigenvalue C
  cases t with
  | zero =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero]
      linarith [hant (Nat.zero_le 1)]
  | succ k =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ]
      have h1 : 0 ≤ opEigenvalue C (k + 1) - opEigenvalue C (k + 2) :=
        sub_nonneg.mpr (hant (Nat.le_succ (k + 1)))
      have h2 : 0 ≤ opEigenvalue C k - opEigenvalue C (k + 1) :=
        sub_nonneg.mpr (hant (Nat.le_succ k))
      exact mul_nonneg (by norm_num) (le_min h1 h2)

/-- Literal line-280 boundary gap formula `Δ_T = (1 / 2) min(λ_T, λ_{T-1} - λ_T)` recorded for
comparison in `README.md` (`## Formalization Notes`). -/
noncomputable def literalBoundarySpectralGap (C : TauCeti.HilbertSchmidtOp ℝ H H)
    (T t : ℕ) : ℝ :=
  if t = 0 then (1 / 2 : ℝ) * (opEigenvalue C 0 - opEigenvalue C 1)
  else if t + 1 = T then
    (1 / 2 : ℝ) * min (opEigenvalue C t) (opEigenvalue C (t - 1) - opEigenvalue C t)
  else
    (1 / 2 : ℝ) * min (opEigenvalue C t - opEigenvalue C (t + 1))
      (opEigenvalue C (t - 1) - opEigenvalue C t)

/-- Definitional unfolding of `literalBoundarySpectralGap`. -/
theorem literalBoundarySpectralGap_def (C : TauCeti.HilbertSchmidtOp ℝ H H) (T t : ℕ) :
    literalBoundarySpectralGap C T t =
      if t = 0 then (1 / 2 : ℝ) * (opEigenvalue C 0 - opEigenvalue C 1)
      else if t + 1 = T then
        (1 / 2 : ℝ) * min (opEigenvalue C t) (opEigenvalue C (t - 1) - opEigenvalue C t)
      else
        (1 / 2 : ℝ) * min (opEigenvalue C t - opEigenvalue C (t + 1))
          (opEigenvalue C (t - 1) - opEigenvalue C t) := by rfl

/-- Simplicity assumption (`A₃`) on the positive eigenvalues of `C`: every positive eigenvalue has
multiplicity `1`, so `opEigenvalue C (t + 1) < opEigenvalue C t` whenever `0 < opEigenvalue C t`. -/
def HasSimpleEigenvalues (C : TauCeti.HilbertSchmidtOp ℝ H H) : Prop :=
  ∀ t : ℕ, 0 < opEigenvalue C t → opEigenvalue C (t + 1) < opEigenvalue C t

@[simp]
theorem hasSimpleEigenvalues_iff {C : TauCeti.HilbertSchmidtOp ℝ H H} :
    HasSimpleEigenvalues C ↔
      ∀ t : ℕ, 0 < opEigenvalue C t → opEigenvalue C (t + 1) < opEigenvalue C t := by rfl

theorem spectralHalfGap_pos_of_hasSimpleEigenvalues {C : TauCeti.HilbertSchmidtOp ℝ H H}
    (hsimple : HasSimpleEigenvalues C) {t : ℕ} (ht : 0 < opEigenvalue C t) :
    0 < spectralHalfGap C t := by
  cases t with
  | zero =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero]
      linarith [hsimple 0 ht]
  | succ k =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ]
      have hk : 0 < opEigenvalue C k :=
        lt_of_lt_of_le ht (antitone_opEigenvalue C (Nat.le_succ k))
      have h1 : 0 < opEigenvalue C (k + 1) - opEigenvalue C (k + 2) :=
        sub_pos.mpr (hsimple (k + 1) ht)
      have h2 : 0 < opEigenvalue C k - opEigenvalue C (k + 1) :=
        sub_pos.mpr (hsimple k hk)
      exact mul_pos (by norm_num) (lt_min h1 h2)

/-- Binary sign `unitSign x ∈ {-1, 1}` (`+1` for `0 ≤ x`, `-1` for `x < 0`) preserving unit norm of
eigenfunctions in Lemma `negligeble_terms` and Corollary `P_V_theo`. -/
noncomputable def unitSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Definitional unfolding of `unitSign`. -/
theorem unitSign_def (x : ℝ) : unitSign x = if 0 ≤ x then 1 else -1 := by rfl

@[simp]
theorem unitSign_sq (x : ℝ) : unitSign x ^ 2 = 1 := by
  dsimp [unitSign]
  split_ifs <;> norm_num

@[simp]
theorem abs_unitSign (x : ℝ) : |unitSign x| = 1 := by
  dsimp [unitSign]
  split_ifs <;> norm_num

theorem unitSign_mul_self (x : ℝ) : unitSign x * x = |x| := by
  dsimp [unitSign]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h
    rw [neg_one_mul, abs_of_neg h]

/-- Non-asymptotic denominator perturbation term `K_{1,t}(n, M_k, δ, Δ_t)` in Theorem `the_theorem`
(lines 307–309). -/
noncomputable def quantileTermK1 (n : ℕ) (Mk δ Δt : ℝ) : ℝ :=
  4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) +
    (24 * Mk ^ 2 / Δt) *
      (√2 * (1 + √(2 * δ)) / (n : ℝ) +
        (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
      (1 + √(δ / 2)) +
    (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2

/-- Definitional unfolding of `quantileTermK1`. -/
theorem quantileTermK1_def (n : ℕ) (Mk δ Δt : ℝ) :
    quantileTermK1 n Mk δ Δt =
      4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) +
        (24 * Mk ^ 2 / Δt) *
          (√2 * (1 + √(2 * δ)) / (n : ℝ) +
            (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
          (1 + √(δ / 2)) +
        (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 := by rfl

/-- Non-asymptotic numerator perturbation term `K_2(n, M_k, δ)` in Theorem `the_theorem`
(line 312). -/
noncomputable def quantileTermK2 (n : ℕ) (Mk δ : ℝ) : ℝ :=
  (12 * Mk ^ ((3 : ℝ) / 2) / √(2 * (n : ℝ))) * (1 + √(2 * δ)) * (1 + √(δ / 2))

/-- Definitional unfolding of `quantileTermK2`. -/
theorem quantileTermK2_def (n : ℕ) (Mk δ : ℝ) :
    quantileTermK2 n Mk δ =
      (12 * Mk ^ ((3 : ℝ) / 2) / √(2 * (n : ℝ))) * (1 + √(2 * δ)) * (1 + √(δ / 2)) := by rfl

/-- Non-asymptotic quantile upper bound `𝒬(n, δ, M_k, λ_{1:T}, Δ_{1:T})` in Theorem `the_theorem`
(`\label{x_bound}`, line 302). -/
noncomputable def nonAsymptoticQuantile (n T : ℕ) (δ Mk : ℝ) (lam Δ : ℕ → ℝ) : ℝ :=
  if h : (Finset.range T).Nonempty then
    2 * (T : ℝ) *
      (Finset.range T).sup' h
        (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) /
          (lam t - quantileTermK1 n Mk δ (Δ t))) *
      (√δ + quantileTermK2 n Mk δ /
        (Finset.range T).inf' h
          (fun t ↦ Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))))) ^ 2
  else 0

/-- Definitional unfolding of `nonAsymptoticQuantile` for `0 < T`. -/
theorem nonAsymptoticQuantile_of_pos (n : ℕ) {T : ℕ} (hT : 0 < T) (δ Mk : ℝ) (lam Δ : ℕ → ℝ) :
    nonAsymptoticQuantile n T δ Mk lam Δ =
      2 * (T : ℝ) *
        (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) /
            (lam t - quantileTermK1 n Mk δ (Δ t))) *
        (√δ + quantileTermK2 n Mk δ /
          (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))))) ^ 2 := by
  simp [nonAsymptoticQuantile, Finset.nonempty_range_iff.mpr hT.ne']

/-- Simplified non-asymptotic quantile upper bound `𝒬_s` (`\mathscr{Q}`) in Corollary
`bound_simple` (`\label{x_simplified}`, line 342). -/
noncomputable def simplifiedQuantile (c : ℝ) (n T : ℕ) (δ Mk : ℝ) (lam Δ : ℕ → ℝ) : ℝ :=
  if h : (Finset.range T).Nonempty then
    2 * (1 + c⁻¹) ^ 2 * (T : ℝ) * δ *
      (Finset.range T).sup' h
        (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) /
          (lam t - quantileTermK1 n Mk δ (Δ t)))
  else 0

/-- Definitional unfolding of `simplifiedQuantile` for `0 < T`. -/
theorem simplifiedQuantile_of_pos (c : ℝ) (n : ℕ) {T : ℕ} (hT : 0 < T) (δ Mk : ℝ)
    (lam Δ : ℕ → ℝ) :
    simplifiedQuantile c n T δ Mk lam Δ =
      2 * (1 + c⁻¹) ^ 2 * (T : ℝ) * δ *
        (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) /
            (lam t - quantileTermK1 n Mk δ (Δ t))) := by
  simp [simplifiedQuantile, Finset.nonempty_range_iff.mpr hT.ne']

/-- Spectral gap condition `(SP1)` (`\label{A4bis}`, line 316):
`(12 M_k / √n) (1 + √(δ / 2)) < min_{t < T} Δ_t`. -/
def SpectralGapCondition (n T : ℕ) (Mk δ : ℝ) (Δ : ℕ → ℝ) : Prop :=
  ∀ t < T, (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < Δ t

@[simp]
theorem spectralGapCondition_iff {n T : ℕ} {Mk δ : ℝ} {Δ : ℕ → ℝ} :
    SpectralGapCondition n T Mk δ Δ ↔
      ∀ t < T, (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < Δ t := by rfl

/-- Eigenvalue lower-bound condition `(SP2)` (`\label{lambda_t_condition}`, line 320):
`K_{1,t}(n, M_k, δ, Δ_t) < λ_t` for all `t < T`. -/
def EigenvalueCondition (n T : ℕ) (Mk δ : ℝ) (lam Δ : ℕ → ℝ) : Prop :=
  ∀ t < T, quantileTermK1 n Mk δ (Δ t) < lam t

@[simp]
theorem eigenvalueCondition_iff {n T : ℕ} {Mk δ : ℝ} {lam Δ : ℕ → ℝ} :
    EigenvalueCondition n T Mk δ lam Δ ↔
      ∀ t < T, quantileTermK1 n Mk δ (Δ t) < lam t := by rfl

/-- Additional condition `(SP3)` (`\label{K_3_simplified}`, line 333) in Corollary `bound_simple`:
`c * K_2(n, M_k, δ) / √δ ≤ Δ_t √(λ_t - 4 M_k √(δ / n))` for all `t < T`. -/
def SimplifiedQuantileCondition (c : ℝ) (n T : ℕ) (Mk δ : ℝ) (lam Δ : ℕ → ℝ) : Prop :=
  ∀ t < T, c * quantileTermK2 n Mk δ / √δ ≤ Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))

@[simp]
theorem simplifiedQuantileCondition_iff {c : ℝ} {n T : ℕ} {Mk δ : ℝ} {lam Δ : ℕ → ℝ} :
    SimplifiedQuantileCondition c n T Mk δ lam Δ ↔
      ∀ t < T, c * quantileTermK2 n Mk δ / √δ ≤ Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))) := by rfl

/-- Chi-squared `(1 - α)`-quantile `q_{1-α}(χ^2(T))` on the canonical
`TauCeti.Probability.chiSquaredMeasure` carrier (Section 4). -/
noncomputable def chiSqQuantile (T : ℕ) (α : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure (T : ℝ)).quantile (1 - α)

/-- Definitional unfolding of `chiSqQuantile`. -/
theorem chiSqQuantile_def (T : ℕ) (α : ℝ) :
    chiSqQuantile T α = (TauCeti.Probability.chiSquaredMeasure (T : ℝ)).quantile (1 - α) := by rfl

/-- Asymptotic-bridging quantile upper bound
`q_{1-α}(χ^2(T)) max_{t < T} (1 - ρ_t / (√n λ_t Δ_t))⁻¹` in Proposition `Condition_simplification`
(`\label{simplied_quantile}`, line 446). -/
noncomputable def maxCalibratedQuantile (n T : ℕ) (α : ℝ) (ρ lam Δ : ℕ → ℝ) : ℝ :=
  if h : (Finset.range T).Nonempty then
    chiSqQuantile T α *
      (Finset.range T).sup' h (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹)
  else 0

/-- Definitional unfolding of `maxCalibratedQuantile` for `0 < T`. -/
theorem maxCalibratedQuantile_of_pos (n : ℕ) {T : ℕ} (hT : 0 < T) (α : ℝ) (ρ lam Δ : ℕ → ℝ) :
    maxCalibratedQuantile n T α ρ lam Δ =
      chiSqQuantile T α *
        (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) := by
  simp [maxCalibratedQuantile, Finset.nonempty_range_iff.mpr hT.ne']

/-- Direction-averaged quantile bound `Q_{1-α}(n, α, ρ_{1:T}, λ_{1:T}, Δ_{1:T})`
(`\label{eq:quantile-moy}`, line 458). -/
noncomputable def averagedQuantile (n T : ℕ) (α : ℝ) (ρ lam Δ : ℕ → ℝ) : ℝ :=
  chiSqQuantile T α *
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹)

/-- Definitional unfolding of `averagedQuantile`. -/
theorem averagedQuantile_def (n T : ℕ) (α : ℝ) (ρ lam Δ : ℕ → ℝ) :
    averagedQuantile n T α ρ lam Δ =
      chiSqQuantile T α *
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) := by rfl

/-- Data-driven hyperparameter calibration `ρ = η √n min_{t < T} (λ̂_t Δ̂_t)` (`\label{eq:rhofinal}`
for `η = 1 / 2`, line 477, and Remark at line 482 for `0 < η < 1`). -/
noncomputable def calibratedRho (η : ℝ) (n T : ℕ) (lamHat ΔHat : ℕ → ℝ) : ℝ :=
  if h : (Finset.range T).Nonempty then
    η * √(n : ℝ) * (Finset.range T).inf' h (fun t ↦ lamHat t * ΔHat t)
  else 0

/-- Definitional unfolding of `calibratedRho` for `0 < T`. -/
theorem calibratedRho_of_pos (η : ℝ) (n : ℕ) {T : ℕ} (hT : 0 < T) (lamHat ΔHat : ℕ → ℝ) :
    calibratedRho η n T lamHat ΔHat =
      η * √(n : ℝ) *
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ lamHat t * ΔHat t) := by
  simp [calibratedRho, Finset.nonempty_range_iff.mpr hT.ne']

/-- Data-driven truncation parameter `T̂` (`\label{eq:choixT}`, lines 495–499):
`max {t : ℕ | ∀ s < t, √λ̂_1 / √(2 n) ≤ λ̂_s ∧ √Δ̂_1 / √n ≤ 2 Δ̂_s}`. -/
noncomputable def selectedTruncation (n : ℕ) (lamHat ΔHat : ℕ → ℝ) : ℕ :=
  sSup {t : ℕ | ∀ s < t,
    √(lamHat 0) / √(2 * (n : ℝ)) ≤ lamHat s ∧ √(ΔHat 0) / √(n : ℝ) ≤ 2 * ΔHat s}

/-- Definitional unfolding of `selectedTruncation`. -/
theorem selectedTruncation_def (n : ℕ) (lamHat ΔHat : ℕ → ℝ) :
    selectedTruncation n lamHat ΔHat =
      sSup {t : ℕ | ∀ s < t,
        √(lamHat 0) / √(2 * (n : ℝ)) ≤ lamHat s ∧ √(ΔHat 0) / √(n : ℝ) ≤ 2 * ΔHat s} := by rfl

end QuantilesAndCalibration

end Papers.arxiv_2604_07153
