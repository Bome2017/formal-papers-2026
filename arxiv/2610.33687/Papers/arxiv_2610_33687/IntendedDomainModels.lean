module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_33687.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Intended-Domain Probability Models and Joint Non-Vacuity Witnesses

Concrete infinite-product probability spaces, complex base entry distributions, non-constant
empirical weight sequences, and superlinear, linear, and sublinear tensor fold schedules
simultaneously inhabiting the distributional, mixed-moment, weight, and asymptotic dimension
assumptions for sample covariance matrices of large-fold tensor vectors.

## Main declarations
- `JointTensorSampleSpace`, `jointTensorMeasure`,
  `jointBaseEntry`, `jointBaseCopyFamily`,
  `identDistrib_jointBaseEntry`,
  `isIIDBaseCopyFamily_jointBaseCopyFamily`: canonical `Measure.infinitePi`
  probability space realizing a base entry and independent $m(n) \times k(n) \times n$ copy
  families simultaneously across all dimensions $n \in \mathbb{N}_+$.
- `uniformFinMeasure`, `integral_uniformFinMeasure`: uniform
  measure on `Fin N` (a probability measure under `NeZero N`) and its Bochner integral formula.
- `unitCircleEntry`, `isAdmissibleBaseEntry_unitCircleEntry`,
  `isOffDiagMixedMomentZero_unitCircleEntry`,
  `ae_norm_unitCircleEntry_eq_one`,
  `absMoment_unitCircleEntry_four`: continuous uniform-phase law on the complex
  unit circle satisfying full off-diagonal mixed-moment vanishing and $m_4 = 1$.
- `fourPhaseEntry`, `isAdmissibleBaseEntry_fourPhaseEntry`,
  `isUnitDiffMixedMomentZero_fourPhaseEntry`,
  `not_isOffDiagMixedMomentZero_fourPhaseEntry`: four-phase discrete unit-modulus
  complex law witnessing that off-diagonal mixed-moment vanishing for all $p \ne q$ is strictly
  stronger than unit-difference mixed-moment vanishing $|p - q| = 1$.
- `eightPointEntry`, `exists_im_ne_zero_eightPointEntry`,
  `isAdmissibleBaseEntry_eightPointEntry`,
  `isUnitDiffMixedMomentZero_eightPointEntry`,
  `absMoment_eightPointEntry_four`: genuinely complex non-constant-modulus law
  with $m_4 = 2 > 1$.
- `alternatingWeightSeq`, `alternatingWeightMoment`,
  `isConvergentWeightSeq_alternatingWeightSeq`,
  `alternatingWeightMoment_le_pow`: non-constant weight sequence with convergent
  empirical moments satisfying the Carleman moment growth bound.
- `decreasingWeightSeq`, `strictAnti_decreasingWeightSeq`,
  `injective_decreasingWeightSeq`, `isConvergentWeightSeq_decreasingWeightSeq`,
  `three_halves_pow_le_two_mul_pow`, `decreasingWeightMoment_le_pow`: strictly decreasing
  injective weight sequence in $(1, 2]$ with convergent empirical moments and Carleman bound.
- `quadFoldSeq`, `quadSampleSeq`,
  `linFoldSeq`, `linSampleSeq`,
  `sublinFoldSeq`, `sublinSampleSeq`: explicit quadratic
  ($k(n)/n \to \infty$, $k(n)/n^2 \to 1$), linear ($k(n)/n \to 1$), and logarithmic sublinear
  ($k(n)/n \to 0$) asymptotic tensor dimension schedules.
- `exists_jointModel_unitModulus_offDiag`,
  `exists_jointModel_unitModulus_offDiag_injectiveWeights`,
  `exists_jointModel_unitModulus_strictUnitDiff`,
  `exists_jointModel_of_superlinear_growth`,
  `exists_jointModel_nonUnitModulus_superlinear`,
  `exists_jointModel_nonUnitModulus_linear`,
  `exists_jointModel_nonUnitModulus_linear_injectiveWeights`,
  `exists_jointModel_nonUnitModulus_sublinear`,
  `exists_jointModel_nonUnitModulus_sublinear_injectiveWeights`,
  `exists_jointModel_mainTheorems`: joint intended-domain inhabitation
  witnesses combining the infinite-product realization with concrete laws, injective weights,
  and dimension regimes.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 1: `\label{Assumption-distribution}`, `\label{Assumption-distribution-prime}` (and
    separation
    remark),
    `\label{Thm-variance}`.
  - Section 4: `\label{thm-moment-relative-error}`.
  - Section 6: `\label{sec:example-unit-modulus}`,
    `\label{prop-example-moment-growth}`.

## Formalization notes
None.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_33687

section JointInfiniteProduct

/-- Canonical infinite-product sample space indexing a distinguished base coordinate `Sum.inr ()`
together with all tensor entry coordinates `(n, α, l, j)` across every dimension `n : ℕ+`. -/
abbrev JointTensorSampleSpace (Ω₀ : Type*) (k m : ℕ+ → ℕ) :=
  (((n : ℕ+) × Fin (m n) × Fin (k n) × Fin n) ⊕ Unit) → Ω₀

/-- Infinite-product measure $\bigotimes_i P_0$ on `JointTensorSampleSpace Ω₀ k m`. -/
noncomputable def jointTensorMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (k m : ℕ+ → ℕ) : Measure (JointTensorSampleSpace Ω₀ k m) :=
  Measure.infinitePi fun _ ↦ P₀
theorem jointTensorMeasure_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (k m : ℕ+ → ℕ) : jointTensorMeasure P₀ k m = Measure.infinitePi fun _ ↦ P₀ := by rfl

/-- `jointTensorMeasure P₀ k m` is a probability measure whenever `P₀` is a probability measure. -/
instance instIsProbabilityMeasureJointTensorMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (k m : ℕ+ → ℕ) :
    IsProbabilityMeasure (jointTensorMeasure P₀ k m) := by
  rw [jointTensorMeasure_def]; infer_instance

/-- Distinguished base random variable $\xi(\omega) = \xi_0(\omega(\mathrm{inr}\, ()))$ on
`JointTensorSampleSpace Ω₀ k m`. -/
def jointBaseEntry {Ω₀ : Type*} (ξ₀ : Ω₀ → ℂ) (k m : ℕ+ → ℕ)
    (ω : JointTensorSampleSpace Ω₀ k m) : ℂ :=
  ξ₀ (ω (Sum.inr ()))
theorem jointBaseEntry_def {Ω₀ : Type*} (ξ₀ : Ω₀ → ℂ) (k m : ℕ+ → ℕ) :
    jointBaseEntry ξ₀ k m = fun ω ↦ ξ₀ (ω (Sum.inr ())) := by rfl
@[simp, grind =]
theorem jointBaseEntry_apply {Ω₀ : Type*} (ξ₀ : Ω₀ → ℂ) (k m : ℕ+ → ℕ)
    (ω : JointTensorSampleSpace Ω₀ k m) :
    jointBaseEntry ξ₀ k m ω = ξ₀ (ω (Sum.inr ())) := by rfl

/-- Coordinate copy family $y_{n,\alpha,l,j}(\omega) = \xi_0(\omega(\mathrm{inl}\, (n,\alpha,l,j)))$
on `JointTensorSampleSpace Ω₀ k m`. -/
def jointBaseCopyFamily {Ω₀ : Type*} (ξ₀ : Ω₀ → ℂ) (k m : ℕ+ → ℕ) (n : ℕ+)
    (α : Fin (m n)) (l : Fin (k n)) (j : Fin n) (ω : JointTensorSampleSpace Ω₀ k m) : ℂ :=
  ξ₀ (ω (Sum.inl ⟨n, α, l, j⟩))
theorem jointBaseCopyFamily_def {Ω₀ : Type*} (ξ₀ : Ω₀ → ℂ) (k m : ℕ+ → ℕ) (n : ℕ+) :
    jointBaseCopyFamily ξ₀ k m n = fun α l j ω ↦ ξ₀ (ω (Sum.inl ⟨n, α, l, j⟩)) := by rfl
@[simp, grind =]
theorem jointBaseCopyFamily_apply {Ω₀ : Type*} (ξ₀ : Ω₀ → ℂ) (k m : ℕ+ → ℕ) (n : ℕ+)
    (α : Fin (m n)) (l : Fin (k n)) (j : Fin n) (ω : JointTensorSampleSpace Ω₀ k m) :
    jointBaseCopyFamily ξ₀ k m n α l j ω = ξ₀ (ω (Sum.inl ⟨n, α, l, j⟩)) := by rfl

@[fun_prop]
theorem measurable_jointBaseEntry {Ω₀ : Type*} [MeasurableSpace Ω₀] {ξ₀ : Ω₀ → ℂ}
    (hξ₀ : Measurable ξ₀) (k m : ℕ+ → ℕ) :
    Measurable (jointBaseEntry ξ₀ k m) := by
  rw [jointBaseEntry_def]; fun_prop

@[fun_prop]
theorem measurable_jointBaseCopyFamily {Ω₀ : Type*} [MeasurableSpace Ω₀] {ξ₀ : Ω₀ → ℂ}
    (hξ₀ : Measurable ξ₀) (k m : ℕ+ → ℕ) (n : ℕ+) (α : Fin (m n)) (l : Fin (k n)) (j : Fin n) :
    Measurable (jointBaseCopyFamily ξ₀ k m n α l j) := by
  have hfn : jointBaseCopyFamily ξ₀ k m n α l j =
      fun ω : JointTensorSampleSpace Ω₀ k m ↦ ξ₀ (ω (Sum.inl ⟨n, α, l, j⟩)) := by ext ω; rfl
  rw [hfn]; fun_prop

private lemma identDistrib_eval_infinitePi {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : AEMeasurable ξ₀ P₀) (k m : ℕ+ → ℕ)
    (idx : ((n : ℕ+) × Fin (m n) × Fin (k n) × Fin n) ⊕ Unit) :
    IdentDistrib (fun ω : JointTensorSampleSpace Ω₀ k m ↦ ξ₀ (ω idx)) ξ₀
      (jointTensorMeasure P₀ k m) P₀ := by
  have hmp : MeasurePreserving (Function.eval idx) (jointTensorMeasure P₀ k m) P₀ := by
    rw [jointTensorMeasure_def]; exact measurePreserving_eval_infinitePi (fun _ ↦ P₀) idx
  refine ⟨AEMeasurable.comp_quasiMeasurePreserving hξ₀ hmp.quasiMeasurePreserving, hξ₀, ?_⟩
  change Measure.map (ξ₀ ∘ Function.eval idx) (jointTensorMeasure P₀ k m) = Measure.map ξ₀ P₀
  rw [← AEMeasurable.map_map_of_aemeasurable (by simpa [hmp.map_eq] using hξ₀)
    hmp.measurable.aemeasurable, hmp.map_eq]

/-- `jointBaseEntry ξ₀ k m` under `jointTensorMeasure P₀ k m` has the same distribution as `ξ₀`
under `P₀`. -/
theorem identDistrib_jointBaseEntry {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : Measurable ξ₀) (k m : ℕ+ → ℕ) :
    IdentDistrib (jointBaseEntry ξ₀ k m) ξ₀ (jointTensorMeasure P₀ k m) P₀ :=
  identDistrib_eval_infinitePi P₀ hξ₀.aemeasurable k m (Sum.inr ())

/-- Absolute moments of `jointBaseEntry ξ₀ k m` agree with those of `ξ₀`. -/
theorem absMoment_jointBaseEntry {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : Measurable ξ₀) (k m : ℕ+ → ℕ) (p : ℕ) :
    absMoment (jointBaseEntry ξ₀ k m) (jointTensorMeasure P₀ k m) p = absMoment ξ₀ P₀ p := by
  rw [absMoment_def, absMoment_def]
  exact ((identDistrib_jointBaseEntry P₀ hξ₀ k m).comp (measurable_norm.pow_const p)).integral_eq

/-- Transfer of `IsAdmissibleBaseEntry` from `(Ω₀, P₀)` to `jointBaseEntry` on
`JointTensorSampleSpace Ω₀ k m`. -/
theorem isAdmissibleBaseEntry_jointBaseEntry {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hadm : IsAdmissibleBaseEntry ξ₀ P₀)
    (k m : ℕ+ → ℕ) :
    IsAdmissibleBaseEntry (jointBaseEntry ξ₀ k m) (jointTensorMeasure P₀ k m) := by
  have hid : IdentDistrib (jointBaseEntry ξ₀ k m) ξ₀ (jointTensorMeasure P₀ k m) P₀ :=
    identDistrib_eval_infinitePi P₀ hadm.aestronglyMeasurable.aemeasurable k m (Sum.inr ())
  refine ⟨hid.aestronglyMeasurable_iff.mpr hadm.aestronglyMeasurable,
    fun p hp ↦ hid.memLp_iff.mpr (hadm.memLp p hp),
    hid.integral_eq.trans hadm.integral_eq_zero, ?_⟩
  have hid2 : ∫ ω, ‖jointBaseEntry ξ₀ k m ω‖ ^ 2 ∂jointTensorMeasure P₀ k m =
      ∫ ω₀, ‖ξ₀ ω₀‖ ^ 2 ∂P₀ :=
    (hid.comp (measurable_norm.pow_const 2)).integral_eq
  rw [absMoment_def, hid2, ← absMoment_def, hadm.second_moment_eq_one]

/-- Transfer of `IsUnitDiffMixedMomentZero` from `(Ω₀, P₀)` to `jointBaseEntry`. -/
theorem isUnitDiffMixedMomentZero_jointBaseEntry {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : Measurable ξ₀)
    (hmix : IsUnitDiffMixedMomentZero ξ₀ P₀) (k m : ℕ+ → ℕ) :
    IsUnitDiffMixedMomentZero (jointBaseEntry ξ₀ k m) (jointTensorMeasure P₀ k m) := by
  rw [isUnitDiffMixedMomentZero_iff]
  intro p q hp hq habs
  have hid : ∫ ω, jointBaseEntry ξ₀ k m ω ^ p * star (jointBaseEntry ξ₀ k m ω) ^ q
      ∂jointTensorMeasure P₀ k m = ∫ ω₀, ξ₀ ω₀ ^ p * star (ξ₀ ω₀) ^ q ∂P₀ :=
    ((identDistrib_jointBaseEntry P₀ hξ₀ k m).comp
      (u := fun z : ℂ ↦ z ^ p * star z ^ q) (by fun_prop)).integral_eq
  exact hid.trans (isUnitDiffMixedMomentZero_iff.mp hmix p q hp hq habs)

/-- Equivalence of `IsOffDiagMixedMomentZero` between `jointBaseEntry` and `ξ₀`. -/
theorem isOffDiagMixedMomentZero_jointBaseEntry_iff {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : Measurable ξ₀)
    (k m : ℕ+ → ℕ) :
    IsOffDiagMixedMomentZero (jointBaseEntry ξ₀ k m) (jointTensorMeasure P₀ k m) ↔
      IsOffDiagMixedMomentZero ξ₀ P₀ := by
  simp only [isOffDiagMixedMomentZero_iff]
  refine forall₂_congr fun p q ↦ imp_congr_right fun _ ↦ ?_
  have hid : ∫ ω, jointBaseEntry ξ₀ k m ω ^ p * star (jointBaseEntry ξ₀ k m ω) ^ q
      ∂jointTensorMeasure P₀ k m = ∫ ω₀, ξ₀ ω₀ ^ p * star (ξ₀ ω₀) ^ q ∂P₀ :=
    ((identDistrib_jointBaseEntry P₀ hξ₀ k m).comp
      (u := fun z : ℂ ↦ z ^ p * star z ^ q) (by fun_prop)).integral_eq
  rw [hid]

/-- Transfer of `IsOffDiagMixedMomentZero` from `(Ω₀, P₀)` to `jointBaseEntry`. -/
theorem isOffDiagMixedMomentZero_jointBaseEntry {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : Measurable ξ₀)
    (hmix : IsOffDiagMixedMomentZero ξ₀ P₀) (k m : ℕ+ → ℕ) :
    IsOffDiagMixedMomentZero (jointBaseEntry ξ₀ k m) (jointTensorMeasure P₀ k m) :=
  (isOffDiagMixedMomentZero_jointBaseEntry_iff P₀ hξ₀ k m).mpr hmix

/-- Transfer of almost sure unit modulus from `ξ₀` to `jointBaseEntry`. -/
theorem ae_norm_jointBaseEntry_eq_one {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : Measurable ξ₀)
    (hnorm : ∀ᵐ ω₀ ∂P₀, ‖ξ₀ ω₀‖ = 1) (k m : ℕ+ → ℕ) :
    ∀ᵐ ω ∂jointTensorMeasure P₀ k m, ‖jointBaseEntry ξ₀ k m ω‖ = 1 :=
  (identDistrib_jointBaseEntry P₀ hξ₀ k m).symm.ae_snd
    (isClosed_eq continuous_norm continuous_const).measurableSet hnorm

/-- For every dimension `n : ℕ+`, `jointBaseCopyFamily ξ₀ k m n` forms an i.i.d. copy family of
`jointBaseEntry ξ₀ k m` under `jointTensorMeasure P₀ k m`. -/
theorem isIIDBaseCopyFamily_jointBaseCopyFamily {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {ξ₀ : Ω₀ → ℂ} (hξ₀ : Measurable ξ₀)
    (k m : ℕ+ → ℕ) (n : ℕ+) :
    IsIIDBaseCopyFamily (jointBaseEntry ξ₀ k m) (jointBaseCopyFamily ξ₀ k m n)
      (jointTensorMeasure P₀ k m) := by
  let emb : Fin (m n) × Fin (k n) × Fin n →
      (((n' : ℕ+) × Fin (m n') × Fin (k n') × Fin n') ⊕ Unit) :=
    fun idx ↦ Sum.inl ⟨n, idx.1, idx.2.1, idx.2.2⟩
  have hemb : Function.Injective emb := by
    intro p q hpq
    have hsig : (⟨n, p⟩ : (n' : ℕ+) × Fin (m n') × Fin (k n') × Fin n') = ⟨n, q⟩ :=
      Sum.inl.inj hpq
    injection hsig with _ hpq_heq
  have hind_all : iIndepFun
      (fun (idx : (((n' : ℕ+) × Fin (m n') × Fin (k n') × Fin n') ⊕ Unit))
        (ω : JointTensorSampleSpace Ω₀ k m) ↦ ξ₀ (ω idx))
      (jointTensorMeasure P₀ k m) := by
    rw [jointTensorMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ ↦ P₀) (X := fun _ ω₀ ↦ ξ₀ ω₀) (fun _ ↦ hξ₀)
  refine ⟨hind_all.precomp hemb, fun α l j ↦ ?_⟩
  exact (identDistrib_eval_infinitePi P₀ hξ₀.aemeasurable k m
    (Sum.inl ⟨n, α, l, j⟩)).trans (identDistrib_jointBaseEntry P₀ hξ₀ k m).symm

end JointInfiniteProduct

section ConcreteBaseLaws

/-- Uniform measure $N^{-1} \sum_{x \in \mathrm{Fin}\, N} \delta_x$ on `Fin N` (a probability
measure whenever `N ≠ 0`). -/
noncomputable def uniformFinMeasure (N : ℕ) : Measure (Fin N) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ x : Fin N, Measure.dirac x
theorem uniformFinMeasure_def (N : ℕ) :
    uniformFinMeasure N = ((N : ℝ≥0∞)⁻¹) • ∑ x : Fin N, Measure.dirac x := by rfl

/-- `uniformFinMeasure N` is a probability measure for every `N` with `[NeZero N]`. -/
instance instIsProbabilityMeasureUniformFinMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformFinMeasure N) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def]
  have hsum : (∑ x : Fin N, Measure.dirac x) Set.univ = (N : ℝ≥0∞) := by simp
  rw [smul_apply, hsum, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)

@[simp]
theorem integral_uniformFinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E) :
    ∫ x, f x ∂uniformFinMeasure N = (1 / (N : ℝ)) • ∑ x : Fin N, f x := by
  rw [uniformFinMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun y _ ↦ integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, one_div]

/-- Real-valued specialization of `integral_uniformFinMeasure` written with multiplication. -/
theorem integral_uniformFinMeasure_real (N : ℕ) (f : Fin N → ℝ) :
    ∫ x, f x ∂uniformFinMeasure N = (1 / (N : ℝ)) * ∑ x : Fin N, f x := by simp

/-- Lebesgue measure restricted to $(0, 1]$ is a probability measure. -/
scoped instance instIsProbabilityMeasureVolumeRestrictIocZeroOne :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Uniform-phase complex unit-circle random variable
$\theta \mapsto \exp(2 \pi i \theta)$ on $(0, 1]$. -/
noncomputable def unitCircleEntry (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * θ * Complex.I)
theorem unitCircleEntry_def :
    unitCircleEntry = fun θ : ℝ ↦ Complex.exp (2 * Real.pi * θ * Complex.I) := by rfl
@[simp, grind =]
theorem unitCircleEntry_apply (θ : ℝ) :
    unitCircleEntry θ = Complex.exp (2 * Real.pi * θ * Complex.I) := by rfl

@[fun_prop]
theorem continuous_unitCircleEntry : Continuous unitCircleEntry := by
  rw [unitCircleEntry_def]; fun_prop

@[fun_prop]
theorem measurable_unitCircleEntry : Measurable unitCircleEntry :=
  continuous_unitCircleEntry.measurable

/-- `unitCircleEntry θ` has norm $1$ for every $\theta \in \mathbb{R}$. -/
theorem norm_unitCircleEntry (θ : ℝ) : ‖unitCircleEntry θ‖ = 1 := by
  rw [unitCircleEntry_apply]
  have heq : (2 : ℂ) * Real.pi * θ * Complex.I = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)

/-- `unitCircleEntry` has unit modulus almost surely on $(0, 1]$. -/
theorem ae_norm_unitCircleEntry_eq_one :
    ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖unitCircleEntry θ‖ = 1 :=
  Filter.Eventually.of_forall norm_unitCircleEntry

/-- Every absolute moment of `unitCircleEntry` on $(0, 1]$ equals $1$. -/
theorem absMoment_unitCircleEntry (p : ℕ) :
    absMoment unitCircleEntry (volume.restrict (Set.Ioc (0 : ℝ) 1)) p = 1 := by
  rw [absMoment_def]
  simp only [norm_unitCircleEntry, one_pow, integral_const, probReal_univ, one_smul]

/-- The fourth absolute moment of `unitCircleEntry` on $(0, 1]$ equals $1$. -/
theorem absMoment_unitCircleEntry_four :
    absMoment unitCircleEntry (volume.restrict (Set.Ioc (0 : ℝ) 1)) 4 = 1 :=
  absMoment_unitCircleEntry 4

private lemma integral_Ioc_exp_two_pi_int_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in Set.Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * (m : ℂ) * θ * Complex.I) = 0 := by
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm)
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have hfun : (fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (m : ℂ) * θ * Complex.I)) =
      fun θ : ℝ ↦ Complex.exp (c * θ) := by ext θ; dsimp only [c]; ring_nf
  rw [hfun, ← intervalIntegral.integral_of_le zero_le_one, integral_exp_mul_complex hc]
  have hc1 : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I m
  simp [hc1]

/-- `unitCircleEntry` satisfies off-diagonal mixed-moment vanishing for all $p \ne q$. -/
theorem isOffDiagMixedMomentZero_unitCircleEntry :
    IsOffDiagMixedMomentZero unitCircleEntry (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  rw [isOffDiagMixedMomentZero_iff]
  intro p q hpq
  have hfun : (fun θ : ℝ ↦ unitCircleEntry θ ^ p * star (unitCircleEntry θ) ^ q) =
      fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * θ * Complex.I) := by
    ext θ
    have hconj : star (unitCircleEntry θ) = Complex.exp (-(2 * Real.pi * θ * Complex.I)) := by
      rw [unitCircleEntry_apply, RCLike.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, map_ofNat]
    rw [hconj, unitCircleEntry_apply, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfun]
  exact integral_Ioc_exp_two_pi_int_eq_zero (sub_ne_zero.mpr (by exact_mod_cast hpq))

/-- `unitCircleEntry` satisfies unit-difference mixed-moment vanishing. -/
theorem isUnitDiffMixedMomentZero_unitCircleEntry :
    IsUnitDiffMixedMomentZero unitCircleEntry (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  isOffDiagMixedMomentZero_unitCircleEntry.isUnitDiffMixedMomentZero

/-- `unitCircleEntry` is an admissible centered unit-variance complex base entry on $(0, 1]$. -/
theorem isAdmissibleBaseEntry_unitCircleEntry :
    IsAdmissibleBaseEntry unitCircleEntry (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine ⟨continuous_unitCircleEntry.aestronglyMeasurable,
    fun p _ ↦ MemLp.of_bound continuous_unitCircleEntry.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ ↦ (norm_unitCircleEntry θ).le),
    ?_, absMoment_unitCircleEntry 2⟩
  simpa using isOffDiagMixedMomentZero_iff.mp isOffDiagMixedMomentZero_unitCircleEntry 1 0
    one_ne_zero

private lemma odd_add_of_abs_sub_eq_one {p q : ℕ} (h : |(p : ℤ) - (q : ℤ)| = 1) :
    Odd (p + q) := by
  rcases abs_cases ((p : ℤ) - (q : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ⟨q, by omega⟩
  · exact ⟨p, by omega⟩

private lemma add_neg_pow_mul_star_pow_eq_zero_of_odd {p q : ℕ} (hodd : Odd (p + q)) (z : ℂ) :
    z ^ p * star z ^ q + (-z) ^ p * star (-z) ^ q = 0 := by
  have hneg : (-z) ^ p * star (-z) ^ q = (-1 : ℂ) ^ (p + q) * (z ^ p * star z ^ q) := by
    rw [star_neg, neg_eq_neg_one_mul z, neg_eq_neg_one_mul (star z), mul_pow, mul_pow, pow_add]
    ring
  rw [hneg, hodd.neg_one_pow]; ring

/-- Four-phase discrete unit-modulus complex random variable taking values $1, -1, i, -i$ on
`Fin 4`. -/
def fourPhaseEntry (x : Fin 4) : ℂ :=
  match x with
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I
theorem fourPhaseEntry_def :
    fourPhaseEntry = fun x : Fin 4 ↦
      match x with
      | 0 => 1
      | 1 => -1
      | 2 => Complex.I
      | 3 => -Complex.I := by rfl
@[simp, grind =] theorem fourPhaseEntry_zero : fourPhaseEntry 0 = 1 := by rfl
@[simp, grind =] theorem fourPhaseEntry_one : fourPhaseEntry 1 = -1 := by rfl
@[simp, grind =] theorem fourPhaseEntry_two : fourPhaseEntry 2 = Complex.I := by rfl
@[simp, grind =] theorem fourPhaseEntry_three : fourPhaseEntry 3 = -Complex.I := by rfl

@[fun_prop]
theorem measurable_fourPhaseEntry : Measurable fourPhaseEntry :=
  measurable_of_countable fourPhaseEntry

@[simp]
theorem norm_fourPhaseEntry (x : Fin 4) : ‖fourPhaseEntry x‖ = 1 := by fin_cases x <;> simp

/-- `fourPhaseEntry` has unit modulus almost surely under `uniformFinMeasure 4`. -/
theorem ae_norm_fourPhaseEntry_eq_one :
    ∀ᵐ x ∂uniformFinMeasure 4, ‖fourPhaseEntry x‖ = 1 :=
  Filter.Eventually.of_forall norm_fourPhaseEntry

/-- Every absolute moment of `fourPhaseEntry` under `uniformFinMeasure 4` equals $1$. -/
theorem absMoment_fourPhaseEntry (p : ℕ) :
    absMoment fourPhaseEntry (uniformFinMeasure 4) p = 1 := by rw [absMoment_def]; simp

/-- The fourth absolute moment of `fourPhaseEntry` under `uniformFinMeasure 4` equals $1$. -/
theorem absMoment_fourPhaseEntry_four :
    absMoment fourPhaseEntry (uniformFinMeasure 4) 4 = 1 :=
  absMoment_fourPhaseEntry 4

/-- `fourPhaseEntry` is an admissible centered unit-variance complex base entry under
`uniformFinMeasure 4`. -/
theorem isAdmissibleBaseEntry_fourPhaseEntry :
    IsAdmissibleBaseEntry fourPhaseEntry (uniformFinMeasure 4) := by
  refine ⟨measurable_fourPhaseEntry.aestronglyMeasurable,
    fun p _ ↦ MemLp.of_bound measurable_fourPhaseEntry.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simp),
    ?_, absMoment_fourPhaseEntry 2⟩
  rw [integral_uniformFinMeasure, Fin.sum_univ_four]; simp

/-- `fourPhaseEntry` satisfies unit-difference mixed-moment vanishing by antipodal negation
symmetry. -/
theorem isUnitDiffMixedMomentZero_fourPhaseEntry :
    IsUnitDiffMixedMomentZero fourPhaseEntry (uniformFinMeasure 4) := by
  rw [isUnitDiffMixedMomentZero_iff]
  intro p q _ _ habs
  have hodd := odd_add_of_abs_sub_eq_one habs
  rw [integral_uniformFinMeasure, Fin.sum_univ_four]
  simp only [fourPhaseEntry_zero, fourPhaseEntry_one, fourPhaseEntry_two, fourPhaseEntry_three]
  have h1 := add_neg_pow_mul_star_pow_eq_zero_of_odd hodd 1
  have h2 := add_neg_pow_mul_star_pow_eq_zero_of_odd hodd Complex.I
  have hsum : (1 : ℂ) ^ p * star (1 : ℂ) ^ q + (-1 : ℂ) ^ p * star (-1 : ℂ) ^ q +
      Complex.I ^ p * star Complex.I ^ q + (-Complex.I) ^ p * star (-Complex.I) ^ q = 0 := by
    linear_combination h1 + h2
  rw [hsum, smul_zero]

/-- `fourPhaseEntry` fails full off-diagonal mixed-moment vanishing at $(p, q) = (4, 0)$, showing
that full off-diagonal mixed-moment vanishing is strictly stronger than unit-difference
mixed-moment vanishing. -/
theorem not_isOffDiagMixedMomentZero_fourPhaseEntry :
    ¬ IsOffDiagMixedMomentZero fourPhaseEntry (uniformFinMeasure 4) := by
  intro h
  have h40 := isOffDiagMixedMomentZero_iff.mp h 4 0 (by decide)
  rw [integral_uniformFinMeasure, Fin.sum_univ_four] at h40
  simp only [fourPhaseEntry_zero, fourPhaseEntry_one, fourPhaseEntry_two, fourPhaseEntry_three,
    pow_zero, mul_one, one_pow, Complex.I_pow_four] at h40
  have hcalc : (1 / (4 : ℝ)) • ((1 : ℂ) + (-1) ^ 4 + 1 + (-Complex.I) ^ 4) = 1 := by
    have hI : (-Complex.I) ^ 4 = 1 := by
      calc
        (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
        _ = 1 := by simp
    rw [hI, show (-1 : ℂ) ^ 4 = 1 by norm_num, Complex.real_smul]; norm_num
  exact one_ne_zero (hcalc.symm.trans h40)

/-- Eight-point non-constant-modulus complex random variable taking $0$ on $\{0,1,2,3\}$ and
$\pm \sqrt{2}, \pm i\sqrt{2}$ on $\{4,5,6,7\}$. -/
noncomputable def eightPointEntry (x : Fin 8) : ℂ :=
  match x with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => (Real.sqrt 2 : ℂ)
  | 5 => -(Real.sqrt 2 : ℂ)
  | 6 => (Real.sqrt 2 : ℂ) * Complex.I
  | 7 => -((Real.sqrt 2 : ℂ) * Complex.I)
theorem eightPointEntry_def :
    eightPointEntry = fun x : Fin 8 ↦
      match x with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => 0
      | 4 => (Real.sqrt 2 : ℂ)
      | 5 => -(Real.sqrt 2 : ℂ)
      | 6 => (Real.sqrt 2 : ℂ) * Complex.I
      | 7 => -((Real.sqrt 2 : ℂ) * Complex.I) := by rfl
@[simp, grind =] theorem eightPointEntry_zero : eightPointEntry 0 = 0 := by rfl
@[simp, grind =] theorem eightPointEntry_one : eightPointEntry 1 = 0 := by rfl
@[simp, grind =] theorem eightPointEntry_two : eightPointEntry 2 = 0 := by rfl
@[simp, grind =] theorem eightPointEntry_three : eightPointEntry 3 = 0 := by rfl
@[simp, grind =] theorem eightPointEntry_four : eightPointEntry 4 = (Real.sqrt 2 : ℂ) := by rfl
@[simp, grind =] theorem eightPointEntry_five : eightPointEntry 5 = -(Real.sqrt 2 : ℂ) := by rfl
@[simp, grind =]
theorem eightPointEntry_six : eightPointEntry 6 = (Real.sqrt 2 : ℂ) * Complex.I := by rfl
@[simp, grind =]
theorem eightPointEntry_seven : eightPointEntry 7 = -((Real.sqrt 2 : ℂ) * Complex.I) := by rfl

@[fun_prop]
theorem measurable_eightPointEntry : Measurable eightPointEntry :=
  measurable_of_countable eightPointEntry

/-- `eightPointEntry` takes genuinely non-real complex values with nonzero imaginary part. -/
theorem exists_im_ne_zero_eightPointEntry : ∃ x : Fin 8, (eightPointEntry x).im ≠ 0 :=
  ⟨6, by simp [Real.sqrt_ne_zero'.mpr two_pos]⟩

private lemma norm_eightPointEntry_le (x : Fin 8) : ‖eightPointEntry x‖ ≤ Real.sqrt 2 := by
  fin_cases x <;> simp [abs_of_nonneg (Real.sqrt_nonneg 2)]

private lemma norm_eightPointEntry_active :
    ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 ∧ ‖-(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 ∧
      ‖(Real.sqrt 2 : ℂ) * Complex.I‖ = Real.sqrt 2 ∧
      ‖-((Real.sqrt 2 : ℂ) * Complex.I)‖ = Real.sqrt 2 := by
  simp [abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- `eightPointEntry` is an admissible centered unit-variance complex base entry under
`uniformFinMeasure 8`. -/
theorem isAdmissibleBaseEntry_eightPointEntry :
    IsAdmissibleBaseEntry eightPointEntry (uniformFinMeasure 8) := by
  refine ⟨measurable_eightPointEntry.aestronglyMeasurable,
    fun p _ ↦ MemLp.of_bound measurable_eightPointEntry.aestronglyMeasurable (Real.sqrt 2)
      (Filter.Eventually.of_forall norm_eightPointEntry_le),
    ?_, ?_⟩
  · rw [integral_uniformFinMeasure, Fin.sum_univ_eight]
    simp only [eightPointEntry_zero, eightPointEntry_one, eightPointEntry_two,
      eightPointEntry_three, eightPointEntry_four, eightPointEntry_five, eightPointEntry_six,
      eightPointEntry_seven]
    have hsum : (0 : ℂ) + 0 + 0 + 0 + (Real.sqrt 2 : ℂ) + -(Real.sqrt 2 : ℂ) +
        (Real.sqrt 2 : ℂ) * Complex.I + -((Real.sqrt 2 : ℂ) * Complex.I) = 0 := by ring
    rw [hsum, smul_zero]
  · rw [absMoment_def, integral_uniformFinMeasure_real, Fin.sum_univ_eight]
    obtain ⟨h4, h5, h6, h7⟩ := norm_eightPointEntry_active
    simp only [eightPointEntry_zero, eightPointEntry_one, eightPointEntry_two,
      eightPointEntry_three, eightPointEntry_four, eightPointEntry_five, eightPointEntry_six,
      eightPointEntry_seven, norm_zero, h4, h5, h6, h7]
    rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- `eightPointEntry` satisfies unit-difference mixed-moment vanishing under
`uniformFinMeasure 8`. -/
theorem isUnitDiffMixedMomentZero_eightPointEntry :
    IsUnitDiffMixedMomentZero eightPointEntry (uniformFinMeasure 8) := by
  rw [isUnitDiffMixedMomentZero_iff]
  intro p q hp _ habs
  have hodd := odd_add_of_abs_sub_eq_one habs
  have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  rw [integral_uniformFinMeasure, Fin.sum_univ_eight]
  simp only [eightPointEntry_zero, eightPointEntry_one, eightPointEntry_two, eightPointEntry_three,
    eightPointEntry_four, eightPointEntry_five, eightPointEntry_six, eightPointEntry_seven,
    zero_pow hp0, zero_mul, zero_add]
  have h1 := add_neg_pow_mul_star_pow_eq_zero_of_odd hodd (Real.sqrt 2 : ℂ)
  have h2 := add_neg_pow_mul_star_pow_eq_zero_of_odd hodd ((Real.sqrt 2 : ℂ) * Complex.I)
  have hsum : (Real.sqrt 2 : ℂ) ^ p * star (Real.sqrt 2 : ℂ) ^ q +
      (-(Real.sqrt 2 : ℂ)) ^ p * star (-(Real.sqrt 2 : ℂ)) ^ q +
      ((Real.sqrt 2 : ℂ) * Complex.I) ^ p * star ((Real.sqrt 2 : ℂ) * Complex.I) ^ q +
      (-((Real.sqrt 2 : ℂ) * Complex.I)) ^ p *
        star (-((Real.sqrt 2 : ℂ) * Complex.I)) ^ q = 0 := by
    linear_combination h1 + h2
  rw [hsum, smul_zero]

/-- The fourth absolute moment of `eightPointEntry` under `uniformFinMeasure 8` equals $2$. -/
theorem absMoment_eightPointEntry_four :
    absMoment eightPointEntry (uniformFinMeasure 8) 4 = 2 := by
  rw [absMoment_def, integral_uniformFinMeasure_real, Fin.sum_univ_eight]
  obtain ⟨h4, h5, h6, h7⟩ := norm_eightPointEntry_active
  simp only [eightPointEntry_zero, eightPointEntry_one, eightPointEntry_two, eightPointEntry_three,
    eightPointEntry_four, eightPointEntry_five, eightPointEntry_six, eightPointEntry_seven,
    norm_zero, h4, h5, h6, h7]
  have hp4 : Real.sqrt 2 ^ 4 = 4 := by
    calc
      Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hp4]; norm_num

/-- Strict inequality $1 < m_4$ for `eightPointEntry` under `uniformFinMeasure 8`. -/
theorem one_lt_absMoment_eightPointEntry_four :
    1 < absMoment eightPointEntry (uniformFinMeasure 8) 4 := by
  rw [absMoment_eightPointEntry_four]; norm_num

/-- `eightPointEntry` takes values of distinct moduli ($0$ and $\sqrt{2}$). -/
theorem exists_norm_ne_eightPointEntry :
    ∃ x₁ x₂ : Fin 8, ‖eightPointEntry x₁‖ ≠ ‖eightPointEntry x₂‖ := by
  refine ⟨0, 4, ?_⟩
  obtain ⟨h4, _, _, _⟩ := norm_eightPointEntry_active
  rw [eightPointEntry_zero, eightPointEntry_four, norm_zero, h4]
  exact (Real.sqrt_pos.mpr two_pos).ne

/-- The squared modulus of `eightPointEntry` has unit variance:
$\mathbb{E}[(\|\xi\|^2 - 1)^2] = 1 > 0$. -/
theorem integral_norm_sq_sub_one_sq_eightPointEntry :
    ∫ x, (‖eightPointEntry x‖ ^ 2 - 1) ^ 2 ∂uniformFinMeasure 8 = 1 := by
  rw [integral_uniformFinMeasure_real, Fin.sum_univ_eight]
  obtain ⟨h4, h5, h6, h7⟩ := norm_eightPointEntry_active
  simp only [eightPointEntry_zero, eightPointEntry_one, eightPointEntry_two,
    eightPointEntry_three, eightPointEntry_four, eightPointEntry_five, eightPointEntry_six,
    eightPointEntry_seven, norm_zero, h4, h5, h6, h7]
  rw [Real.sq_sqrt (by norm_num)]; norm_num

end ConcreteBaseLaws

section AlternatingWeights

/-- Non-constant nonnegative weight sequence alternating between $1$ at even indices and $2$ at odd
indices. -/
def alternatingWeightSeq (j : ℕ) : ℝ := if j % 2 = 0 then 1 else 2
theorem alternatingWeightSeq_def (j : ℕ) :
    alternatingWeightSeq j = if j % 2 = 0 then 1 else 2 := by rfl
@[simp, grind =] theorem alternatingWeightSeq_zero : alternatingWeightSeq 0 = 1 := by rfl
@[simp, grind =] theorem alternatingWeightSeq_one : alternatingWeightSeq 1 = 2 := by rfl
@[simp, grind =]
theorem alternatingWeightSeq_two_mul (k : ℕ) : alternatingWeightSeq (2 * k) = 1 := by
  simp [alternatingWeightSeq_def]
@[simp, grind =]
theorem alternatingWeightSeq_two_mul_add_one (k : ℕ) : alternatingWeightSeq (2 * k + 1) = 2 := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [alternatingWeightSeq_def, hmod]

/-- `alternatingWeightSeq` is genuinely non-constant. -/
theorem alternatingWeightSeq_zero_ne_one : alternatingWeightSeq 0 ≠ alternatingWeightSeq 1 := by
  simp

/-- Limiting empirical $q$-th moment $(1 + 2^q) / 2$ of `alternatingWeightSeq`. -/
noncomputable def alternatingWeightMoment (q : ℕ) : ℝ := (1 + (2 : ℝ) ^ q) / 2
theorem alternatingWeightMoment_def :
    alternatingWeightMoment = fun q : ℕ ↦ (1 + (2 : ℝ) ^ q) / 2 := by rfl
@[simp, grind =]
theorem alternatingWeightMoment_apply (q : ℕ) :
    alternatingWeightMoment q = (1 + (2 : ℝ) ^ q) / 2 := by rfl

private lemma sum_range_two_mul_alternatingWeightSeq_pow (q : ℕ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (2 * k), alternatingWeightSeq j ^ q =
      (k : ℝ) * (1 + (2 : ℝ) ^ q)
  | 0 => by simp
  | k + 1 => by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, sum_range_two_mul_alternatingWeightSeq_pow q k,
        alternatingWeightSeq_two_mul, alternatingWeightSeq_two_mul_add_one, one_pow]
      push_cast; ring

private lemma abs_empirical_moment_alternatingWeightSeq_sub_le (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    |(1 / (m : ℝ)) * (∑ j ∈ Finset.range m, alternatingWeightSeq j ^ q) -
        alternatingWeightMoment q| ≤ (2 : ℝ) ^ q / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let k : ℕ := m / 2
  have hdiv : 2 * k + m % 2 = m := Nat.div_add_mod m 2
  rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
  · have hm_eq : m = 2 * k := by omega
    have hm_cast : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hm_eq
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    rw [hm_eq, sum_range_two_mul_alternatingWeightSeq_pow, ← hm_eq, alternatingWeightMoment_apply]
    have hdiff : (1 / (m : ℝ)) * ((k : ℝ) * (1 + (2 : ℝ) ^ q)) - (1 + (2 : ℝ) ^ q) / 2 = 0 := by
      rw [hm_cast]; field_simp [hk_ne]; ring
    rw [hdiff, abs_zero]; positivity
  · have hm_eq : m = 2 * k + 1 := by omega
    have hm_cast : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm_eq
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    rw [hm_eq, Finset.sum_range_succ, sum_range_two_mul_alternatingWeightSeq_pow,
      alternatingWeightSeq_two_mul, one_pow, ← hm_eq, alternatingWeightMoment_apply]
    have hdiff : (1 / (m : ℝ)) * ((k : ℝ) * (1 + (2 : ℝ) ^ q) + 1) - (1 + (2 : ℝ) ^ q) / 2 =
        (1 - (2 : ℝ) ^ q) / (2 * (m : ℝ)) := by
      rw [hm_cast]; field_simp [hm_ne]; ring
    rw [hdiff, abs_div, abs_of_pos h2m_pos]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have habs : |1 - (2 : ℝ) ^ q| ≤ 2 * (2 : ℝ) ^ q := by
      rw [abs_of_nonpos (by linarith)]; linarith
    calc
      |1 - (2 : ℝ) ^ q| / (2 * (m : ℝ)) ≤ (2 * (2 : ℝ) ^ q) / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right habs h2m_pos.le
      _ = (2 : ℝ) ^ q / (m : ℝ) := by field_simp [hm_ne]

/-- `alternatingWeightSeq` is a nonnegative weight sequence with positive convergent empirical
moments given by `alternatingWeightMoment`. -/
theorem isConvergentWeightSeq_alternatingWeightSeq :
    IsConvergentWeightSeq alternatingWeightSeq alternatingWeightMoment := by
  refine ⟨fun j ↦ by rw [alternatingWeightSeq_def]; split_ifs <;> norm_num,
    fun q _ ↦ by rw [alternatingWeightMoment_apply]; positivity,
    fun q _ ↦ ?_⟩
  have hzero : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ q / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop ((2 : ℝ) ^ q)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_) hzero
  rw [Real.norm_eq_abs]
  exact abs_empirical_moment_alternatingWeightSeq_sub_le q hm

/-- `alternatingWeightMoment` satisfies the Carleman moment bound
$m_q^{(\tau)} \le 2^q q^q$ for all $q \ge 1$. -/
theorem alternatingWeightMoment_le_pow (q : ℕ) (hq : 1 ≤ q) :
    alternatingWeightMoment q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q := by
  rw [alternatingWeightMoment_apply]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hq_pow : (1 : ℝ) ≤ (q : ℝ) ^ q := one_le_pow₀ (by exact_mod_cast hq)
  calc
    (1 + (2 : ℝ) ^ q) / 2 ≤ ((2 : ℝ) ^ q + (2 : ℝ) ^ q) / 2 := by linarith
    _ = (2 : ℝ) ^ q * 1 := by ring
    _ ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q := mul_le_mul_of_nonneg_left hq_pow (by positivity)

end AlternatingWeights

section DecreasingWeights

/-- Strictly decreasing weight sequence $\tau_j = 1 + 2^{-j} \in (1, 2]$ taking infinitely many
distinct values and converging to $1$. -/
noncomputable def decreasingWeightSeq (j : ℕ) : ℝ := 1 + (1 / 2 : ℝ) ^ j
theorem decreasingWeightSeq_def :
    decreasingWeightSeq = fun j : ℕ ↦ 1 + (1 / 2 : ℝ) ^ j := by rfl
@[simp, grind =]
theorem decreasingWeightSeq_apply (j : ℕ) :
    decreasingWeightSeq j = 1 + (1 / 2 : ℝ) ^ j := by rfl

/-- Every term of `decreasingWeightSeq` is strictly greater than $1$. -/
theorem one_lt_decreasingWeightSeq (j : ℕ) : 1 < decreasingWeightSeq j := by
  rw [decreasingWeightSeq_apply]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]

/-- Every term of `decreasingWeightSeq` is at most $2$. -/
theorem decreasingWeightSeq_le_two (j : ℕ) : decreasingWeightSeq j ≤ 2 := by
  rw [decreasingWeightSeq_apply]
  have hle : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- `decreasingWeightSeq` is strictly antitone on $\mathbb{N}$. -/
theorem strictAnti_decreasingWeightSeq : StrictAnti decreasingWeightSeq := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [decreasingWeightSeq_apply, decreasingWeightSeq_apply, pow_succ]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

/-- `decreasingWeightSeq` is injective on $\mathbb{N}$ (taking infinitely many distinct values). -/
theorem injective_decreasingWeightSeq : Function.Injective decreasingWeightSeq :=
  strictAnti_decreasingWeightSeq.injective

private lemma pow_one_add_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ q : ℕ, (1 + x) ^ q - 1 ≤ (q : ℝ) * (2 : ℝ) ^ q * x
  | 0 => by simp
  | q + 1 => by
      have ih := pow_one_add_sub_one_le hx0 hx1 q
      have hq1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := one_le_pow₀ (by norm_num)
      have hnonneg : 0 ≤ (1 + x) ^ q - 1 := by
        have h1 : (1 : ℝ) ≤ (1 + x) ^ q := one_le_pow₀ (by linarith)
        linarith
      have hmul : ((1 + x) ^ q - 1) * (1 + x) ≤ ((q : ℝ) * (2 : ℝ) ^ q * x) * 2 :=
        mul_le_mul ih (by linarith) (by linarith) (by positivity)
      have hx_le : x ≤ (2 : ℝ) ^ (q + 1) * x := by nlinarith
      have hstep : (1 + x) ^ (q + 1) - 1 = ((1 + x) ^ q - 1) * (1 + x) + x := by
        rw [pow_succ]; ring
      have hpow : (2 : ℝ) ^ (q + 1) = (2 : ℝ) ^ q * 2 := pow_succ (2 : ℝ) q
      rw [hstep, Nat.cast_add, Nat.cast_one]
      nlinarith [hmul, hx_le, hpow]

private lemma sum_range_pow_half (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma abs_empirical_moment_decreasingWeightSeq_sub_one_le (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    |(1 / (m : ℝ)) * (∑ j ∈ Finset.range m, decreasingWeightSeq j ^ q) - 1| ≤
      (2 * (q : ℝ) * (2 : ℝ) ^ q) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdiff : (1 / (m : ℝ)) * (∑ j ∈ Finset.range m, decreasingWeightSeq j ^ q) - 1 =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (decreasingWeightSeq j ^ q - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_sub]
    field_simp [hm_ne]
  rw [hdiff]
  have hterm_nn : ∀ j ∈ Finset.range m, 0 ≤ decreasingWeightSeq j ^ q - 1 := fun j _ ↦ by
    have h1 : (1 : ℝ) ≤ decreasingWeightSeq j := (one_lt_decreasingWeightSeq j).le
    have hp : (1 : ℝ) ≤ decreasingWeightSeq j ^ q := one_le_pow₀ h1
    linarith
  have hsum_nn : 0 ≤ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (decreasingWeightSeq j ^ q - 1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg hterm_nn)
  rw [abs_of_nonneg hsum_nn]
  have hsum_le : ∑ j ∈ Finset.range m, (decreasingWeightSeq j ^ q - 1) ≤
      2 * (q : ℝ) * (2 : ℝ) ^ q := by
    calc
      ∑ j ∈ Finset.range m, (decreasingWeightSeq j ^ q - 1) ≤
          ∑ j ∈ Finset.range m, (q : ℝ) * (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [decreasingWeightSeq_apply]
        exact pow_one_add_sub_one_le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) q
      _ = (q : ℝ) * (2 : ℝ) ^ q * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
      _ ≤ (q : ℝ) * (2 : ℝ) ^ q * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_range_pow_half]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
      _ = 2 * (q : ℝ) * (2 : ℝ) ^ q := by ring
  calc
    (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (decreasingWeightSeq j ^ q - 1) ≤
        (1 / (m : ℝ)) * (2 * (q : ℝ) * (2 : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 * (q : ℝ) * (2 : ℝ) ^ q) / (m : ℝ) := by ring

/-- `decreasingWeightSeq` is a nonnegative weight sequence with all empirical moments converging
to $1$. -/
theorem isConvergentWeightSeq_decreasingWeightSeq :
    IsConvergentWeightSeq decreasingWeightSeq (fun _ ↦ 1) := by
  refine ⟨fun j ↦ (zero_lt_one.trans (one_lt_decreasingWeightSeq j)).le,
    fun _ _ ↦ zero_lt_one, fun q _ ↦ ?_⟩
  have hzero : Filter.Tendsto (fun m : ℕ ↦ (2 * (q : ℝ) * (2 : ℝ) ^ q) / (m : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop (2 * (q : ℝ) * (2 : ℝ) ^ q)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_) hzero
  rw [Real.norm_eq_abs]
  exact abs_empirical_moment_decreasingWeightSeq_sub_one_le q hm

/-- Elementary Carleman comparison $(3 / 2)^q \le (2 q)^q$ for all $q \ge 1$. -/
theorem three_halves_pow_le_two_mul_pow (q : ℕ) (hq : 1 ≤ q) :
    (3 / 2 : ℝ) ^ q ≤ (2 * (q : ℝ)) ^ q := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact pow_le_pow_left₀ (by norm_num) (by linarith) q

/-- Carleman moment growth bound $1 \le 2^q q^q$ for the limiting moments of
`decreasingWeightSeq`. -/
theorem decreasingWeightMoment_le_pow (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q := by
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  calc
    (1 : ℝ) ≤ (3 / 2 : ℝ) ^ q := h1
    _ ≤ (2 * (q : ℝ)) ^ q := three_halves_pow_le_two_mul_pow q hq
    _ = (2 : ℝ) ^ q * (q : ℝ) ^ q := mul_pow 2 (q : ℝ) q

end DecreasingWeights

section AsymptoticRegimes

private lemma tendsto_pnat_val_atTop : Filter.Tendsto (fun n : ℕ+ ↦ (n : ℕ)) Filter.atTop
    Filter.atTop :=
  Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
    ⟨⟨max B 1, by positivity⟩, fun n hn ↦ (le_max_left B 1).trans hn⟩

private lemma isAsymptoticTensorRegime_mul_pow {k : ℕ+ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) (cNat : ℕ+) :
    IsAsymptoticTensorRegime k (fun n ↦ (cNat : ℕ) * (n : ℕ) ^ k n) (cNat : ℝ) := by
  refine ⟨Nat.cast_pos.mpr cNat.pos, hk, ?_, ?_⟩
  · refine Filter.tendsto_atTop_mono' Filter.atTop
      ((hk.eventually_ge_atTop 1).mono fun n hkn ↦ ?_) tendsto_pnat_val_atTop
    calc
      (n : ℕ) = (n : ℕ) ^ 1 := (pow_one (n : ℕ)).symm
      _ ≤ (n : ℕ) ^ k n := Nat.pow_le_pow_right n.pos hkn
      _ ≤ (cNat : ℕ) * (n : ℕ) ^ k n := Nat.le_mul_of_pos_left _ cNat.pos
  · have heq : (fun n : ℕ+ ↦ (((cNat : ℕ) * (n : ℕ) ^ k n : ℕ) : ℝ) / ((n : ℕ) : ℝ) ^ k n) =
        fun _ : ℕ+ ↦ (cNat : ℝ) := by
      ext n
      have hpow_ne : ((n : ℕ) : ℝ) ^ k n ≠ 0 :=
        pow_ne_zero (k n) (Nat.cast_ne_zero.mpr n.ne_zero)
      push_cast
      exact mul_div_cancel_right₀ (cNat : ℝ) hpow_ne
    rw [heq]; exact tendsto_const_nhds

/-- Quadratic fold schedule $k(n) = n^2$. -/
def quadFoldSeq (n : ℕ+) : ℕ := (n : ℕ) ^ 2
theorem quadFoldSeq_def : quadFoldSeq = fun n : ℕ+ ↦ (n : ℕ) ^ 2 := by rfl
@[simp, grind =] theorem quadFoldSeq_apply (n : ℕ+) : quadFoldSeq n = (n : ℕ) ^ 2 := by rfl

/-- Sample-size schedule $m(n) = c_{\mathbb{N}} n^{n^2}$ paired with `quadFoldSeq`. -/
def quadSampleSeq (cNat : ℕ+) (n : ℕ+) : ℕ := (cNat : ℕ) * (n : ℕ) ^ quadFoldSeq n
theorem quadSampleSeq_def (cNat : ℕ+) :
    quadSampleSeq cNat = fun n : ℕ+ ↦ (cNat : ℕ) * (n : ℕ) ^ quadFoldSeq n := by rfl
@[simp, grind =]
theorem quadSampleSeq_apply (cNat : ℕ+) (n : ℕ+) :
    quadSampleSeq cNat n = (cNat : ℕ) * (n : ℕ) ^ quadFoldSeq n := by rfl

/-- `quadFoldSeq` and `quadSampleSeq cNat` satisfy `IsAsymptoticTensorRegime` with limit `cNat`. -/
theorem isAsymptoticTensorRegime_quadFoldSeq (cNat : ℕ+) :
    IsAsymptoticTensorRegime quadFoldSeq (quadSampleSeq cNat) (cNat : ℝ) := by
  refine isAsymptoticTensorRegime_mul_pow ?_ cNat
  refine Filter.tendsto_atTop_mono (fun n : ℕ+ ↦ ?_) tendsto_pnat_val_atTop
  rw [quadFoldSeq_apply, sq]
  exact Nat.le_mul_of_pos_left (n : ℕ) n.pos

/-- In the quadratic regime, $k(n) / n \to \infty$ as $n \to \infty$. -/
theorem tendsto_quadFoldSeq_div :
    Filter.Tendsto (fun n : ℕ+ ↦ (quadFoldSeq n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop := by
  have heq : (fun n : ℕ+ ↦ (quadFoldSeq n : ℝ) / (n : ℕ)) = fun n : ℕ+ ↦ ((n : ℕ) : ℝ) := by
    ext n
    have hn : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    rw [quadFoldSeq_apply, Nat.cast_pow, sq, mul_div_cancel_right₀ _ hn]
  rw [heq]
  exact tendsto_natCast_atTop_atTop.comp tendsto_pnat_val_atTop

/-- In the quadratic regime, $k(n) / n^2 \to 1$ as $n \to \infty$. -/
theorem tendsto_quadFoldSeq_div_rpow_two :
    Filter.Tendsto (fun n : ℕ+ ↦ (quadFoldSeq n : ℝ) / ((n : ℕ) : ℝ) ^ (2 : ℝ)) Filter.atTop
      (nhds 1) := by
  have heq : (fun n : ℕ+ ↦ (quadFoldSeq n : ℝ) / ((n : ℕ) : ℝ) ^ (2 : ℝ)) =
      fun _ : ℕ+ ↦ (1 : ℝ) := by
    ext n
    have hn : ((n : ℕ) : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr n.ne_zero)
    rw [quadFoldSeq_apply, Nat.cast_pow, Real.rpow_two, div_self hn]
  rw [heq]; exact tendsto_const_nhds

/-- Linear fold schedule $k(n) = n$. -/
def linFoldSeq (n : ℕ+) : ℕ := (n : ℕ)
theorem linFoldSeq_def : linFoldSeq = fun n : ℕ+ ↦ (n : ℕ) := by rfl
@[simp, grind =] theorem linFoldSeq_apply (n : ℕ+) : linFoldSeq n = (n : ℕ) := by rfl

/-- Sample-size schedule $m(n) = c_{\mathbb{N}} n^n$ paired with `linFoldSeq`. -/
def linSampleSeq (cNat : ℕ+) (n : ℕ+) : ℕ := (cNat : ℕ) * (n : ℕ) ^ linFoldSeq n
theorem linSampleSeq_def (cNat : ℕ+) :
    linSampleSeq cNat = fun n : ℕ+ ↦ (cNat : ℕ) * (n : ℕ) ^ linFoldSeq n := by rfl
@[simp, grind =]
theorem linSampleSeq_apply (cNat : ℕ+) (n : ℕ+) :
    linSampleSeq cNat n = (cNat : ℕ) * (n : ℕ) ^ linFoldSeq n := by rfl

/-- `linFoldSeq` and `linSampleSeq cNat` satisfy `IsAsymptoticTensorRegime` with limit `cNat`. -/
theorem isAsymptoticTensorRegime_linFoldSeq (cNat : ℕ+) :
    IsAsymptoticTensorRegime linFoldSeq (linSampleSeq cNat) (cNat : ℝ) :=
  isAsymptoticTensorRegime_mul_pow tendsto_pnat_val_atTop cNat

/-- In the linear regime, $k(n) / n \to 1$ as $n \to \infty$. -/
theorem tendsto_linFoldSeq_div :
    Filter.Tendsto (fun n : ℕ+ ↦ (linFoldSeq n : ℝ) / (n : ℕ)) Filter.atTop (nhds 1) := by
  have heq : (fun n : ℕ+ ↦ (linFoldSeq n : ℝ) / (n : ℕ)) = fun _ : ℕ+ ↦ (1 : ℝ) := by
    ext n; exact div_self (Nat.cast_ne_zero.mpr n.ne_zero)
  rw [heq]; exact tendsto_const_nhds

/-- In the linear regime, $k(n) / n = O(1)$ as $n \to \infty$. -/
theorem isBigO_linFoldSeq_div :
    (fun n : ℕ+ ↦ (linFoldSeq n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)) := by
  have heq : (fun n : ℕ+ ↦ (linFoldSeq n : ℝ) / (n : ℕ)) = fun _ : ℕ+ ↦ (1 : ℝ) := by
    ext n; exact div_self (Nat.cast_ne_zero.mpr n.ne_zero)
  rw [heq]

/-- Sublinear logarithmic fold schedule $k(n) = \lfloor \log_2 n \rfloor + 1$. -/
def sublinFoldSeq (n : ℕ+) : ℕ := Nat.log 2 (n : ℕ) + 1
theorem sublinFoldSeq_def : sublinFoldSeq = fun n : ℕ+ ↦ Nat.log 2 (n : ℕ) + 1 := by rfl
@[simp, grind =]
theorem sublinFoldSeq_apply (n : ℕ+) : sublinFoldSeq n = Nat.log 2 (n : ℕ) + 1 := by rfl

/-- Sample-size schedule $m(n) = c_{\mathbb{N}} n^{\lfloor \log_2 n \rfloor + 1}$ paired with
`sublinFoldSeq`. -/
def sublinSampleSeq (cNat : ℕ+) (n : ℕ+) : ℕ := (cNat : ℕ) * (n : ℕ) ^ sublinFoldSeq n
theorem sublinSampleSeq_def (cNat : ℕ+) :
    sublinSampleSeq cNat = fun n : ℕ+ ↦ (cNat : ℕ) * (n : ℕ) ^ sublinFoldSeq n := by rfl
@[simp, grind =]
theorem sublinSampleSeq_apply (cNat : ℕ+) (n : ℕ+) :
    sublinSampleSeq cNat n = (cNat : ℕ) * (n : ℕ) ^ sublinFoldSeq n := by rfl

private lemma tendsto_sublinFoldSeq :
    Filter.Tendsto sublinFoldSeq Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
    ⟨⟨2 ^ B, by positivity⟩, fun n hn ↦ ?_⟩
  have hlog : B ≤ Nat.log 2 (n : ℕ) := by
    calc
      B = Nat.log 2 (2 ^ B) := (Nat.log_pow one_lt_two B).symm
      _ ≤ Nat.log 2 (n : ℕ) := Nat.log_mono_right hn
  rw [sublinFoldSeq_apply]; omega

/-- `sublinFoldSeq` and `sublinSampleSeq cNat` satisfy `IsAsymptoticTensorRegime` with limit
`cNat`. -/
theorem isAsymptoticTensorRegime_sublinFoldSeq (cNat : ℕ+) :
    IsAsymptoticTensorRegime sublinFoldSeq (sublinSampleSeq cNat) (cNat : ℝ) :=
  isAsymptoticTensorRegime_mul_pow tendsto_sublinFoldSeq cNat

private lemma add_one_sq_le_four_mul_two_pow : ∀ k : ℕ, (k + 1) ^ 2 ≤ 4 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | j + 3 => by
      have ih := add_one_sq_le_four_mul_two_pow (j + 2)
      have hstep : (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := by
        calc
          (j + 4) ^ 2 = j * j + 8 * j + 16 := by ring
          _ ≤ 2 * (j * j) + 12 * j + 18 := by omega
          _ = 2 * (j + 3) ^ 2 := by ring
      calc
        (j + 3 + 1) ^ 2 = (j + 4) ^ 2 := rfl
        _ ≤ 2 * (j + 3) ^ 2 := hstep
        _ ≤ 2 * (4 * 2 ^ (j + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (j + 3) := by ring

/-- In the sublinear logarithmic regime, $k(n) / n \to 0$ as $n \to \infty$. -/
theorem tendsto_sublinFoldSeq_div :
    Filter.Tendsto (fun n : ℕ+ ↦ (sublinFoldSeq n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0) := by
  have hsq_tendsto : Filter.Tendsto (fun n : ℕ+ ↦ ((sublinFoldSeq n : ℝ) / (n : ℕ)) ^ 2)
      Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun n : ℕ+ ↦ (4 : ℝ) / (n : ℕ)) Filter.atTop (nhds 0) :=
      (tendsto_natCast_atTop_atTop.comp tendsto_pnat_val_atTop).const_div_atTop 4
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) h4
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hnat : sublinFoldSeq n ^ 2 ≤ 4 * (n : ℕ) := by
      calc
        sublinFoldSeq n ^ 2 = (Nat.log 2 (n : ℕ) + 1) ^ 2 := rfl
        _ ≤ 4 * 2 ^ Nat.log 2 (n : ℕ) := add_one_sq_le_four_mul_two_pow (Nat.log 2 (n : ℕ))
        _ ≤ 4 * (n : ℕ) := Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 n.ne_zero)
    have hreal : (sublinFoldSeq n : ℝ) ^ 2 ≤ 4 * (n : ℕ) := by exact_mod_cast hnat
    calc
      ((sublinFoldSeq n : ℝ) / (n : ℕ)) ^ 2 = (sublinFoldSeq n : ℝ) ^ 2 / (n : ℕ) ^ 2 :=
        div_pow _ _ 2
      _ ≤ (4 * (n : ℕ)) / (n : ℕ) ^ 2 := div_le_div_of_nonneg_right hreal (by positivity)
      _ = (4 : ℝ) / (n : ℕ) := by field_simp [hn_pos.ne']
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (by positivity)

end AsymptoticRegimes

section JointInhabitation

/-- Simultaneous intended-domain inhabitation of the unit-modulus, full off-diagonal mixed-moment,
injective Carleman weight (`decreasingWeightSeq`), and asymptotic tensor regime assumptions for
any `k m` satisfying `IsAsymptoticTensorRegime k m c`. -/
theorem exists_jointModel_unitModulus_offDiag_injectiveWeights {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ) (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsOffDiagMixedMomentZero ξ P ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ = 1) ∧
      absMoment ξ P 4 = 1 ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ (∀ q : ℕ, 1 ≤ q → mTau q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q) ∧
      IsAsymptoticTensorRegime k m c := by
  let P₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  refine ⟨JointTensorSampleSpace ℝ k m, inferInstance, jointTensorMeasure P₀ k m, inferInstance,
    jointBaseEntry unitCircleEntry k m, jointBaseCopyFamily unitCircleEntry k m,
    decreasingWeightSeq, fun _ ↦ 1,
    isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_unitCircleEntry k m,
    isOffDiagMixedMomentZero_jointBaseEntry P₀ measurable_unitCircleEntry
      isOffDiagMixedMomentZero_unitCircleEntry k m,
    ae_norm_jointBaseEntry_eq_one P₀ measurable_unitCircleEntry ae_norm_unitCircleEntry_eq_one k m,
    (absMoment_jointBaseEntry P₀ measurable_unitCircleEntry k m 4).trans
      absMoment_unitCircleEntry_four,
    isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_unitCircleEntry k m,
    injective_decreasingWeightSeq, isConvergentWeightSeq_decreasingWeightSeq,
    decreasingWeightMoment_le_pow, hreg⟩

/-- Simultaneous intended-domain inhabitation of the unit-modulus, full off-diagonal mixed-moment,
non-constant Carleman weight, and asymptotic tensor regime assumptions for any `k m` satisfying
`IsAsymptoticTensorRegime k m c`. -/
theorem exists_jointModel_unitModulus_offDiag {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ) (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsOffDiagMixedMomentZero ξ P ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ = 1) ∧
      absMoment ξ P 4 = 1 ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ τ 0 ≠ τ 1 ∧
      IsConvergentWeightSeq τ mTau ∧ (∀ q : ℕ, 1 ≤ q → mTau q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q) ∧
      IsAsymptoticTensorRegime k m c := by
  obtain ⟨Ω, hM, P, hP, ξ, y, τ, mTau, hξ, hoff, hae, hm4, hy, hinj, hτ, hcarl, hreg'⟩ :=
    exists_jointModel_unitModulus_offDiag_injectiveWeights hreg
  exact ⟨Ω, hM, P, hP, ξ, y, τ, mTau, hξ, hoff, hae, hm4, hy, hinj.ne Nat.zero_ne_one, hτ, hcarl,
    hreg'⟩

/-- Simultaneous intended-domain inhabitation separating unit-difference mixed-moment vanishing
from full off-diagonal mixed-moment vanishing on an infinite-product probability space. -/
theorem exists_jointModel_unitModulus_strictUnitDiff (k m : ℕ+ → ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧
      ¬ IsOffDiagMixedMomentZero ξ P ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ = 1) ∧
      (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) := by
  let P₀ : Measure (Fin 4) := uniformFinMeasure 4
  refine ⟨JointTensorSampleSpace (Fin 4) k m, inferInstance, jointTensorMeasure P₀ k m,
    inferInstance, jointBaseEntry fourPhaseEntry k m, jointBaseCopyFamily fourPhaseEntry k m,
    isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_fourPhaseEntry k m,
    isUnitDiffMixedMomentZero_jointBaseEntry P₀ measurable_fourPhaseEntry
      isUnitDiffMixedMomentZero_fourPhaseEntry k m,
    fun hoff ↦ not_isOffDiagMixedMomentZero_fourPhaseEntry
      ((isOffDiagMixedMomentZero_jointBaseEntry_iff P₀ measurable_fourPhaseEntry k m).mp hoff),
    ae_norm_jointBaseEntry_eq_one P₀ measurable_fourPhaseEntry ae_norm_fourPhaseEntry_eq_one k m,
    isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_fourPhaseEntry k m⟩

/-- Simultaneous intended-domain inhabitation for any superlinear asymptotic tensor regime
($k(n)/n \to \infty$) using the genuinely complex non-unit-modulus entry `eightPointEntry`
($m_4 = 2 > 1$) and the strictly decreasing injective weight sequence `decreasingWeightSeq`. -/
theorem exists_jointModel_of_superlinear_growth {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ) (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ (∃ ω : Ω, (ξ ω).im ≠ 0) ∧
      1 < absMoment ξ P 4 ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ (∀ q : ℕ, 1 ≤ q → mTau q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q) ∧
      IsAsymptoticTensorRegime k m c ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop := by
  let P₀ : Measure (Fin 8) := uniformFinMeasure 8
  obtain ⟨x₀, hx₀⟩ := exists_im_ne_zero_eightPointEntry
  refine ⟨JointTensorSampleSpace (Fin 8) k m, inferInstance, jointTensorMeasure P₀ k m,
    inferInstance, jointBaseEntry eightPointEntry k m, jointBaseCopyFamily eightPointEntry k m,
    decreasingWeightSeq, fun _ ↦ 1,
    isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_eightPointEntry k m,
    isUnitDiffMixedMomentZero_jointBaseEntry P₀ measurable_eightPointEntry
      isUnitDiffMixedMomentZero_eightPointEntry k m,
    ⟨fun _ ↦ x₀, hx₀⟩,
    lt_of_lt_of_eq one_lt_absMoment_eightPointEntry_four
      (absMoment_jointBaseEntry P₀ measurable_eightPointEntry k m 4).symm,
    isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_eightPointEntry k m,
    injective_decreasingWeightSeq, isConvergentWeightSeq_decreasingWeightSeq,
    decreasingWeightMoment_le_pow, hreg, hkn⟩

/-- Simultaneous intended-domain inhabitation of the non-constant-modulus ($m_4 = 2 > 1$),
genuinely complex, superlinear quadratic regime ($k(n)/n \to \infty$, $k(n)/n^2 \to 1$) with
strictly decreasing injective Carleman weights (`decreasingWeightSeq`). -/
theorem exists_jointModel_nonUnitModulus_superlinear (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ (∃ ω : Ω, (ξ ω).im ≠ 0) ∧
      1 < absMoment ξ P 4 ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ (∀ q : ℕ, 1 ≤ q → mTau q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q) ∧
      IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ (2 : ℝ)) Filter.atTop (nhds 1) := by
  obtain ⟨Ω, hM, P, hP, ξ, y, τ, mTau, hξ, hmix, him, hm4, hy, hinj, hτ, hcarl, hreg, hkn⟩ :=
    exists_jointModel_of_superlinear_growth (isAsymptoticTensorRegime_quadFoldSeq cNat)
      tendsto_quadFoldSeq_div
  exact ⟨Ω, hM, P, hP, ξ, quadFoldSeq, quadSampleSeq cNat, y, τ, mTau, hξ, hmix, him, hm4, hy,
    hinj, hτ, hcarl, hreg, hkn, tendsto_quadFoldSeq_div_rpow_two⟩

/-- Simultaneous intended-domain inhabitation of the non-constant-modulus ($m_4 > 1$) linear regime
($k(n)/n \to 1$, $k(n)/n = O(1)$) with strictly decreasing injective Carleman weights. -/
theorem exists_jointModel_nonUnitModulus_linear_injectiveWeights (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ (∃ ω : Ω, (ξ ω).im ≠ 0) ∧
      1 < absMoment ξ P 4 ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 1) := by
  let P₀ : Measure (Fin 8) := uniformFinMeasure 8
  obtain ⟨x₀, hx₀⟩ := exists_im_ne_zero_eightPointEntry
  refine ⟨JointTensorSampleSpace (Fin 8) linFoldSeq (linSampleSeq cNat), inferInstance,
    jointTensorMeasure P₀ linFoldSeq (linSampleSeq cNat), inferInstance,
    jointBaseEntry eightPointEntry linFoldSeq (linSampleSeq cNat), linFoldSeq, linSampleSeq cNat,
    jointBaseCopyFamily eightPointEntry linFoldSeq (linSampleSeq cNat),
    decreasingWeightSeq, fun _ ↦ 1,
    isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_eightPointEntry _ _,
    isUnitDiffMixedMomentZero_jointBaseEntry P₀ measurable_eightPointEntry
      isUnitDiffMixedMomentZero_eightPointEntry _ _,
    ⟨fun _ ↦ x₀, hx₀⟩,
    lt_of_lt_of_eq one_lt_absMoment_eightPointEntry_four
      (absMoment_jointBaseEntry P₀ measurable_eightPointEntry _ _ 4).symm,
    isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_eightPointEntry _ _,
    injective_decreasingWeightSeq, isConvergentWeightSeq_decreasingWeightSeq,
    isAsymptoticTensorRegime_linFoldSeq cNat, isBigO_linFoldSeq_div, tendsto_linFoldSeq_div⟩

/-- Simultaneous intended-domain inhabitation of the non-constant-modulus ($m_4 > 1$) linear regime
($k(n)/n \to 1$, $k(n)/n = O(1)$) with non-constant Carleman weights. -/
theorem exists_jointModel_nonUnitModulus_linear (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ 1 < absMoment ξ P 4 ∧
      (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ IsConvergentWeightSeq τ mTau ∧
      IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 1) := by
  obtain ⟨Ω, hM, P, hP, ξ, k, m, y, τ, mTau, hξ, hmix, _, hm4, hy, _, hτ, hreg, hO, hlim⟩ :=
    exists_jointModel_nonUnitModulus_linear_injectiveWeights cNat
  exact ⟨Ω, hM, P, hP, ξ, k, m, y, τ, mTau, hξ, hmix, hm4, hy, hτ, hreg, hO, hlim⟩

/-- Simultaneous intended-domain inhabitation of the non-constant-modulus ($m_4 > 1$) sublinear
regime ($k(n)/n \to 0$) with strictly decreasing injective Carleman weights. -/
theorem exists_jointModel_nonUnitModulus_sublinear_injectiveWeights (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ (∃ ω : Ω, (ξ ω).im ≠ 0) ∧
      1 < absMoment ξ P 4 ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ (∀ q : ℕ, 1 ≤ q → mTau q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q) ∧
      IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0) := by
  let P₀ : Measure (Fin 8) := uniformFinMeasure 8
  obtain ⟨x₀, hx₀⟩ := exists_im_ne_zero_eightPointEntry
  refine ⟨JointTensorSampleSpace (Fin 8) sublinFoldSeq (sublinSampleSeq cNat), inferInstance,
    jointTensorMeasure P₀ sublinFoldSeq (sublinSampleSeq cNat), inferInstance,
    jointBaseEntry eightPointEntry sublinFoldSeq (sublinSampleSeq cNat), sublinFoldSeq,
    sublinSampleSeq cNat, jointBaseCopyFamily eightPointEntry sublinFoldSeq (sublinSampleSeq cNat),
    decreasingWeightSeq, fun _ ↦ 1,
    isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_eightPointEntry _ _,
    isUnitDiffMixedMomentZero_jointBaseEntry P₀ measurable_eightPointEntry
      isUnitDiffMixedMomentZero_eightPointEntry _ _,
    ⟨fun _ ↦ x₀, hx₀⟩,
    lt_of_lt_of_eq one_lt_absMoment_eightPointEntry_four
      (absMoment_jointBaseEntry P₀ measurable_eightPointEntry _ _ 4).symm,
    isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_eightPointEntry _ _,
    injective_decreasingWeightSeq, isConvergentWeightSeq_decreasingWeightSeq,
    decreasingWeightMoment_le_pow, isAsymptoticTensorRegime_sublinFoldSeq cNat,
    tendsto_sublinFoldSeq_div⟩

/-- Simultaneous intended-domain inhabitation of the non-constant-modulus ($m_4 > 1$) sublinear
regime ($k(n)/n \to 0$) with non-constant Carleman weights. -/
theorem exists_jointModel_nonUnitModulus_sublinear (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ 1 < absMoment ξ P 4 ∧
      (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ IsConvergentWeightSeq τ mTau ∧
      (∀ q : ℕ, 1 ≤ q → mTau q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q) ∧
      IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0) := by
  obtain ⟨Ω, hM, P, hP, ξ, k, m, y, τ, mTau, hξ, hmix, _, hm4, hy, _, hτ, hcarl, hreg, hlim⟩ :=
    exists_jointModel_nonUnitModulus_sublinear_injectiveWeights cNat
  exact ⟨Ω, hM, P, hP, ξ, k, m, y, τ, mTau, hξ, hmix, hm4, hy, hτ, hcarl, hreg, hlim⟩

/-- Concrete non-degenerate intended-domain joint-hypothesis witness simultaneously inhabiting all
hypotheses of the main asymptotic moment theorem, the main variance bound, and the quantitative
relative-error moment theorem, with an injective weight sequence (`decreasingWeightSeq`) and the
genuinely complex non-unit-modulus base law `eightPointEntry` ($m_4 = 2 > 1$, unit second moment,
positive variance of $\|\xi\|^2$, and distinct entry moduli). -/
theorem exists_jointModel_mainTheorems (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧
      IsAsymptoticTensorRegime k m (cNat : ℝ) ∧ IsConvergentWeightSeq τ mTau ∧
      (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      (∃ ω : Ω, (ξ ω).im ≠ 0) ∧ (∃ ω₁ ω₂ : Ω, ‖ξ ω₁‖ ≠ ‖ξ ω₂‖) ∧
      1 < absMoment ξ P 4 ∧ 0 < ∫ ω, (‖ξ ω‖ ^ 2 - 1) ^ 2 ∂P ∧
      (∀ q : ℕ, 1 ≤ q → mTau q ≤ (2 : ℝ) ^ q * (q : ℝ) ^ q) := by
  let P₀ : Measure (Fin 8) := uniformFinMeasure 8
  obtain ⟨x₀, hx₀⟩ := exists_im_ne_zero_eightPointEntry
  obtain ⟨x₁, x₂, hx₁₂⟩ := exists_norm_ne_eightPointEntry
  have hvar : ∫ ω, (‖jointBaseEntry eightPointEntry quadFoldSeq (quadSampleSeq cNat) ω‖ ^ 2 - 1) ^ 2
      ∂jointTensorMeasure P₀ quadFoldSeq (quadSampleSeq cNat) = 1 := by
    have hid := ((identDistrib_jointBaseEntry P₀ measurable_eightPointEntry quadFoldSeq
      (quadSampleSeq cNat)).comp (u := fun z : ℂ ↦ (‖z‖ ^ 2 - 1) ^ 2) (by fun_prop)).integral_eq
    exact hid.trans integral_norm_sq_sub_one_sq_eightPointEntry
  refine ⟨JointTensorSampleSpace (Fin 8) quadFoldSeq (quadSampleSeq cNat), inferInstance,
    jointTensorMeasure P₀ quadFoldSeq (quadSampleSeq cNat), inferInstance,
    jointBaseEntry eightPointEntry quadFoldSeq (quadSampleSeq cNat), quadFoldSeq,
    quadSampleSeq cNat, jointBaseCopyFamily eightPointEntry quadFoldSeq (quadSampleSeq cNat),
    decreasingWeightSeq, fun _ ↦ 1,
    isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_eightPointEntry _ _,
    isUnitDiffMixedMomentZero_jointBaseEntry P₀ measurable_eightPointEntry
      isUnitDiffMixedMomentZero_eightPointEntry _ _,
    isAsymptoticTensorRegime_quadFoldSeq cNat, isConvergentWeightSeq_decreasingWeightSeq,
    isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_eightPointEntry _ _,
    injective_decreasingWeightSeq, ⟨fun _ ↦ x₀, hx₀⟩, ⟨fun _ ↦ x₁, fun _ ↦ x₂, hx₁₂⟩,
    lt_of_lt_of_eq one_lt_absMoment_eightPointEntry_four
      (absMoment_jointBaseEntry P₀ measurable_eightPointEntry _ _ 4).symm,
    by rw [hvar]; exact zero_lt_one, decreasingWeightMoment_le_pow⟩

end JointInhabitation

end Papers.arxiv_2610_33687
