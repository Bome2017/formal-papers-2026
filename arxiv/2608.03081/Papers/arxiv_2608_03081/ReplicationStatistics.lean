module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Keslin,
   "A Proof of the Convergence a Lipschitz Upper Confidence Bound",
   arXiv:2608.03081 (V2.tex), https://arxiv.org/abs/2608.03081.
   Original paper copyright (c) 2026 Gregory Keslin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.HalfStudentT.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Gaussian Replications, Cochran's Factorization, and Half-Student-$t$ Pivot

Single-covariate Gaussian replication model, Markov kernel and joint design-replication law,
replication sample statistics, Cochran factorization, and exact Half-Student-$t$ pivot law from
Gregory Keslin, *"A Proof of the Convergence a Lipschitz Upper Confidence Bound"*
(`arXiv:2608.03081`, `V2.tex`).

## Main declarations

- **Replication sample statistics & discrepancy**:
  `Papers.arxiv_2608_03081.repSampleMean`, `Papers.arxiv_2608_03081.repSampleVar`,
  `Papers.arxiv_2608_03081.repSampleStd`, `Papers.arxiv_2608_03081.singleTermDiscrepancy`,
  and the Lipschitz estimate `Papers.arxiv_2608_03081.abs_singleTermDiscrepancy_sub_le`.
- **Gaussian replication measure, Markov kernel, and joint law**:
  `Papers.arxiv_2608_03081.gaussianRepMeasure`, `Papers.arxiv_2608_03081.gaussianRepKernel`,
  `Papers.arxiv_2608_03081.designRepLaw`, together with
  `Papers.arxiv_2608_03081.measurable_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.integrable_designRepLaw_iff`,
  `Papers.arxiv_2608_03081.integral_designRepLaw`, and
  `Papers.arxiv_2608_03081.measureReal_designRepLaw`.
- **Cochran factorization & Half-Student-$t$ pivot**:
  `Papers.arxiv_2608_03081.hasLaw_repSampleMean_chiSq_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.hasLaw_repSampleMean_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.hasLaw_chiSq_repSampleVar_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.hasLaw_chi_repSampleStd_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.indepFun_repSampleMean_repSampleStd_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.ae_pos_repSampleStd_gaussianRepMeasure`, and
  `Papers.arxiv_2608_03081.hasLaw_singleTermDiscrepancy_true_gaussianRepMeasure`.

## Source correspondence

Corresponds to `V2.tex`:
- Lines 84, 92--94, 114, 127, 137 (Assumptions 1 & 6, single-term $d^1$ summand):
  `repSampleMean`, `repSampleVar`, `repSampleStd`, `singleTermDiscrepancy`,
  `gaussianRepMeasure`, `gaussianRepKernel`, `designRepLaw`.
- Line 98 (exact Half-Student-$t$ law at $\phi = \mu$):
  `hasLaw_singleTermDiscrepancy_true_gaussianRepMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_03081

section ReplicationStatistics

/-- Empirical sample mean of the first `m` replications `y 0, ..., y (m - 1)`. -/
def repSampleMean (m : ℕ) (y : ℕ → ℝ) : ℝ :=
  sampleMean (fun j : Fin m ↦ y j)

/-- Unfolding lemma for `repSampleMean`. -/
lemma repSampleMean_def (m : ℕ) :
    repSampleMean m = fun y : ℕ → ℝ ↦ sampleMean (fun j : Fin m ↦ y j) := rfl

/-- Pointwise evaluation of `repSampleMean`. -/
@[simp, grind =]
lemma repSampleMean_apply (m : ℕ) (y : ℕ → ℝ) :
    repSampleMean m y = sampleMean (fun j : Fin m ↦ y j) := rfl

/-- Measurability of `repSampleMean`. -/
@[fun_prop]
lemma measurable_repSampleMean (m : ℕ) : Measurable (repSampleMean m) := by
  rw [repSampleMean_def]
  have hmean : Measurable (sampleMean : (Fin m → ℝ) → ℝ) := by
    rw [sampleMean_def]
    fun_prop
  exact hmean.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ))

/-- Unbiased empirical sample variance of the first `m` replications `y 0, ..., y (m - 1)`. -/
def repSampleVar (m : ℕ) (y : ℕ → ℝ) : ℝ :=
  sampleSumSqDev (fun j : Fin m ↦ y j) / ((m : ℝ) - 1)

/-- Unfolding lemma for `repSampleVar`. -/
lemma repSampleVar_def (m : ℕ) :
    repSampleVar m = fun y : ℕ → ℝ ↦ sampleSumSqDev (fun j : Fin m ↦ y j) / ((m : ℝ) - 1) :=
  rfl

/-- Pointwise evaluation of `repSampleVar`. -/
@[simp, grind =]
lemma repSampleVar_apply (m : ℕ) (y : ℕ → ℝ) :
    repSampleVar m y = sampleSumSqDev (fun j : Fin m ↦ y j) / ((m : ℝ) - 1) := rfl

/-- Nonnegativity of `repSampleVar` when `1 < m`. -/
lemma repSampleVar_nonneg {m : ℕ} (hm : 1 < m) (y : ℕ → ℝ) : 0 ≤ repSampleVar m y := by
  rw [repSampleVar_apply]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  exact div_nonneg (sampleSumSqDev_nonneg _) hm1.le

/-- Measurability of `repSampleVar`. -/
@[fun_prop]
lemma measurable_repSampleVar (m : ℕ) : Measurable (repSampleVar m) := by
  rw [repSampleVar_def]
  exact ((measurable_sampleSumSqDev (ι := Fin m)).comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ))).div_const _

/-- Empirical sample standard deviation of the first `m` replications `y 0, ..., y (m - 1)`. -/
def repSampleStd (m : ℕ) (y : ℕ → ℝ) : ℝ :=
  √(repSampleVar m y)

/-- Unfolding lemma for `repSampleStd`. -/
lemma repSampleStd_def (m : ℕ) :
    repSampleStd m = fun y : ℕ → ℝ ↦ √(repSampleVar m y) := rfl

/-- Pointwise evaluation of `repSampleStd`. -/
@[simp, grind =]
lemma repSampleStd_apply (m : ℕ) (y : ℕ → ℝ) :
    repSampleStd m y = √(repSampleVar m y) := rfl

/-- Nonnegativity of `repSampleStd`. -/
lemma repSampleStd_nonneg (m : ℕ) (y : ℕ → ℝ) : 0 ≤ repSampleStd m y :=
  Real.sqrt_nonneg _

/-- Squaring `repSampleStd` recovers `repSampleVar` for `1 < m`. -/
lemma sq_repSampleStd {m : ℕ} (hm : 1 < m) (y : ℕ → ℝ) :
    repSampleStd m y ^ 2 = repSampleVar m y := by
  rw [repSampleStd_apply, Real.sq_sqrt (repSampleVar_nonneg hm y)]

/-- Measurability of `repSampleStd`. -/
@[fun_prop]
lemma measurable_repSampleStd (m : ℕ) : Measurable (repSampleStd m) := by
  rw [repSampleStd_def]
  exact (measurable_repSampleVar m).sqrt

/-- Single-covariate studentized discrepancy
`√m * |repSampleMean m y - val| / repSampleStd m y`. -/
def singleTermDiscrepancy (m : ℕ) (val : ℝ) (y : ℕ → ℝ) : ℝ :=
  √(m : ℝ) * |repSampleMean m y - val| / repSampleStd m y

/-- Unfolding lemma for `singleTermDiscrepancy`. -/
lemma singleTermDiscrepancy_def (m : ℕ) (val : ℝ) :
    singleTermDiscrepancy m val =
      fun y : ℕ → ℝ ↦ √(m : ℝ) * |repSampleMean m y - val| / repSampleStd m y := rfl

/-- Pointwise evaluation of `singleTermDiscrepancy`. -/
@[simp, grind =]
lemma singleTermDiscrepancy_apply (m : ℕ) (val : ℝ) (y : ℕ → ℝ) :
    singleTermDiscrepancy m val y = √(m : ℝ) * |repSampleMean m y - val| / repSampleStd m y := rfl

/-- Nonnegativity of `singleTermDiscrepancy`. -/
lemma singleTermDiscrepancy_nonneg (m : ℕ) (val : ℝ) (y : ℕ → ℝ) :
    0 ≤ singleTermDiscrepancy m val y := by
  rw [singleTermDiscrepancy_apply]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (repSampleStd_nonneg m y)

/-- Joint measurability of `singleTermDiscrepancy` in `(val, y)`. -/
@[fun_prop]
lemma measurable_uncurry_singleTermDiscrepancy (m : ℕ) :
    Measurable (fun p : ℝ × (ℕ → ℝ) ↦ singleTermDiscrepancy m p.1 p.2) := by
  have h : (fun p : ℝ × (ℕ → ℝ) ↦ singleTermDiscrepancy m p.1 p.2) =
      fun p ↦ √(m : ℝ) * |repSampleMean m p.2 - p.1| / repSampleStd m p.2 := by
    funext p
    exact singleTermDiscrepancy_apply m p.1 p.2
  rw [h]
  exact (measurable_const.mul (continuous_abs.measurable.comp
    (((measurable_repSampleMean m).comp measurable_snd).sub measurable_fst))).div
    ((measurable_repSampleStd m).comp measurable_snd)

/-- Measurability of `singleTermDiscrepancy m val` in `y`. -/
@[fun_prop]
lemma measurable_singleTermDiscrepancy (m : ℕ) (val : ℝ) :
    Measurable (singleTermDiscrepancy m val) := by
  rw [singleTermDiscrepancy_def]
  exact (measurable_const.mul (continuous_abs.measurable.comp
    ((measurable_repSampleMean m).sub_const val))).div (measurable_repSampleStd m)

/-- Lipschitz continuity of `singleTermDiscrepancy` in `val` for fixed replications `y`. -/
theorem abs_singleTermDiscrepancy_sub_le (m : ℕ) (v₁ v₂ : ℝ) (y : ℕ → ℝ) :
    |singleTermDiscrepancy m v₁ y - singleTermDiscrepancy m v₂ y| ≤
      |v₁ - v₂| * (√(m : ℝ) / repSampleStd m y) := by
  rw [singleTermDiscrepancy_apply, singleTermDiscrepancy_apply]
  have hfac :
      √(m : ℝ) * |repSampleMean m y - v₁| / repSampleStd m y -
        √(m : ℝ) * |repSampleMean m y - v₂| / repSampleStd m y =
        (√(m : ℝ) / repSampleStd m y) *
          (|repSampleMean m y - v₁| - |repSampleMean m y - v₂|) := by
    ring
  rw [hfac, abs_mul,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (repSampleStd_nonneg m y)), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.sqrt_nonneg _) (repSampleStd_nonneg m y))
  calc
    |(|repSampleMean m y - v₁| - |repSampleMean m y - v₂|)|
        ≤ |(repSampleMean m y - v₁) - (repSampleMean m y - v₂)| :=
          abs_abs_sub_abs_le_abs_sub _ _
    _ = |-(v₁ - v₂)| := by congr 1; ring
    _ = |v₁ - v₂| := abs_neg _

end ReplicationStatistics

section ReplicationMeasureAndKernel

/-- Infinite i.i.d. Gaussian replication measure `N(μ x, σ(x)²)^{⊗ ℕ}` at covariate `x`. -/
def gaussianRepMeasure {X : Type*} (μ σ : X → ℝ) (x : X) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))

/-- Unfolding lemma for `gaussianRepMeasure`. -/
lemma gaussianRepMeasure_def {X : Type*} (μ σ : X → ℝ) :
    gaussianRepMeasure μ σ = fun x : X ↦
      Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x))) :=
  rfl

/-- Pointwise evaluation of `gaussianRepMeasure`. -/
@[simp, grind =]
lemma gaussianRepMeasure_apply {X : Type*} (μ σ : X → ℝ) (x : X) :
    gaussianRepMeasure μ σ x =
      Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x))) :=
  rfl

/-- `gaussianRepMeasure μ σ x` is a probability measure. -/
instance isProbabilityMeasure_gaussianRepMeasure {X : Type*} (μ σ : X → ℝ) (x : X) :
    IsProbabilityMeasure (gaussianRepMeasure μ σ x) := by
  let _ := fun _ : ℕ ↦
    instIsProbabilityMeasureGaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))
  rw [gaussianRepMeasure_apply]; infer_instance

/-- Under `gaussianRepMeasure μ σ x`, each replication coordinate `y j` has law
`N(μ x, σ(x)²)`. -/
theorem hasLaw_eval_gaussianRepMeasure {X : Type*} (μ σ : X → ℝ) (x : X) (j : ℕ) :
    HasLaw (fun y : ℕ → ℝ ↦ y j) (gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x))))
      (gaussianRepMeasure μ σ x) where
  aemeasurable := (measurable_pi_apply j).aemeasurable
  map_eq := by
    let _ := fun _ : ℕ ↦
      instIsProbabilityMeasureGaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))
    rw [gaussianRepMeasure_apply, Measure.infinitePi_map_eval]

/-- Under `gaussianRepMeasure μ σ x`, the replication coordinates are mutually independent. -/
theorem iIndepFun_eval_gaussianRepMeasure {X : Type*} (μ σ : X → ℝ) (x : X) :
    iIndepFun (fun (j : ℕ) (y : ℕ → ℝ) ↦ y j) (gaussianRepMeasure μ σ x) := by
  let _ := fun _ : ℕ ↦
    instIsProbabilityMeasureGaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))
  rw [gaussianRepMeasure_apply]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (z : ℝ) ↦ z) (fun _ ↦ measurable_id)

/-- Under `gaussianRepMeasure μ σ x`, the prefix projection onto `Fin m` has product Gaussian law
`Measure.pi fun _ : Fin m ↦ gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))`. -/
theorem hasLaw_prefix_gaussianRepMeasure {X : Type*} (μ σ : X → ℝ) (x : X) (m : ℕ) :
    HasLaw (fun (y : ℕ → ℝ) (j : Fin m) ↦ y j)
      (Measure.pi fun _ : Fin m ↦ gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x))))
      (gaussianRepMeasure μ σ x) where
  aemeasurable := (show Measurable fun (y : ℕ → ℝ) (j : Fin m) ↦ y (j : ℕ) from
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)).aemeasurable
  map_eq := by
    let _ := fun _ : ℕ ↦
      instIsProbabilityMeasureGaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))
    let _ := fun _ : Fin m ↦
      instIsProbabilityMeasureGaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))
    rw [gaussianRepMeasure_apply, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]

/-- Giry measurability of `gaussianRepMeasure μ σ` when `μ` and `σ` are measurable. -/
@[fun_prop]
theorem measurable_gaussianRepMeasure {X : Type*} [MeasurableSpace X] {μ σ : X → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) :
    Measurable (gaussianRepMeasure μ σ) := by
  rw [gaussianRepMeasure_def]
  have hprob : ∀ x : X, IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦
      gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))) := fun x ↦ by
    let _ := fun _ : ℕ ↦
      instIsProbabilityMeasureGaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))
    infer_instance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [mem_univ_pi, Set.mem_ofPred_eq] at ht
  have hlaw : Measurable fun x : X ↦
      gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x))) :=
    measurable_gaussianReal.comp (hμ.prodMk ((hσ.pow_const 2).subtype_mk))
  have heq : (fun x : X ↦ (Measure.infinitePi fun _ : ℕ ↦
        gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))) (Set.pi (↑s) t)) =
      fun x ↦ ∏ j ∈ s, gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x))) (t j) := by
    funext x
    let _ := fun _ : ℕ ↦
      instIsProbabilityMeasureGaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))
    exact Measure.infinitePi_pi _ fun j _ ↦ ht j
  rw [heq]
  exact Finset.measurable_prod s fun j _ ↦ (Measure.measurable_coe (ht j)).comp hlaw

/-- Markov kernel assigning `gaussianRepMeasure μ σ x` to each `x : X` when `μ` and `σ` are
measurable (and totalized to `Kernel.const X (Measure.dirac 0)` otherwise). -/
def gaussianRepKernel {X : Type*} [MeasurableSpace X] (μ σ : X → ℝ) :
    Kernel X (ℕ → ℝ) := by
  classical
  exact if h : Measurable μ ∧ Measurable σ then
    ⟨gaussianRepMeasure μ σ, measurable_gaussianRepMeasure h.1 h.2⟩
  else Kernel.const X (Measure.dirac 0)

/-- Unfolding lemma for `gaussianRepKernel`. -/
lemma gaussianRepKernel_def {X : Type*} [MeasurableSpace X] (μ σ : X → ℝ) :
    gaussianRepKernel μ σ =
      by classical exact if h : Measurable μ ∧ Measurable σ then
        ⟨gaussianRepMeasure μ σ, measurable_gaussianRepMeasure h.1 h.2⟩
      else Kernel.const X (Measure.dirac 0) := rfl

/-- Evaluation of `gaussianRepKernel` for measurable `μ` and `σ`. -/
@[simp, grind =]
theorem gaussianRepKernel_apply_of_measurable {X : Type*} [MeasurableSpace X] {μ σ : X → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) (x : X) :
    gaussianRepKernel μ σ x = gaussianRepMeasure μ σ x := by
  rw [gaussianRepKernel_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hμ, hσ⟩ h

/-- `gaussianRepKernel` is a Markov kernel for all `μ, σ : X → ℝ`. -/
instance isMarkovKernel_gaussianRepKernel {X : Type*} [MeasurableSpace X] (μ σ : X → ℝ) :
    IsMarkovKernel (gaussianRepKernel μ σ) := by
  classical
  rw [gaussianRepKernel_def]
  split_ifs with h
  · exact ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianRepMeasure μ σ x))⟩
  · infer_instance

/-- Joint design-replication law `π ⊗ₘ gaussianRepKernel μ σ` on `X × (ℕ → ℝ)`. -/
def designRepLaw {X : Type*} [MeasurableSpace X] (π : Measure X) (μ σ : X → ℝ) :
    Measure (X × (ℕ → ℝ)) :=
  π ⊗ₘ gaussianRepKernel μ σ

/-- Unfolding lemma for `designRepLaw`. -/
lemma designRepLaw_def {X : Type*} [MeasurableSpace X] (π : Measure X) (μ σ : X → ℝ) :
    designRepLaw π μ σ = π ⊗ₘ gaussianRepKernel μ σ := rfl

/-- `designRepLaw π μ σ` is a probability measure whenever `π` is. -/
instance isProbabilityMeasure_designRepLaw {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π] (μ σ : X → ℝ) :
    IsProbabilityMeasure (designRepLaw π μ σ) := by
  refine ⟨?_⟩
  rw [designRepLaw_def, Measure.compProd_apply_univ, measure_univ]

/-- The first marginal of `designRepLaw π μ σ` is the design measure `π`. -/
@[simp]
theorem fst_designRepLaw {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (μ σ : X → ℝ) :
    (designRepLaw π μ σ).fst = π := by
  rw [designRepLaw_def, Measure.fst_compProd]

/-- Integrability criterion on `designRepLaw π μ σ` by disintegration. -/
theorem integrable_designRepLaw_iff {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {π : Measure X} [SFinite π] {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ)
    {f : X × (ℕ → ℝ) → E} (hf : AEStronglyMeasurable f (designRepLaw π μ σ)) :
    Integrable f (designRepLaw π μ σ) ↔
      (∀ᵐ x ∂π, Integrable (fun y ↦ f (x, y)) (gaussianRepMeasure μ σ x)) ∧
        Integrable (fun x ↦ ∫ y, ‖f (x, y)‖ ∂gaussianRepMeasure μ σ x) π := by
  rw [designRepLaw_def] at hf ⊢
  simpa only [gaussianRepKernel_apply_of_measurable hμ hσ] using
    Measure.integrable_compProd_iff hf

/-- Disintegration formula for Bochner integrals against `designRepLaw π μ σ`. -/
theorem integral_designRepLaw {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {π : Measure X} [SFinite π] {μ σ : X → ℝ} (hμ : Measurable μ)
    (hσ : Measurable σ) {f : X × (ℕ → ℝ) → E} (hf : Integrable f (designRepLaw π μ σ)) :
    ∫ p, f p ∂designRepLaw π μ σ =
      ∫ x, (∫ y, f (x, y) ∂gaussianRepMeasure μ σ x) ∂π := by
  rw [designRepLaw_def] at hf ⊢
  simpa only [gaussianRepKernel_apply_of_measurable hμ hσ] using
    Measure.integral_compProd hf

/-- Measure of a measurable set under `designRepLaw π μ σ` by conditioning on the design covariate.
-/
theorem designRepLaw_apply {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ)
    {s : Set (X × (ℕ → ℝ))} (hs : MeasurableSet s) :
    designRepLaw π μ σ s = ∫⁻ x, gaussianRepMeasure μ σ x (Prod.mk x ⁻¹' s) ∂π := by
  rw [designRepLaw_def, Measure.compProd_apply hs]
  simp only [gaussianRepKernel_apply_of_measurable hμ hσ]

/-- Real-valued probability under `designRepLaw π μ σ` as an expectation of conditional
probabilities over the design measure `π`. -/
theorem measureReal_designRepLaw {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π] {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ)
    {s : Set (X × (ℕ → ℝ))} (hs : MeasurableSet s) :
    (designRepLaw π μ σ).real s =
      ∫ x, (gaussianRepMeasure μ σ x).real (Prod.mk x ⁻¹' s) ∂π := by
  have hint : Integrable (s.indicator (1 : X × (ℕ → ℝ) → ℝ)) (designRepLaw π μ σ) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hdis := integral_designRepLaw hμ hσ hint
  rw [← integral_indicator_one hs, hdis]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  dsimp only
  have heq : (fun y : ℕ → ℝ ↦ s.indicator (1 : X × (ℕ → ℝ) → ℝ) (x, y)) =
      (Prod.mk x ⁻¹' s).indicator 1 := by
    ext y
    by_cases hy : (x, y) ∈ s
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mem_preimage.2 hy),
        Pi.one_apply]
    · simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem (Set.mem_preimage.not.2 hy)]
  rw [heq, integral_indicator_one hsx]

end ReplicationMeasureAndKernel

section CochranAndPivot

variable {X : Type*} {μ σ : X → ℝ} {x : X}

/-- **Cochran's factorization under `gaussianRepMeasure μ σ x`**: for `1 < m` and `0 < σ x`,
`(repSampleMean m y, ((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2)` has joint product law
`N(μ x, σ(x)² / m) ⊗ χ²_{m - 1}`. -/
theorem hasLaw_repSampleMean_chiSq_gaussianRepMeasure {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x) :
    HasLaw (fun y ↦ (repSampleMean m y, ((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2))
      ((gaussianReal (μ x) (NNReal.mk (σ x ^ 2 / m) (by positivity))).prod
        (chiSquaredMeasure ((m : ℝ) - 1)))
      (gaussianRepMeasure μ σ x) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  have hmean : Measurable (sampleMean : (Fin m → ℝ) → ℝ) := by
    rw [sampleMean_def]
    fun_prop
  have hpi := hasLaw_prefix_gaussianRepMeasure μ σ x m
  have hmap : HasLaw (fun z : Fin m → ℝ ↦ (sampleMean z, sampleSumSqDev z / σ x ^ 2))
      ((gaussianReal (μ x) (NNReal.mk (σ x ^ 2 / m) (by positivity))).prod
        (chiSquaredMeasure ((m : ℝ) - 1)))
      (Measure.pi fun _ : Fin m ↦ gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))) :=
    ⟨by fun_prop, map_sampleMean_sampleSumSqDev_pi_gaussianReal_fin hm0 (μ x) hσ⟩
  refine (hmap.fun_comp hpi).congr (.of_forall fun y ↦ ?_)
  simp only [repSampleMean_apply, repSampleVar_apply]
  congr 1
  rw [mul_div_cancel₀ _ hm1]

/-- Marginal normal law `N(μ x, σ(x)² / m)` of `repSampleMean m` under `gaussianRepMeasure μ σ x`
for `0 < m` and `0 < σ x`. -/
theorem hasLaw_repSampleMean_gaussianRepMeasure {m : ℕ} (hm : 0 < m) (hσ : 0 < σ x) :
    HasLaw (repSampleMean m) (gaussianReal (μ x) (NNReal.mk (σ x ^ 2 / m) (by positivity)))
      (gaussianRepMeasure μ σ x) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpi := hasLaw_prefix_gaussianRepMeasure μ σ x m
  have hmean : HasLaw (sampleMean : (Fin m → ℝ) → ℝ)
      (gaussianReal (μ x) (NNReal.mk (σ x ^ 2 / m) (by positivity)))
      (Measure.pi fun _ : Fin m ↦ gaussianReal (μ x) (NNReal.mk (σ x ^ 2) (sq_nonneg (σ x)))) := by
    convert hasLaw_sampleMean_pi_gaussianReal (ι := Fin m) (μ x) hσ
    · simp only [Fintype.card_fin]; rfl
    · ext; rfl
  exact hmean.fun_comp hpi

/-- Standardized sample mean `(√m / σ x) * (repSampleMean m y - μ x)` has law `N(0, 1)` under
`gaussianRepMeasure μ σ x`. -/
theorem hasLaw_std_repSampleMean_gaussianRepMeasure {m : ℕ} (hm : 0 < m) (hσ : 0 < σ x) :
    HasLaw (fun y ↦ (√(m : ℝ) / σ x) * (repSampleMean m y - μ x)) (gaussianReal 0 1)
      (gaussianRepMeasure μ σ x) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmean := gaussianReal_sub_const
    (hasLaw_repSampleMean_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ) (μ x)
  have hZ0 := gaussianReal_const_mul hmean (√(m : ℝ) / σ x)
  have hμ0 : √(m : ℝ) / σ x * (μ x - μ x) = 0 := by ring
  have hv1 : NNReal.mk ((√(m : ℝ) / σ x) ^ 2) (sq_nonneg _) *
      NNReal.mk (σ x ^ 2 / m) (by positivity) = 1 := by
    apply NNReal.coe_injective
    change (√(m : ℝ) / σ x) ^ 2 * (σ x ^ 2 / (m : ℝ)) = 1
    rw [div_pow, Real.sq_sqrt hmR.le]
    field_simp [hmR.ne', hσ.ne']
  simpa only [hμ0, hv1] using hZ0

/-- Marginal chi-squared law `χ²_{m - 1}` of `((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2` under
`gaussianRepMeasure μ σ x` for `1 < m` and `0 < σ x`. -/
theorem hasLaw_chiSq_repSampleVar_gaussianRepMeasure {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x) :
    HasLaw (fun y ↦ ((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2)
      (chiSquaredMeasure ((m : ℝ) - 1)) (gaussianRepMeasure μ σ x) := by
  have _ : IsProbabilityMeasure (gaussianReal (μ x) (NNReal.mk (σ x ^ 2 / m) (by positivity))) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hm1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm.le)
  have _ : IsProbabilityMeasure (chiSquaredMeasure ((m : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hm1
  exact measurePreserving_snd.hasLaw.fun_comp
    (hasLaw_repSampleMean_chiSq_gaussianRepMeasure hm hσ)

/-- Chi law `chiMeasure ((m : ℝ) - 1) 1` of `√((m : ℝ) - 1) * repSampleStd m y / σ x` under
`gaussianRepMeasure μ σ x` for `1 < m` and `0 < σ x`. -/
theorem hasLaw_chi_repSampleStd_gaussianRepMeasure {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x) :
    HasLaw (fun y ↦ √((m : ℝ) - 1) * repSampleStd m y / σ x)
      (chiMeasure ((m : ℝ) - 1) 1) (gaussianRepMeasure μ σ x) := by
  have hm1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm.le)
  have hchi := hasLaw_chiMeasure_of_hasLaw_chiSquaredMeasure one_pos
    (hasLaw_chiSq_repSampleVar_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ)
  refine hchi.congr (.of_forall fun y ↦ ?_)
  dsimp only
  rw [one_mul, repSampleStd_apply, Real.sqrt_div (mul_nonneg hm1 (repSampleVar_nonneg hm y)),
    Real.sqrt_mul hm1, Real.sqrt_sq hσ.le]

/-- Independence of `repSampleMean m` and `repSampleStd m` under `gaussianRepMeasure μ σ x` for
`1 < m` and `0 < σ x`. -/
theorem indepFun_repSampleMean_repSampleStd_gaussianRepMeasure {m : ℕ} (hm : 1 < m)
    (hσ : 0 < σ x) :
    IndepFun (repSampleMean m) (repSampleStd m) (gaussianRepMeasure μ σ x) := by
  have _ : IsProbabilityMeasure (gaussianReal (μ x) (NNReal.mk (σ x ^ 2 / m) (by positivity))) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hm1 : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  have _ : IsProbabilityMeasure (chiSquaredMeasure ((m : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hm1.le
  have hind := (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_repSampleMean_gaussianRepMeasure (μ := μ) (σ := σ) (x := x)
      (lt_trans zero_lt_one hm) hσ)
    (hasLaw_chiSq_repSampleVar_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ)).2
      (hasLaw_repSampleMean_chiSq_gaussianRepMeasure hm hσ)
  have hstd : (repSampleStd m : (ℕ → ℝ) → ℝ) =
      fun y ↦ √(σ x ^ 2 / ((m : ℝ) - 1) * (((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2)) := by
    funext y
    rw [repSampleStd_apply]
    congr 1
    field_simp [hm1.ne', hσ.ne']
  rw [hstd]
  exact hind.comp measurable_id ((measurable_const_mul _).sqrt)

/-- Almost-everywhere positivity of `repSampleStd m` under `gaussianRepMeasure μ σ x` for
`1 < m` and `0 < σ x`. -/
theorem ae_pos_repSampleStd_gaussianRepMeasure {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x) :
    ∀ᵐ y ∂gaussianRepMeasure μ σ x, 0 < repSampleStd m y := by
  have hm1 : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  have hchi := hasLaw_chi_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ
  have hae : ∀ᵐ y ∂gaussianRepMeasure μ σ x, 0 < √((m : ℝ) - 1) * repSampleStd m y / σ x := by
    rw [ae_iff]
    have hset : {y : ℕ → ℝ | ¬ 0 < √((m : ℝ) - 1) * repSampleStd m y / σ x} =
        (fun y ↦ √((m : ℝ) - 1) * repSampleStd m y / σ x) ⁻¹' Iic 0 := by
      ext y; simp [not_lt]
    rw [hset, ← Measure.map_apply_of_aemeasurable hchi.aemeasurable measurableSet_Iic, hchi.map_eq]
    have hpos := ae_pos_chiMeasure (s := 1) hm1
    rw [ae_iff] at hpos
    simpa only [not_lt, ← Iic_def] using hpos
  filter_upwards [hae] with y hy
  have hnum : 0 < √((m : ℝ) - 1) * repSampleStd m y := (div_pos_iff_of_pos_right hσ).1 hy
  exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.2 hm1)).1 hnum

/-- **Exact Half-Student-$t$ law at the true mean**: for `1 < m` and `0 < σ x`,
`singleTermDiscrepancy m (μ x)` has law `halfStudentTMeasure ((m : ℝ) - 1) 1` under
`gaussianRepMeasure μ σ x`. -/
theorem hasLaw_singleTermDiscrepancy_true_gaussianRepMeasure {m : ℕ} (hm : 1 < m)
    (hσ : 0 < σ x) :
    HasLaw (singleTermDiscrepancy m (μ x)) (halfStudentTMeasure ((m : ℝ) - 1) 1)
      (gaussianRepMeasure μ σ x) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (lt_trans zero_lt_one hm)
  have hm1 : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  let Z : (ℕ → ℝ) → ℝ := fun y ↦ (√(m : ℝ) / σ x) * (repSampleMean m y - μ x)
  let V : (ℕ → ℝ) → ℝ := fun y ↦ ((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2
  have hZ : HasLaw Z (gaussianReal 0 1) (gaussianRepMeasure μ σ x) :=
    hasLaw_std_repSampleMean_gaussianRepMeasure (lt_trans zero_lt_one hm) hσ
  have hV : HasLaw V (chiSquaredMeasure ((m : ℝ) - 1)) (gaussianRepMeasure μ σ x) :=
    hasLaw_chiSq_repSampleVar_gaussianRepMeasure hm hσ
  have hind : IndepFun Z V (gaussianRepMeasure μ σ x) := by
    have hbase := indepFun_repSampleMean_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ)
      (x := x) hm hσ
    have hV_eq : V = fun y ↦ ((m : ℝ) - 1) * (repSampleStd m y) ^ 2 / σ x ^ 2 := by
      funext y
      simp only [V, sq_repSampleStd hm]
    rw [hV_eq]
    exact hbase.comp ((measurable_id.sub_const (μ x)).const_mul (√(m : ℝ) / σ x))
      (((measurable_id.pow_const 2).const_mul _).div_const _)
  have hT := hasLaw_studentT_of_gaussian_chiSquared hm1 hind hZ hV
  have hH := hasLaw_halfStudentTMeasure one_pos hT
  refine hH.congr (.of_forall fun y ↦ ?_)
  dsimp only
  rw [one_mul, singleTermDiscrepancy_apply]
  have hV_eq : V y / ((m : ℝ) - 1) = repSampleVar m y / σ x ^ 2 := by
    dsimp [V]
    field_simp [hm1.ne', hσ.ne']
  have hV_div : √(V y / ((m : ℝ) - 1)) = repSampleStd m y / σ x := by
    rw [hV_eq, repSampleStd_apply, Real.sqrt_div (repSampleVar_nonneg hm y), Real.sqrt_sq hσ.le]
  rw [hV_div, abs_div, abs_of_nonneg (div_nonneg (repSampleStd_nonneg m y) hσ.le)]
  simp only [Z, abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.2 hm0) hσ)]
  field_simp [hσ.ne']

end CochranAndPivot

end Papers.arxiv_2608_03081
