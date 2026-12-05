module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Definitions, Trial Model, Shrinkage Estimators, and Modified Neyman Allocation

Defines the super-population potential-outcomes trial model, difference-in-means estimator,
spectral quantities, Gaussian risk and domination, SURE, candidate shrinkers (Bock, linear
shrinkage, SURE-Min, Dimmery), modified Neyman allocation, and signal-to-noise ratio for
multi-armed experiments with `K` active treatments (`k.succ`) and control (`0`).

## Main declarations

* `Papers.«arxiv-2602.07404».armMean`, `Papers.«arxiv-2602.07404».armVar`,
  `Papers.«arxiv-2602.07404».treatmentEffectVec`, `Papers.«arxiv-2602.07404».armCount`,
  `Papers.«arxiv-2602.07404».observedOutcome`, `Papers.«arxiv-2602.07404».diffInMeans`,
  `Papers.«arxiv-2602.07404».armEffectVar`, `Papers.«arxiv-2602.07404».trialCovMatrix`:
  potential-outcomes model, difference-in-means, and exact unbiasedness/variance/covariance.
* `Papers.«arxiv-2602.07404».tildeP`, `Papers.«arxiv-2602.07404».gaussianRisk`,
  `Papers.«arxiv-2602.07404».Dominates`, `Papers.«arxiv-2602.07404».jacobianMatrix`,
  `Papers.«arxiv-2602.07404».sureEstimate`:
  spectral bounds (via `Matrix.lambdaMax`), effective dimension `tildeP`, Gaussian risk,
  domination, and SURE.
* `Papers.«arxiv-2602.07404».bockEstimator`,
  `Papers.«arxiv-2602.07404».linearShrinkageEstimator`,
  `Papers.«arxiv-2602.07404».sureMinEstimator`,
  `Papers.«arxiv-2602.07404».dimmeryEstimator`: candidate shrinkage estimators.
* `Papers.«arxiv-2602.07404».feasibleAllocSet`, `Papers.«arxiv-2602.07404».neymanScale`,
  `Papers.«arxiv-2602.07404».neymanAlloc`, `Papers.«arxiv-2602.07404».neymanCovMatrix`,
  `Papers.«arxiv-2602.07404».snr`: modified Neyman allocation and signal-to-noise ratio (abbrev
  for `ProbabilityTheory.mahalanobisForm`).

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Section 3.1–3.2 (`revision_v2.tex:214–250`, `eq:samplingModel`): trial model, `diffInMeans`,
  `trialCovMatrix`.
* Section 3.3–3.4 (`revision_v2.tex:260–337`): `Matrix.lambdaMax` bounds, `tildeP`,
  `gaussianRisk`, `Dominates`, `jacobianMatrix`, `sureEstimate`, and candidate shrinkers.
* Section 4.1–4.2 & Appendix F (`revision_v2.tex:359–373, 405, 420, 1379–1384`):
  `feasibleAllocSet`, `neymanScale`, `neymanAlloc`, `neymanCovMatrix`, `snr`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Super-Population Potential Outcomes and Difference-in-Means -/

section TrialModel

/-- Super-population mean potential outcome `E[Y(k)]` for arm `k : Fin (K + 1)`. -/
noncomputable def armMean {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) (k : Fin (K + 1)) : ℝ := ∫ ω, Y k ω ∂P
theorem armMean_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) (k : Fin (K + 1)) : armMean P Y k = ∫ ω, Y k ω ∂P := by rfl

/-- Super-population variance `Var[Y(k)]` of potential outcome for arm `k : Fin (K + 1)`. -/
noncomputable def armVar {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) (k : Fin (K + 1)) : ℝ := Var[Y k; P]
theorem armVar_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) (k : Fin (K + 1)) : armVar P Y k = Var[Y k; P] := by rfl
theorem armVar_nonneg {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) (k : Fin (K + 1)) : 0 ≤ armVar P Y k := variance_nonneg (Y k) P

/-- Vector of super-population average treatment effects `τ_k = E[Y(k)] - E[Y(0)]`. -/
noncomputable def treatmentEffectVec {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k : Fin K ↦ armMean P Y k.succ - armMean P Y 0
theorem treatmentEffectVec_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) : treatmentEffectVec P Y =
      WithLp.toLp 2 fun k : Fin K ↦ armMean P Y k.succ - armMean P Y 0 := by rfl
@[simp] theorem treatmentEffectVec_apply {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin (K + 1) → Ω → ℝ) (k : Fin K) :
    treatmentEffectVec P Y k = armMean P Y k.succ - armMean P Y 0 := by rfl
theorem treatmentEffectVec_apply_eq_integral {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin (K + 1) → Ω → ℝ} {k : Fin K}
    (hk : Integrable (Y k.succ) P) (h0 : Integrable (Y 0) P) :
    treatmentEffectVec P Y k = ∫ ω, (Y k.succ ω - Y 0 ω) ∂P := by
  rw [treatmentEffectVec_apply, armMean_def, armMean_def, (integral_sub hk h0).symm]

/-- Number of trial units assigned to arm `k : Fin (K + 1)` under assignment `W`. -/
def armCount {N K : ℕ} (W : Fin N → Fin (K + 1)) (k : Fin (K + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ W i = k).card
theorem armCount_def {N K : ℕ} (W : Fin N → Fin (K + 1)) (k : Fin (K + 1)) :
    armCount W k = (Finset.univ.filter fun i : Fin N ↦ W i = k).card := by rfl
theorem armCount_cast_eq_sum {N K : ℕ} (W : Fin N → Fin (K + 1)) (k : Fin (K + 1)) :
    (armCount W k : ℝ) = ∑ i : Fin N, if W i = k then (1 : ℝ) else 0 := by
  rw [armCount_def, Finset.card_filter]; simp
theorem sum_armCount {N K : ℕ} (W : Fin N → Fin (K + 1)) :
    ∑ k : Fin (K + 1), armCount W k = N := by
  simp only [armCount_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Observed outcome `Y_i(W_i)` for unit `i` under SUTVA. -/
def observedOutcome {N K : ℕ} {Ω : Type*} (Y_unit : Fin N → Fin (K + 1) → Ω → ℝ)
    (W : Fin N → Fin (K + 1)) (i : Fin N) (ω : Ω) : ℝ := Y_unit i (W i) ω
@[simp] theorem observedOutcome_apply {N K : ℕ} {Ω : Type*}
    (Y_unit : Fin N → Fin (K + 1) → Ω → ℝ) (W : Fin N → Fin (K + 1)) (i : Fin N) (ω : Ω) :
    observedOutcome Y_unit W i ω = Y_unit i (W i) ω := by rfl

/-- Difference-in-means estimator comparing each active arm `k.succ` against control `0`. -/
noncomputable def diffInMeans {N K : ℕ} (W : Fin N → Fin (K + 1)) (Yobs : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k : Fin K ↦
    (∑ i : Fin N, if W i = k.succ then Yobs i else 0) / (armCount W k.succ : ℝ) -
      (∑ i : Fin N, if W i = 0 then Yobs i else 0) / (armCount W 0 : ℝ)
theorem diffInMeans_def {N K : ℕ} (W : Fin N → Fin (K + 1)) (Yobs : Fin N → ℝ) :
    diffInMeans W Yobs = WithLp.toLp 2 fun k : Fin K ↦
      (∑ i : Fin N, if W i = k.succ then Yobs i else 0) / (armCount W k.succ : ℝ) -
        (∑ i : Fin N, if W i = 0 then Yobs i else 0) / (armCount W 0 : ℝ) := by rfl
@[simp] theorem diffInMeans_apply {N K : ℕ} (W : Fin N → Fin (K + 1)) (Yobs : Fin N → ℝ)
    (k : Fin K) : diffInMeans W Yobs k =
      (∑ i : Fin N, if W i = k.succ then Yobs i else 0) / (armCount W k.succ : ℝ) -
        (∑ i : Fin N, if W i = 0 then Yobs i else 0) / (armCount W 0 : ℝ) := by rfl

/-- Exact variance `V_{k+1} / n_{k+1} + V_0 / n_0` of the `k`-th difference-in-means entry. -/
noncomputable def armEffectVar {K : ℕ} (V n : Fin (K + 1) → ℝ) (k : Fin K) : ℝ :=
  V k.succ / n k.succ + V 0 / n 0
theorem armEffectVar_def {K : ℕ} (V n : Fin (K + 1) → ℝ) (k : Fin K) :
    armEffectVar V n k = V k.succ / n k.succ + V 0 / n 0 := by rfl

/-- Exact covariance matrix `S = diag(V_k / n_k) + (V_0 / n_0) 1 1^T` of `diffInMeans`. -/
noncomputable def trialCovMatrix {K : ℕ} (V n : Fin (K + 1) → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun k : Fin K ↦ V k.succ / n k.succ) +
    (V 0 / n 0) • Matrix.of (fun _ _ ↦ (1 : ℝ))
theorem trialCovMatrix_def {K : ℕ} (V n : Fin (K + 1) → ℝ) : trialCovMatrix V n =
    Matrix.diagonal (fun k : Fin K ↦ V k.succ / n k.succ) +
      (V 0 / n 0) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl
@[simp] theorem trialCovMatrix_diag {K : ℕ} (V n : Fin (K + 1) → ℝ) (k : Fin K) :
    trialCovMatrix V n k k = V k.succ / n k.succ + V 0 / n 0 := by simp [trialCovMatrix_def]
theorem trialCovMatrix_offDiag {K : ℕ} (V n : Fin (K + 1) → ℝ) {j k : Fin K} (hjk : j ≠ k) :
    trialCovMatrix V n j k = V 0 / n 0 := by simp [trialCovMatrix_def, hjk]
theorem trialCovMatrix_apply {K : ℕ} (V n : Fin (K + 1) → ℝ) (j k : Fin K) :
    trialCovMatrix V n j k = (if j = k then V k.succ / n k.succ else 0) + V 0 / n 0 := by
  by_cases hjk : j = k <;> simp [hjk, trialCovMatrix_def]
theorem isHermitian_trialCovMatrix {K : ℕ} (V n : Fin (K + 1) → ℝ) :
    (trialCovMatrix V n).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext j k
  by_cases hjk : j = k
  · subst hjk; simp [Matrix.transpose_apply]
  · simp [Matrix.transpose_apply, trialCovMatrix_apply, hjk, Ne.symm hjk]
theorem trialCovMatrix_transpose {K : ℕ} (V n : Fin (K + 1) → ℝ) :
    (trialCovMatrix V n)ᵀ = trialCovMatrix V n := (isHermitian_trialCovMatrix V n).isSymm.eq
theorem trace_trialCovMatrix {K : ℕ} (V n : Fin (K + 1) → ℝ) :
    (trialCovMatrix V n).trace = (K : ℝ) * (V 0 / n 0) + ∑ k : Fin K, V k.succ / n k.succ := by
  simp [Matrix.trace, trialCovMatrix_diag, Finset.sum_add_distrib, add_comm]

private lemma posSemidef_ones {K : ℕ} : (Matrix.of (fun (_ _ : Fin K) ↦ (1 : ℝ))).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin K ↦ (1 : ℝ)) using 1
  ext i j; simp [Matrix.vecMulVec]

/-- `trialCovMatrix V n` is positive semidefinite when `0 ≤ V k` and `0 < n k`. -/
theorem posSemidef_trialCovMatrix {K : ℕ} {V n : Fin (K + 1) → ℝ}
    (hV : ∀ k, 0 ≤ V k) (hn : ∀ k, 0 < n k) : (trialCovMatrix V n).PosSemidef := by
  have hd := Matrix.posSemidef_diagonal_iff.mpr fun k : Fin K ↦
    div_nonneg (hV k.succ) (hn k.succ).le
  simpa only [trialCovMatrix_def] using hd.add (posSemidef_ones.smul (div_nonneg (hV 0) (hn 0).le))

/-- `trialCovMatrix V n` is positive definite when `0 ≤ V 0`, `0 < V k.succ`, and `0 < n k`. -/
theorem posDef_trialCovMatrix {K : ℕ} {V n : Fin (K + 1) → ℝ}
    (hV0 : 0 ≤ V 0) (hVpos : ∀ k : Fin K, 0 < V k.succ) (hn : ∀ k, 0 < n k) :
    (trialCovMatrix V n).PosDef := by
  have hd := Matrix.posDef_diagonal_iff.mpr fun k : Fin K ↦ div_pos (hVpos k) (hn k.succ)
  simpa only [trialCovMatrix_def] using
    hd.add_posSemidef (posSemidef_ones.smul (div_nonneg hV0 (hn 0).le))

private noncomputable def armSampleMean {N K : ℕ} {Ω : Type*}
    (W : Fin N → Fin (K + 1)) (Z : Fin N → Ω → ℝ) (m : Fin (K + 1)) (ω : Ω) : ℝ :=
  (∑ i : Fin N, if W i = m then Z i ω else 0) / (armCount W m : ℝ)

private lemma ident_obs {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {Y : Fin (K + 1) → Ω → ℝ} {W : Fin N → Fin (K + 1)}
    (hident : ∀ i, IdentDistrib (fun ω k ↦ Y_unit i k ω) (fun ω k ↦ Y k ω) P P) (i : Fin N) :
    IdentDistrib (fun ω ↦ observedOutcome Y_unit W i ω) (Y (W i)) P P := by
  simpa [Function.comp_def, observedOutcome] using (hident i).comp (measurable_pi_apply (W i))

private lemma indep_obs {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {W : Fin N → Fin (K + 1)}
    (hindep : iIndepFun (fun i ω k ↦ Y_unit i k ω) P) {i j : Fin N} (hij : i ≠ j) :
    (fun ω ↦ observedOutcome Y_unit W i ω) ⟂ᵢ[P] (fun ω ↦ observedOutcome Y_unit W j ω) := by
  simpa [Function.comp_def, observedOutcome] using
    (hindep.indepFun hij).comp (measurable_pi_apply (W i)) (measurable_pi_apply (W j))

private lemma integrable_armSampleMean {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Fin N → Fin (K + 1)) {Z : Fin N → Ω → ℝ} (hZ : ∀ i, Integrable (Z i) P)
    (m : Fin (K + 1)) : Integrable (armSampleMean W Z m) P := by
  have ht : ∀ i : Fin N, Integrable (fun ω ↦ if W i = m then Z i ω else 0) P := fun i ↦ by
    by_cases hw : W i = m <;> simp [hw, hZ i]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ ht i).div_const (armCount W m : ℝ)

private lemma memLp_armSampleMean {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Fin N → Fin (K + 1)) {Z : Fin N → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 2 P)
    (m : Fin (K + 1)) : MemLp (armSampleMean W Z m) 2 P := by
  have ht : ∀ i : Fin N, MemLp (fun ω ↦ if W i = m then Z i ω else 0) 2 P := fun i ↦ by
    by_cases hw : W i = m <;> simp [hw, hZ i]
  have hmul := (memLp_finsetSum Finset.univ fun i _ ↦ ht i).const_mul (armCount W m : ℝ)⁻¹
  unfold armSampleMean; simpa [div_eq_inv_mul] using hmul

private lemma integral_armSampleMean {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Fin N → Fin (K + 1)) {Z : Fin N → Ω → ℝ} (hZ : ∀ i, Integrable (Z i) P)
    {m : Fin (K + 1)} {μm : ℝ} (hmean : ∀ i, W i = m → ∫ ω, Z i ω ∂P = μm)
    (hm : 0 < armCount W m) : ∫ ω, armSampleMean W Z m ω ∂P = μm := by
  have ht : ∀ i : Fin N, Integrable (fun ω ↦ if W i = m then Z i ω else 0) P := fun i ↦ by
    by_cases hw : W i = m <;> simp [hw, hZ i]
  have hi : ∀ i : Fin N, ∫ ω, (if W i = m then Z i ω else 0) ∂P = if W i = m then μm else 0 :=
    fun i ↦ by by_cases hw : W i = m <;> simp [hw, hmean i]
  simp only [armSampleMean, integral_div]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ ht i)]; simp_rw [hi]
  have hsum : (∑ i : Fin N, if W i = m then μm else 0) = (armCount W m : ℝ) * μm := by
    rw [armCount_cast_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

private lemma cov_armSampleMean {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : Fin N → Fin (K + 1)) {Z : Fin N → Ω → ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 P) (hind : ∀ i j, i ≠ j → Z i ⟂ᵢ[P] Z j)
    {m₁ m₂ : Fin (K + 1)} {v : ℝ} (hvar : ∀ i, W i = m₁ → Var[Z i; P] = v)
    (hm₁ : 0 < armCount W m₁) : cov[armSampleMean W Z m₁, armSampleMean W Z m₂; P] =
      if m₁ = m₂ then v / (armCount W m₁ : ℝ) else 0 := by
  let f : Fin N → Ω → ℝ := fun i ω ↦ if W i = m₁ then Z i ω else 0
  let g : Fin N → Ω → ℝ := fun j ω ↦ if W j = m₂ then Z j ω else 0
  have hf : ∀ i, MemLp (f i) 2 P := fun i ↦ by
    dsimp [f]; by_cases hw : W i = m₁ <;> simp [hw, hZ i]
  have hg : ∀ j, MemLp (g j) 2 P := fun j ↦ by
    dsimp [g]; by_cases hw : W j = m₂ <;> simp [hw, hZ j]
  have hpair (i j : Fin N) : cov[f i, g j; P] = if i = j ∧ W i = m₁ ∧ W j = m₂ then v else 0 := by
    by_cases hij : i = j
    · subst hij; by_cases hi : W i = m₁ <;> by_cases hj : W i = m₂
      · have hm : m₁ = m₂ := hi.symm.trans hj; subst hm
        simp [f, g, hi, covariance_self (hZ i).aestronglyMeasurable.aemeasurable, hvar i hi]
      · simp [g, hj, covariance_const_right]
      · simp [f, hi, covariance_const_left]
      · simp [f, hi, covariance_const_left]
    · by_cases hi : W i = m₁ <;> by_cases hj : W j = m₂
      · simp [f, g, hi, hj, hij, (hind i j hij).covariance_eq_zero (hZ i) (hZ j)]
      · simp [g, hj, covariance_const_right]
      · simp [f, hi, covariance_const_left]
      · simp [f, hi, covariance_const_left]
  change cov[fun ω ↦ (∑ i : Fin N, f i ω) / (armCount W m₁ : ℝ),
      fun ω ↦ (∑ j : Fin N, g j ω) / (armCount W m₂ : ℝ); P] = _
  rw [covariance_fun_div_left, covariance_fun_div_right, covariance_fun_sum_fun_sum hf hg,
    div_div, mul_comm (armCount W m₂ : ℝ)]; simp_rw [hpair]
  by_cases hm : m₁ = m₂
  · subst hm; simp only [↓reduceIte]
    have hrow (i : Fin N) : (∑ j : Fin N, if i = j ∧ W i = m₁ ∧ W j = m₁ then v else 0) =
        if W i = m₁ then v else 0 := by
      rw [Finset.sum_eq_single i] <;> simp_all [eq_comm]
    have hsum : (∑ i : Fin N, if W i = m₁ then v else 0) = (armCount W m₁ : ℝ) * v := by
      rw [armCount_cast_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    simp_rw [hrow]; rw [hsum]; field_simp [Nat.cast_ne_zero.mpr hm₁.ne']
  · simp only [hm, ↓reduceIte]
    have hzero : ∀ i j : Fin N, ¬(i = j ∧ W i = m₁ ∧ W j = m₂) := by
      rintro i j ⟨rfl, h1, h2⟩; exact hm (h1.symm.trans h2)
    simp [hzero]

private lemma cov_obsSampleMean {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {Y : Fin (K + 1) → Ω → ℝ}
    {W : Fin N → Fin (K + 1)} (hindep : iIndepFun (fun i ω k ↦ Y_unit i k ω) P)
    (hident : ∀ i, IdentDistrib (fun ω k ↦ Y_unit i k ω) (fun ω k ↦ Y k ω) P P)
    (hY : ∀ k, MemLp (Y k) 2 P) {m₁ m₂ : Fin (K + 1)} (hm₁ : 0 < armCount W m₁) :
    cov[armSampleMean W (fun i ω ↦ observedOutcome Y_unit W i ω) m₁,
        armSampleMean W (fun i ω ↦ observedOutcome Y_unit W i ω) m₂; P] =
      if m₁ = m₂ then armVar P Y m₁ / (armCount W m₁ : ℝ) else 0 := by
  have hZ : ∀ i, MemLp (fun ω ↦ observedOutcome Y_unit W i ω) 2 P :=
    fun i ↦ (ident_obs hident i).symm.memLp_snd (hY (W i))
  have hvar (i : Fin N) (hw : W i = m₁) :
      Var[fun ω ↦ observedOutcome Y_unit W i ω; P] = armVar P Y m₁ := by
    rw [armVar_def, ← hw]; exact (ident_obs hident i).variance_eq
  exact cov_armSampleMean W hZ (fun _ _ h ↦ indep_obs hindep h) hvar hm₁

/-- Coordinatewise unbiasedness of `diffInMeans` under i.i.d. sampling from `Y`. -/
theorem integral_diffInMeans_observedOutcome_apply {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {Y : Fin (K + 1) → Ω → ℝ}
    {W : Fin N → Fin (K + 1)}
    (hident : ∀ i, IdentDistrib (fun ω k ↦ Y_unit i k ω) (fun ω k ↦ Y k ω) P P)
    (hY : ∀ k, Integrable (Y k) P) (h0 : 0 < armCount W 0)
    (hk : ∀ k : Fin K, 0 < armCount W k.succ) (k : Fin K) :
    ∫ ω, diffInMeans W (fun i ↦ observedOutcome Y_unit W i ω) k ∂P =
      treatmentEffectVec P Y k := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ observedOutcome Y_unit W i ω
  have hZ : ∀ i, Integrable (Z i) P := fun i ↦ (ident_obs hident i).symm.integrable_snd (hY (W i))
  have hmean (m : Fin (K + 1)) (i : Fin N) (hw : W i = m) : ∫ ω, Z i ω ∂P = armMean P Y m := by
    rw [armMean_def, ← hw]; exact (ident_obs hident i).integral_eq
  change ∫ ω, (armSampleMean W Z k.succ ω - armSampleMean W Z 0 ω) ∂P =
    armMean P Y k.succ - armMean P Y 0
  rw [integral_sub (integrable_armSampleMean W hZ k.succ) (integrable_armSampleMean W hZ 0),
    integral_armSampleMean W hZ (hmean k.succ) (hk k), integral_armSampleMean W hZ (hmean 0) h0]

/-- Vector unbiasedness of `diffInMeans` under i.i.d. sampling from `Y`. -/
theorem integral_diffInMeans_observedOutcome {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {Y : Fin (K + 1) → Ω → ℝ}
    {W : Fin N → Fin (K + 1)}
    (hident : ∀ i, IdentDistrib (fun ω k ↦ Y_unit i k ω) (fun ω k ↦ Y k ω) P P)
    (hY : ∀ k, Integrable (Y k) P) (h0 : 0 < armCount W 0)
    (hk : ∀ k : Fin K, 0 < armCount W k.succ) :
    ∫ ω, diffInMeans W (fun i ↦ observedOutcome Y_unit W i ω) ∂P = treatmentEffectVec P Y := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ observedOutcome Y_unit W i ω
  have hZ : ∀ i, Integrable (Z i) P := fun i ↦ (ident_obs hident i).symm.integrable_snd (hY (W i))
  have hint (j : Fin K) :
      Integrable (fun ω ↦ diffInMeans W (fun i ↦ observedOutcome Y_unit W i ω) j) P :=
    (integrable_armSampleMean W hZ j.succ).sub (integrable_armSampleMean W hZ 0)
  ext j; rw [eval_integral_piLp (q := 2) hint j]
  exact integral_diffInMeans_observedOutcome_apply hident hY h0 hk j

/-- Exact variance `V_{k+1} / n_{k+1} + V_0 / n_0` of the `k`-th difference-in-means coordinate. -/
theorem variance_diffInMeans_observedOutcome {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {Y : Fin (K + 1) → Ω → ℝ} {W : Fin N → Fin (K + 1)}
    (hindep : iIndepFun (fun i ω k ↦ Y_unit i k ω) P)
    (hident : ∀ i, IdentDistrib (fun ω k ↦ Y_unit i k ω) (fun ω k ↦ Y k ω) P P)
    (hY : ∀ k, MemLp (Y k) 2 P) {k : Fin K} (h0 : 0 < armCount W 0) (hk : 0 < armCount W k.succ) :
    Var[fun ω ↦ diffInMeans W (fun i ↦ observedOutcome Y_unit W i ω) k; P] =
      armEffectVar (armVar P Y) (fun m ↦ (armCount W m : ℝ)) k := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ observedOutcome Y_unit W i ω
  have hZ : ∀ i, MemLp (Z i) 2 P := fun i ↦ (ident_obs hident i).symm.memLp_snd (hY (W i))
  have h1 := memLp_armSampleMean W hZ k.succ; have h2 := memLp_armSampleMean W hZ 0
  have hc11 := cov_obsSampleMean hindep hident hY hk (m₂ := k.succ)
  have hc00 := cov_obsSampleMean hindep hident hY h0 (m₂ := 0)
  have hc10 := cov_obsSampleMean hindep hident hY hk (m₂ := 0)
  simp only [↓reduceIte, Fin.succ_ne_zero k] at hc11 hc00 hc10
  change Var[fun ω ↦ armSampleMean W Z k.succ ω - armSampleMean W Z 0 ω; P] = _
  rw [variance_fun_sub h1 h2, ← covariance_self h1.aemeasurable, ← covariance_self h2.aemeasurable,
    hc11, hc00, hc10, armEffectVar_def]; ring

/-- Exact covariance `V_0 / n_0` between distinct entries `j ≠ k` of `diffInMeans`. -/
theorem covariance_diffInMeans_observedOutcome_of_ne {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {Y : Fin (K + 1) → Ω → ℝ} {W : Fin N → Fin (K + 1)}
    (hindep : iIndepFun (fun i ω k ↦ Y_unit i k ω) P)
    (hident : ∀ i, IdentDistrib (fun ω k ↦ Y_unit i k ω) (fun ω k ↦ Y k ω) P P)
    (hY : ∀ k, MemLp (Y k) 2 P) {j k : Fin K}
    (h0 : 0 < armCount W 0) (hj : 0 < armCount W j.succ) (hjk : j ≠ k) :
    cov[fun ω ↦ diffInMeans W (fun i ↦ observedOutcome Y_unit W i ω) j,
        fun ω ↦ diffInMeans W (fun i ↦ observedOutcome Y_unit W i ω) k; P] =
      armVar P Y 0 / (armCount W 0 : ℝ) := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ observedOutcome Y_unit W i ω
  have hZ : ∀ i, MemLp (Z i) 2 P := fun i ↦ (ident_obs hident i).symm.memLp_snd (hY (W i))
  have hjk' : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_inj.mp h)
  have hc_jk := cov_obsSampleMean hindep hident hY hj (m₂ := k.succ)
  have hc_j0 := cov_obsSampleMean hindep hident hY hj (m₂ := 0)
  have hc_0k := cov_obsSampleMean hindep hident hY h0 (m₂ := k.succ)
  have hc_00 := cov_obsSampleMean hindep hident hY h0 (m₂ := 0)
  simp only [hjk', Fin.succ_ne_zero j, (Fin.succ_ne_zero k).symm, ↓reduceIte]
    at hc_jk hc_j0 hc_0k hc_00
  change cov[fun ω ↦ armSampleMean W Z j.succ ω - armSampleMean W Z 0 ω,
    fun ω ↦ armSampleMean W Z k.succ ω - armSampleMean W Z 0 ω; P] = _
  rw [covariance_fun_sub_fun_sub (memLp_armSampleMean W hZ j.succ) (memLp_armSampleMean W hZ 0)
    (memLp_armSampleMean W hZ k.succ) (memLp_armSampleMean W hZ 0), hc_jk, hc_j0, hc_0k, hc_00]
  ring

/-- Exact covariance matrix of the pushforward law of `diffInMeans` equals `trialCovMatrix`. -/
theorem covMatrix_diffInMeans_observedOutcome {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_unit : Fin N → Fin (K + 1) → Ω → ℝ} {Y : Fin (K + 1) → Ω → ℝ} {W : Fin N → Fin (K + 1)}
    (hindep : iIndepFun (fun i ω k ↦ Y_unit i k ω) P)
    (hident : ∀ i, IdentDistrib (fun ω k ↦ Y_unit i k ω) (fun ω k ↦ Y k ω) P P)
    (hY : ∀ k, MemLp (Y k) 2 P) (h0 : 0 < armCount W 0)
    (hk : ∀ k : Fin K, 0 < armCount W k.succ) :
    TauCeti.covMatrix (P.map fun ω ↦ diffInMeans W (fun i ↦ observedOutcome Y_unit W i ω)) =
      trialCovMatrix (armVar P Y) (fun m ↦ (armCount W m : ℝ)) := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ observedOutcome Y_unit W i ω
  have hZ : ∀ i, MemLp (Z i) 2 P := fun i ↦ (ident_obs hident i).symm.memLp_snd (hY (W i))
  let X : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ diffInMeans W (fun i ↦ Z i ω)
  have hXc (j : Fin K) : MemLp (fun ω ↦ X ω j) 2 P :=
    (memLp_armSampleMean W hZ j.succ).sub (memLp_armSampleMean W hZ 0)
  have hXm : AEMeasurable X P := (memLp_piLp_iff.mpr hXc).aestronglyMeasurable.aemeasurable
  ext j k; rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hXm]
  by_cases hjk : j = k
  · subst hjk; rw [covariance_self (hXc j).aemeasurable,
      variance_diffInMeans_observedOutcome hindep hident hY h0 (hk j),
      armEffectVar_def, trialCovMatrix_diag]
  · rw [covariance_diffInMeans_observedOutcome_of_ne hindep hident hY h0 (hk j) hjk,
      trialCovMatrix_offDiag _ _ hjk]

end TrialModel

/-! ### 2. Spectral Quantities, Risk, Domination, SURE, and Shrinkers -/

section SpectralAndShrinkers

private noncomputable def topEigIdx {K : ℕ} (hK : 0 < K) : Fin K :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin K))) ⟨0, by simpa using hK⟩

private lemma eigenvalues_topEigIdx {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.IsHermitian) (hK : 0 < K) : hS.eigenvalues (topEigIdx hK) = S.lambdaMax := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [hS.lambdaMax_eq_eigenvalues₀, Matrix.IsHermitian.eigenvalues]; simp [topEigIdx]

/-- A Hermitian `K × K` matrix with `0 < K` has a unit eigenvector for `S.lambdaMax`. -/
theorem exists_unit_eigenvector_lambdaMax {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.IsHermitian) (hK : 0 < K) :
    ∃ v : EuclideanSpace ℝ (Fin K), ‖v‖ = 1 ∧ S.toEuclideanLin v = S.lambdaMax • v := by
  refine ⟨hS.eigenvectorBasis (topEigIdx hK), hS.eigenvectorBasis.norm_eq_one _, ?_⟩
  ext j; simpa [Matrix.toLpLin_apply, eigenvalues_topEigIdx hS hK] using
    congrFun (hS.mulVec_eigenvectorBasis (topEigIdx hK)) j

private lemma eigRepr_mul {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.IsHermitian)
    (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    hS.eigenvectorBasis.repr (S.toEuclideanLin x) i =
      hS.eigenvalues i * hS.eigenvectorBasis.repr x i := by
  have hs : S.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  rw [OrthonormalBasis.repr_apply_apply, ← hs (hS.eigenvectorBasis i) x]
  have hmv : S.toEuclideanLin (hS.eigenvectorBasis i) = hS.eigenvalues i • hS.eigenvectorBasis i :=
    by ext j; simpa [Matrix.toLpLin_apply] using congrFun (hS.mulVec_eigenvectorBasis i) j
  rw [hmv, real_inner_smul_left, OrthonormalBasis.repr_apply_apply]

/-- Rayleigh upper bound `⟪x, S x⟫ ≤ S.lambdaMax * ‖x‖ ^ 2` for every Hermitian matrix. -/
theorem inner_toEuclideanLin_le_lambdaMax_mul_norm_sq {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.IsHermitian) (x : EuclideanSpace ℝ (Fin K)) :
    ⟪x, S.toEuclideanLin x⟫ ≤ S.lambdaMax * ‖x‖ ^ 2 := by
  let b := hS.eigenvectorBasis
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin K, b.repr x i ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  have hinner : ⟪x, S.toEuclideanLin x⟫ = ∑ i : Fin K, hS.eigenvalues i * b.repr x i ^ 2 := by
    rw [← b.repr.inner_map_map x (S.toEuclideanLin x), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change (hS.eigenvectorBasis.repr (S.toEuclideanLin x) i) * (b.repr x i) = _
    rw [eigRepr_mul]; ring
  rw [hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hS.le_lambdaMax_eigenvalues i) (sq_nonneg _)

/-- Every diagonal entry of a Hermitian matrix is bounded above by `S.lambdaMax`. -/
theorem diag_le_lambdaMax {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.IsHermitian) (k : Fin K) : S k k ≤ S.lambdaMax := by
  have hray := inner_toEuclideanLin_le_lambdaMax_mul_norm_sq hS (EuclideanSpace.single k (1 : ℝ))
  have hlhs : ⟪EuclideanSpace.single k (1 : ℝ),
      S.toEuclideanLin (EuclideanSpace.single k (1 : ℝ))⟫ = S k k := by
    simp [EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]
  have h1 : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by simp
  rwa [hlhs, h1, mul_one] at hray

theorem lambdaMax_pos {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (hK : 0 < K) :
    0 < S.lambdaMax := by
  rw [← eigenvalues_topEigIdx hS.isHermitian hK]; exact hS.eigenvalues_pos _

/-- Operator norm bound `‖S x‖ ≤ S.lambdaMax * ‖x‖` for positive semidefinite matrices. -/
theorem norm_toEuclideanLin_le_lambdaMax_mul_norm {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin K)) :
    ‖S.toEuclideanLin x‖ ≤ S.lambdaMax * ‖x‖ := by
  let b := hS.isHermitian.eigenvectorBasis
  have hsq : ‖S.toEuclideanLin x‖ ^ 2 ≤ (S.lambdaMax * ‖x‖) ^ 2 := by
    rw [← b.repr.norm_map (S.toEuclideanLin x), EuclideanSpace.real_norm_sq_eq, mul_pow,
      ← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (hS.isHermitian.eigenvectorBasis.repr (S.toEuclideanLin x) i) ^ 2 ≤ _
    rw [eigRepr_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hS.eigenvalues_nonneg i)
      (hS.isHermitian.le_lambdaMax_eigenvalues i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (S.toEuclideanLin x), mul_nonneg hS.lambdaMax_nonneg (norm_nonneg x)]

theorem lambdaMax_le_trace {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) :
    S.lambdaMax ≤ S.trace := by
  by_cases hK : 0 < K
  · rw [← eigenvalues_topEigIdx hS.isHermitian hK, hS.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun i _ ↦ hS.eigenvalues_nonneg i) (Finset.mem_univ _)
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK; subst hK0; simp

theorem trace_le_card_mul_lambdaMax {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.IsHermitian) :
    S.trace ≤ (K : ℝ) * S.lambdaMax := by
  rw [hS.trace_eq_sum_eigenvalues]
  calc ∑ i : Fin K, hS.eigenvalues i
      ≤ ∑ _i : Fin K, S.lambdaMax := Finset.sum_le_sum fun i _ ↦ hS.le_lambdaMax_eigenvalues i
    _ = (K : ℝ) * S.lambdaMax := by simp

theorem lambdaMax_le_of_forall_inner_le {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.IsHermitian) (hK : 0 < K) {M : ℝ}
    (hM : ∀ x : EuclideanSpace ℝ (Fin K), ⟪x, S.toEuclideanLin x⟫ ≤ M * ‖x‖ ^ 2) :
    S.lambdaMax ≤ M := by
  obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_lambdaMax hS hK
  have hv := hM v; rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1] at hv
  simpa using hv

/-- Effective dimension `tildeP S = Tr(S) / S.lambdaMax` appearing in Bock's estimator. -/
noncomputable def tildeP {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) : ℝ := S.trace / S.lambdaMax
theorem tildeP_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    tildeP S = S.trace / S.lambdaMax := by rfl
theorem tildeP_nonneg {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) :
    0 ≤ tildeP S := by
  have htr : 0 ≤ S.trace := by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hS.eigenvalues_nonneg i
  exact div_nonneg htr hS.lambdaMax_nonneg
theorem tildeP_pos {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (hK : 0 < K) :
    0 < tildeP S := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  exact div_pos hS.trace_pos (lambdaMax_pos hS hK)
theorem one_le_tildeP {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (hK : 0 < K) :
    1 ≤ tildeP S := (one_le_div (lambdaMax_pos hS hK)).mpr (lambdaMax_le_trace hS.posSemidef)
theorem tildeP_le_card {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) :
    tildeP S ≤ K := by
  by_cases hlam : S.lambdaMax = 0
  · simp [tildeP_def, hlam]
  · rw [tildeP_def, div_le_iff₀ (lt_of_le_of_ne hS.lambdaMax_nonneg (Ne.symm hlam))]
    exact trace_le_card_mul_lambdaMax hS.isHermitian
theorem tildeP_eq_one_of_card_one {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef) :
    tildeP S = 1 := by
  have h1 := one_le_tildeP hS Nat.one_pos
  have h2 : tildeP S ≤ 1 := by simpa using tildeP_le_card hS.posSemidef
  linarith

/-- Expected squared-error Gaussian risk `E_{x ~ N(τ, S)} [‖δ x - τ‖^2]`. -/
noncomputable def gaussianRisk {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (δ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (τ : EuclideanSpace ℝ (Fin K)) : ℝ := ∫ x, ‖δ x - τ‖ ^ 2 ∂(multivariateGaussian τ S)
theorem gaussianRisk_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (δ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (τ : EuclideanSpace ℝ (Fin K)) :
    gaussianRisk S δ τ = ∫ x, ‖δ x - τ‖ ^ 2 ∂(multivariateGaussian τ S) := by rfl
/-- The identity estimator `id` has Gaussian risk `Tr(S)` for every positive semidefinite `S`. -/
theorem gaussianRisk_id {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef)
    (τ : EuclideanSpace ℝ (Fin K)) : gaussianRisk S id τ = S.trace := by
  rw [gaussianRisk_def]
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian τ S) IsGaussian.memLp_two_id τ
  simpa [integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian τ hS] using hcov

/-- Strict Gaussian risk domination of `δ₁` over `δ₂` across all mean vectors `τ`. -/
def Dominates {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (δ₁ δ₂ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) : Prop :=
  ∀ τ : EuclideanSpace ℝ (Fin K),
    Integrable (fun x ↦ ‖δ₁ x - τ‖ ^ 2) (multivariateGaussian τ S) ∧
    Integrable (fun x ↦ ‖δ₂ x - τ‖ ^ 2) (multivariateGaussian τ S) ∧
    gaussianRisk S δ₁ τ < gaussianRisk S δ₂ τ
@[simp] theorem dominates_iff {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (δ₁ δ₂ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) :
    Dominates S δ₁ δ₂ ↔ ∀ τ : EuclideanSpace ℝ (Fin K),
      Integrable (fun x ↦ ‖δ₁ x - τ‖ ^ 2) (multivariateGaussian τ S) ∧
      Integrable (fun x ↦ ‖δ₂ x - τ‖ ^ 2) (multivariateGaussian τ S) ∧
      gaussianRisk S δ₁ τ < gaussianRisk S δ₂ τ := by rfl
theorem Dominates.gaussianRisk_lt {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    {δ₁ δ₂ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (h : Dominates S δ₁ δ₂) (τ : EuclideanSpace ℝ (Fin K)) :
    gaussianRisk S δ₁ τ < gaussianRisk S δ₂ τ := (h τ).2.2

/-- Coordinate Jacobian matrix `(J_g(x))_{ij} = ∂g_i / ∂x_j (x)` on `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def jacobianMatrix {K : ℕ}
    (g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single j 1)
theorem jacobianMatrix_def {K : ℕ} (g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) : jacobianMatrix g x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single j 1) := by rfl
@[simp] theorem jacobianMatrix_apply {K : ℕ}
    (g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) (i j : Fin K) :
    jacobianMatrix g x i j = fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single j 1) := by rfl

/-- Stein's Unbiased Risk Estimate for `δ(x) = x - g(x)` under covariance `S`. -/
noncomputable def sureEstimate {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  S.trace + ‖g x‖ ^ 2 - 2 * (S * jacobianMatrix g x).trace
theorem sureEstimate_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K)) :
    sureEstimate S g x = S.trace + ‖g x‖ ^ 2 - 2 * (S * jacobianMatrix g x).trace := by rfl

/-- Bock's minimax shrinkage estimator `(1 - (tildeP S - 2) / ⟪x, S⁻¹ x⟫) • x`. -/
noncomputable def bockEstimator {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (1 - (tildeP S - 2) / ⟪x, S⁻¹.toEuclideanLin x⟫) • x
theorem bockEstimator_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    bockEstimator S x = (1 - (tildeP S - 2) / ⟪x, S⁻¹.toEuclideanLin x⟫) • x := by rfl
@[simp] theorem bockEstimator_apply {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    bockEstimator S x k = (1 - (tildeP S - 2) / ⟪x, S⁻¹.toEuclideanLin x⟫) * x k := by rfl
theorem bockEstimator_eq_sub {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    bockEstimator S x = x - ((tildeP S - 2) / ⟪x, S⁻¹.toEuclideanLin x⟫) • x := by
  rw [bockEstimator_def, sub_smul, one_smul]

/-- Linear shrinkage estimator `(1 - lam) • x` shrinking toward the origin by constant `lam`. -/
def linearShrinkageEstimator {K : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) := (1 - lam) • x
theorem linearShrinkageEstimator_def {K : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    linearShrinkageEstimator lam x = (1 - lam) • x := by rfl
@[simp] theorem linearShrinkageEstimator_apply {K : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin K))
    (k : Fin K) : linearShrinkageEstimator lam x k = (1 - lam) * x k := by rfl
theorem linearShrinkageEstimator_eq_sub {K : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    linearShrinkageEstimator lam x = x - lam • x := by
  rw [linearShrinkageEstimator_def, sub_smul, one_smul]

/-- SURE-Min shrinkage estimator `(1 - Tr(S) / ‖x‖^2) • x`. -/
noncomputable def sureMinEstimator {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) := (1 - S.trace / ‖x‖ ^ 2) • x
theorem sureMinEstimator_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    sureMinEstimator S x = (1 - S.trace / ‖x‖ ^ 2) • x := by rfl
@[simp] theorem sureMinEstimator_apply {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    sureMinEstimator S x k = (1 - S.trace / ‖x‖ ^ 2) * x k := by rfl
theorem sureMinEstimator_eq_sub {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    sureMinEstimator S x = x - (S.trace / ‖x‖ ^ 2) • x := by
  rw [sureMinEstimator_def, sub_smul, one_smul]

/-- Zero-centered Dimmery shrinkage estimator `(1 - (K - 2) * S_{kk} / ‖x‖^2) * x k`. -/
noncomputable def dimmeryEstimator {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k : Fin K ↦ (1 - ((K : ℝ) - 2) * S k k / ‖x‖ ^ 2) * x k
theorem dimmeryEstimator_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : dimmeryEstimator S x =
      WithLp.toLp 2 fun k : Fin K ↦ (1 - ((K : ℝ) - 2) * S k k / ‖x‖ ^ 2) * x k := by rfl
@[simp] theorem dimmeryEstimator_apply {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    dimmeryEstimator S x k = (1 - ((K : ℝ) - 2) * S k k / ‖x‖ ^ 2) * x k := by rfl
theorem dimmeryEstimator_eq_sub {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    dimmeryEstimator S x =
      x - (((K : ℝ) - 2) / ‖x‖ ^ 2) • (Matrix.diagonal S.diag).toEuclideanLin x := by
  ext k
  simp only [dimmeryEstimator_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.diag_apply]
  ring

end SpectralAndShrinkers

/-! ### 3. Modified Neyman Allocation and Signal-to-Noise Ratio -/

section NeymanAndSNR

/-- Set of strictly positive sample-size allocations summing to `N`. -/
def feasibleAllocSet (K : ℕ) (N : ℝ) : Set (Fin (K + 1) → ℝ) :=
  {n | (∑ k : Fin (K + 1), n k = N) ∧ ∀ k : Fin (K + 1), 0 < n k}
@[simp] theorem mem_feasibleAllocSet_iff {K : ℕ} {N : ℝ} {n : Fin (K + 1) → ℝ} :
    n ∈ feasibleAllocSet K N ↔ (∑ k : Fin (K + 1), n k = N) ∧ ∀ k : Fin (K + 1), 0 < n k := by
  rfl

/-- Modified Neyman scale `S_NA = (√(K * V_0) + ∑ l, √(V_{l+1})) / N`. -/
noncomputable def neymanScale {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) : ℝ :=
  (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)) / N
theorem neymanScale_def {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) :
    neymanScale V N = (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)) / N := by rfl
theorem neymanScale_nonneg {K : ℕ} (V : Fin (K + 1) → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ neymanScale V N :=
  div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)) hN
theorem neymanScale_pos_of_pos_arm {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ} (hN : 0 < N)
    (hpos : (0 < K ∧ 0 < V 0) ∨ ∃ k : Fin K, 0 < V k.succ) : 0 < neymanScale V N := by
  rw [neymanScale_def]; refine div_pos ?_ hN
  rcases hpos with ⟨hK, hV0⟩ | ⟨k, hk⟩
  · have h1 := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hK) hV0)
    have hsum : 0 ≤ ∑ l : Fin K, √(V l.succ) :=
      Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ Real.sqrt_nonneg _
    linarith
  · have h2 : 0 < ∑ l : Fin K, √(V l.succ) :=
      Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _) ⟨k, Finset.mem_univ k, Real.sqrt_pos.mpr hk⟩
    linarith [Real.sqrt_nonneg ((K : ℝ) * V 0)]
theorem neymanScale_pos {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) : 0 < neymanScale V N :=
  neymanScale_pos_of_pos_arm hN (Or.inl ⟨hK, hV 0⟩)

/-- Modified Neyman allocation minimizing `Tr(S)` over `feasibleAllocSet K N`. -/
noncomputable def neymanAlloc {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) : Fin (K + 1) → ℝ :=
  Fin.cons (N * √((K : ℝ) * V 0) / (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)))
    (fun k : Fin K ↦ N * √(V k.succ) / (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)))
theorem neymanAlloc_def {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) : neymanAlloc V N =
    Fin.cons (N * √((K : ℝ) * V 0) / (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)))
      (fun k : Fin K ↦ N * √(V k.succ) / (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ))) := by
  rfl
@[simp] theorem neymanAlloc_zero {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) : neymanAlloc V N 0 =
    N * √((K : ℝ) * V 0) / (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)) := by rfl
@[simp] theorem neymanAlloc_succ {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) (k : Fin K) :
    neymanAlloc V N k.succ =
      N * √(V k.succ) / (√((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)) := by rfl
theorem neymanAlloc_zero_eq_div_neymanScale {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) :
    neymanAlloc V N 0 = √((K : ℝ) * V 0) / neymanScale V N := by
  rw [neymanAlloc_zero, neymanScale_def, div_div_eq_mul_div, mul_comm]
theorem neymanAlloc_succ_eq_div_neymanScale {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) (k : Fin K) :
    neymanAlloc V N k.succ = √(V k.succ) / neymanScale V N := by
  rw [neymanAlloc_succ, neymanScale_def, div_div_eq_mul_div, mul_comm]
theorem neymanAlloc_mem_feasibleAllocSet {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    neymanAlloc V N ∈ feasibleAllocSet K N := by
  let S : ℝ := √((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)
  have hS : 0 < S := by
    have h := neymanScale_pos hK hN hV; rw [neymanScale_def] at h
    exact (div_pos_iff_of_pos_right hN).mp h
  refine ⟨?_, fun k ↦ Fin.cases ?_ ?_ k⟩
  · rw [Fin.sum_univ_succ]; simp only [neymanAlloc_zero, neymanAlloc_succ]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← add_div, ← mul_add]
    exact mul_div_cancel_right₀ N hS.ne'
  · rw [neymanAlloc_zero]
    exact div_pos (mul_pos hN (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hK) (hV 0)))) hS
  · intro l; rw [neymanAlloc_succ]; exact div_pos (mul_pos hN (Real.sqrt_pos.mpr (hV l.succ))) hS

/-- Covariance matrix `S_NA` of `diffInMeans` at the modified Neyman allocation. -/
noncomputable def neymanCovMatrix {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) :
    Matrix (Fin K) (Fin K) ℝ := trialCovMatrix V (neymanAlloc V N)
theorem neymanCovMatrix_def {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) :
    neymanCovMatrix V N = trialCovMatrix V (neymanAlloc V N) := by rfl

private lemma div_neymanAlloc_succ_eq {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    {k : Fin K} (hN : N ≠ 0) (hk : 0 ≤ V k.succ) :
    V k.succ / neymanAlloc V N k.succ = neymanScale V N * √(V k.succ) := by
  by_cases h0 : V k.succ = 0
  · simp [h0]
  · have hpos : 0 < V k.succ := lt_of_le_of_ne hk (Ne.symm h0)
    have hsq : √(V k.succ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hS : √((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ) ≠ 0 := by
      have hle : √(V k.succ) ≤ ∑ l : Fin K, √(V l.succ) :=
        Finset.single_le_sum (f := fun l : Fin K ↦ √(V l.succ))
          (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ k)
      linarith [Real.sqrt_pos.mpr hpos, Real.sqrt_nonneg ((K : ℝ) * V 0)]
    rw [neymanAlloc_succ, neymanScale_def]
    field_simp [hN, hsq, hS]
    rw [Real.sq_sqrt hk]

private lemma div_neymanAlloc_zero_eq {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : N ≠ 0) (h0 : 0 ≤ V 0) :
    V 0 / neymanAlloc V N 0 = neymanScale V N * √(V 0 / (K : ℝ)) := by
  by_cases hV0 : V 0 = 0
  · simp [hV0]
  · have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hV0p : 0 < V 0 := lt_of_le_of_ne h0 (Ne.symm hV0)
    have hsq : √(V 0) ≠ 0 := (Real.sqrt_pos.mpr hV0p).ne'
    have hS : √((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ) ≠ 0 := by
      have hsum : 0 ≤ ∑ l : Fin K, √(V l.succ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      linarith [Real.sqrt_pos.mpr (mul_pos hKp hV0p)]
    rw [neymanAlloc_zero, neymanScale_def, Real.sqrt_mul hKp.le, Real.sqrt_div h0]
    field_simp [hN, hsq, (Real.sqrt_pos.mpr hKp).ne', hS]
    rw [Real.sq_sqrt h0]

/-- Representation `S_NA = s_NA (diag(√V_1, ..., √V_K) + √(V_0 / K) 1 1^T)` of `neymanCovMatrix`. -/
theorem neymanCovMatrix_eq {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    neymanCovMatrix V N = neymanScale V N • (Matrix.diagonal (fun k : Fin K ↦ √(V k.succ)) +
      √(V 0 / (K : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  ext j k
  simp only [neymanCovMatrix_def, trialCovMatrix_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    div_neymanAlloc_succ_eq hN.ne' (hV _).le, div_neymanAlloc_zero_eq hK hN.ne' (hV 0).le]
  split_ifs with hjk <;> [subst hjk; skip] <;> ring

/-- Exact trace identity `Tr(S_NA) = N * s_NA^2` for nonnegative arm variances. -/
theorem trace_neymanCovMatrix {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hV : ∀ k : Fin (K + 1), 0 ≤ V k) : (neymanCovMatrix V N).trace = N * neymanScale V N ^ 2 := by
  by_cases hK : K = 0
  · subst hK; simp [neymanCovMatrix_def, neymanScale_def, Matrix.trace]
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    let S : ℝ := √((K : ℝ) * V 0) + ∑ l : Fin K, √(V l.succ)
    by_cases hN : N = 0
    · subst hN; simp [neymanCovMatrix_def, trace_trialCovMatrix, neymanAlloc]
    · by_cases hS : S = 0
      · have hsum : 0 ≤ ∑ l : Fin K, √(V l.succ) := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        have hV0 : V 0 = 0 := (mul_eq_zero.mp ((Real.sqrt_eq_zero
          (mul_nonneg (Nat.cast_nonneg K) (hV 0))).mp (le_antisymm (by linarith)
            (Real.sqrt_nonneg _)))).resolve_left (Nat.cast_ne_zero.mpr hK)
        have hVk (k : Fin K) : V k.succ = 0 := by
          have hk_le : √(V k.succ) ≤ ∑ l : Fin K, √(V l.succ) :=
            Finset.single_le_sum (f := fun l : Fin K ↦ √(V l.succ))
              (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ k)
          exact (Real.sqrt_eq_zero (hV k.succ)).mp
            (le_antisymm (by linarith [Real.sqrt_nonneg ((K : ℝ) * V 0)]) (Real.sqrt_nonneg _))
        have hns : neymanScale V N = 0 := by
          rw [neymanScale_def]; change S / N = 0; rw [hS, zero_div]
        simp [neymanCovMatrix_def, trace_trialCovMatrix, hV0, hVk, hns]
      · rw [neymanCovMatrix_def, trace_trialCovMatrix, div_neymanAlloc_zero_eq hKpos hN (hV 0)]
        simp_rw [div_neymanAlloc_succ_eq hN (hV _)]
        have hKsqrt : (K : ℝ) * √(V 0 / (K : ℝ)) = √((K : ℝ) * V 0) := by
          have hsqK : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hKpos)).ne'
          rw [Real.sqrt_div (hV 0), Real.sqrt_mul (Nat.cast_nonneg K)]
          field_simp [hsqK]; rw [Real.sq_sqrt (Nat.cast_nonneg K)]; ring
        rw [show (K : ℝ) * (neymanScale V N * √(V 0 / (K : ℝ))) =
            neymanScale V N * ((K : ℝ) * √(V 0 / (K : ℝ))) by ring,
          hKsqrt, ← Finset.mul_sum, ← mul_add]
        change neymanScale V N * S = N * neymanScale V N ^ 2
        rw [neymanScale_def]; change (S / N) * S = N * (S / N) ^ 2; field_simp [hN]

/-- Signal-to-noise ratio `κ = τ^T S⁻¹ τ` of a treatment-effect vector `τ` under `S`. -/
noncomputable abbrev snr {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (τ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ProbabilityTheory.mahalanobisForm S τ

end NeymanAndSNR

end Papers.arxiv_2602_07404

end
