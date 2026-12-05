module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "Bias analysis
   of a linear order-statistic inequality index estimator: Unbiasedness under gamma
   populations", arXiv:2602.14861, https://arxiv.org/abs/2602.14861. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Data.Finset.Card
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Core Definitions for the Linear Order-Statistic Inequality Index and Estimator

This module defines the population linear order-statistic inequality index `I_m`, its
zero-sum weight condition, classical special cases (Classical Gini, `m`-th Gini, extended `m`-th
Gini, S-Gini, and lower/upper extended Gini indices), the U-statistic-type sample estimator
`\hat{I}_m`, the finite-sample bias `Bias(\hat{I}_m, I_m)`, and the rank-level normalization
discrepancy factors `\Delta_{n,r}`.

## Main declarations

- `Papers.«arxiv-2602.14861».IsZeroSumWeights`: zero-sum condition `\sum_{k=1}^m a_k = 0`.
- `Papers.«arxiv-2602.14861».orderStatLaw`: law of the `k`-th order statistic of an i.i.d.
  sample of size `m`.
- `Papers.«arxiv-2602.14861».linearOrderStatIndex`: population index `I_m` for a probability law
  `ν` on `ℝ`.
- `Papers.«arxiv-2602.14861».linearOrderStatIndexRV`: population index `I_m` for a random variable
  `X : Ω → ℝ`.
- `Papers.«arxiv-2602.14861».classicalGiniWeights`, `Papers.«arxiv-2602.14861».mthGiniWeights`,
  `Papers.«arxiv-2602.14861».extMthGiniWeights`, `Papers.«arxiv-2602.14861».sGiniNatWeights`,
  `Papers.«arxiv-2602.14861».lowerExtGiniWeights`,
  `Papers.«arxiv-2602.14861».upperExtGiniWeights`: special-case weight vectors from Table 1 and
  Remark 1.
- `Papers.«arxiv-2602.14861».subsampleOrderStat`, `Papers.«arxiv-2602.14861».sampleMean`,
  `Papers.«arxiv-2602.14861».linearOrderStatEstimator`: sample mean and U-statistic-type
  estimator `\hat{I}_m`.
- `Papers.«arxiv-2602.14861».prefixMax`, `Papers.«arxiv-2602.14861».linearOrderStatBias`,
  `Papers.«arxiv-2602.14861».biasRankFactor`: finite-sample bias and rank factors `\Delta_{n,r}`.

## Source correspondence

From `29-04-26-A_Linear_Order-Statistic_Inequality_Index.tex`
(`arXiv:2602.14861v2`):

- Section 2 (`\label{sec:02}`, eqs. `\eqref{def-index}`, `\eqref{conditions-an}`):
  `IsZeroSumWeights`, `orderStatLaw`, `linearOrderStatIndex`, `linearOrderStatIndexRV`.
- Table 1 (`\label{Table-1}`) & Remark 1:
  `classicalGiniWeights`, `mthGiniWeights`, `extMthGiniWeights`, `sGiniNatWeights`,
  `lowerExtGiniWeights`, `upperExtGiniWeights`, and their index identities.
- Section 4 (`\label{general_bias}`, eq. `\eqref{estimator}` & `\eqref{def-delta}`):
  `subsampleOrderStat`, `sampleMean`, `linearOrderStatEstimator`, `prefixMax`,
  `linearOrderStatBias`, `biasRankFactor`. In `\eqref{estimator}`, the indicator
  `1_{\sum X_i > 0}` is represented pointwise via Lean's totalized real division (`0 / 0 = 0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2602_14861

/-! ### Weight conditions and order-statistic laws -/

/-- The zero-sum weight condition `\sum_{k=1}^m a_k = 0` (`\eqref{conditions-an}`). -/
def IsZeroSumWeights {m : ℕ} (a : Fin m → ℝ) : Prop :=
  ∑ k : Fin m, a k = 0

/-- Definitional equation for `IsZeroSumWeights`. -/
theorem isZeroSumWeights_def {m : ℕ} (a : Fin m → ℝ) :
    IsZeroSumWeights a = (∑ k : Fin m, a k = 0) :=
  rfl

/-- Characterization of `IsZeroSumWeights` as vanishing sum of weights. -/
@[simp]
theorem isZeroSumWeights_iff {m : ℕ} {a : Fin m → ℝ} :
    IsZeroSumWeights a ↔ ∑ k : Fin m, a k = 0 :=
  Iff.rfl

/-- The pushforward law of the `k`-th order statistic (`0`-indexed) of `m` i.i.d. draws from a
real measure `ν`. -/
def orderStatLaw {m : ℕ} (k : Fin m) (ν : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin m ↦ ν).map (TauCeti.orderStatistic k)

/-- Definitional equation for `orderStatLaw`. -/
theorem orderStatLaw_def {m : ℕ} (k : Fin m) (ν : Measure ℝ) :
    orderStatLaw k ν = (Measure.pi fun _ : Fin m ↦ ν).map (TauCeti.orderStatistic k) :=
  rfl

/-- The order-statistic law of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_orderStatLaw {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (k : Fin m) : IsProbabilityMeasure (orderStatLaw k ν) where
  measure_univ := by
    rw [orderStatLaw_def,
      Measure.map_apply_of_aemeasurable (TauCeti.measurable_orderStatistic k).aemeasurable
        MeasurableSet.univ]
    simp

/-- Expectation under `orderStatLaw` equals the product-measure integral of
`TauCeti.orderStatistic`. -/
theorem integral_orderStatLaw {m : ℕ} {ν : Measure ℝ} (k : Fin m) :
    ∫ x, x ∂orderStatLaw k ν =
      ∫ x : Fin m → ℝ, TauCeti.orderStatistic k x ∂(Measure.pi fun _ : Fin m ↦ ν) := by
  rw [orderStatLaw_def]
  exact integral_map (TauCeti.measurable_orderStatistic k).aemeasurable
    measurable_id.aestronglyMeasurable

/-- For an i.i.d. tuple `X : Fin m → Ω → ℝ` with common law `ν`, the expectation of
`TauCeti.orderStatistic k (fun i ↦ X i ω)` equals `∫ x, x ∂orderStatLaw k ν`. -/
theorem integral_orderStat_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ν : Measure ℝ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P) (k : Fin m) :
    ∫ ω, TauCeti.orderStatistic k (fun i ↦ X i ω) ∂P = ∫ x, x ∂orderStatLaw k ν := by
  have hpi : HasLaw (fun ω (i : Fin m) ↦ X i ω) (Measure.pi fun _ : Fin m ↦ ν) P :=
    hindep.hasLaw_pi hlaw
  rw [integral_orderStatLaw, ← hpi.map_eq,
    integral_map hpi.aemeasurable (TauCeti.measurable_orderStatistic k).aestronglyMeasurable]

/-! ### Population linear order-statistic inequality index `I_m` -/

/-- The population **linear order-statistic inequality index** (`\eqref{def-index}`):
`I_m(ν) = (1 / (m * μ)) * ∑_{k=0}^{m-1} a_k * 𝔼[X_{(k+1):m}]`, where `μ = ∫ x, x ∂ν`. -/
def linearOrderStatIndex {m : ℕ} (a : Fin m → ℝ) (ν : Measure ℝ) : ℝ :=
  (1 / ((m : ℝ) * ∫ x, x ∂ν)) * ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν

/-- Definitional equation for `linearOrderStatIndex`. -/
theorem linearOrderStatIndex_def {m : ℕ} (a : Fin m → ℝ) (ν : Measure ℝ) :
    linearOrderStatIndex a ν =
      (1 / ((m : ℝ) * ∫ x, x ∂ν)) * ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν :=
  rfl

/-- Evaluation lemma for `linearOrderStatIndex`. -/
@[simp]
theorem linearOrderStatIndex_apply {m : ℕ} (a : Fin m → ℝ) (ν : Measure ℝ) :
    linearOrderStatIndex a ν =
      (1 / ((m : ℝ) * ∫ x, x ∂ν)) * ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν :=
  rfl

/-- Random-variable form of `linearOrderStatIndex`, evaluated on the pushforward law `P.map X`. -/
def linearOrderStatIndexRV {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (a : Fin m → ℝ) (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  linearOrderStatIndex a (P.map X)

/-- Definitional equation for `linearOrderStatIndexRV`. -/
theorem linearOrderStatIndexRV_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (a : Fin m → ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    linearOrderStatIndexRV a X P = linearOrderStatIndex a (P.map X) :=
  rfl

/-- Evaluation lemma for `linearOrderStatIndexRV`. -/
@[simp]
theorem linearOrderStatIndexRV_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (a : Fin m → ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    linearOrderStatIndexRV a X P = linearOrderStatIndex a (P.map X) :=
  rfl

/-- Expressing `linearOrderStatIndexRV` via an explicit i.i.d. sample `X : Fin m → Ω → ℝ` with
common law `ν`. -/
theorem linearOrderStatIndexRV_eq_sum_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) {X : Fin m → Ω → ℝ} {ν : Measure ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P) :
    linearOrderStatIndexRV a (X ⟨0, hm⟩) P =
      (1 / ((m : ℝ) * ∫ ω, X ⟨0, hm⟩ ω ∂P)) *
        ∑ k : Fin m, a k * ∫ ω, TauCeti.orderStatistic k (fun i ↦ X i ω) ∂P := by
  have h0 := hlaw ⟨0, hm⟩
  have hint0 : ∫ x, x ∂P.map (X ⟨0, hm⟩) = ∫ ω, X ⟨0, hm⟩ ω ∂P :=
    integral_map h0.aemeasurable measurable_id.aestronglyMeasurable
  rw [linearOrderStatIndexRV_apply, linearOrderStatIndex_apply, hint0, h0.map_eq]
  refine congrArg (fun s : ℝ ↦ (1 / ((m : ℝ) * ∫ ω, X ⟨0, hm⟩ ω ∂P)) * s)
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_orderStat_iid hindep hlaw k]

/-! ### Special cases from Table 1 and Remark 1 -/

/-- Weights `a = (-1, 1)` for the classical Gini index (`m = 2`, Table 1). -/
def classicalGiniWeights : Fin 2 → ℝ :=
  ![-1, 1]

/-- Evaluation of `classicalGiniWeights`. -/
@[simp]
theorem classicalGiniWeights_apply (k : Fin 2) :
    classicalGiniWeights k = (![-1, 1] : Fin 2 → ℝ) k :=
  rfl

/-- The classical Gini weights satisfy the zero-sum condition. -/
theorem isZeroSumWeights_classicalGiniWeights : IsZeroSumWeights classicalGiniWeights := by
  simp [IsZeroSumWeights, classicalGiniWeights, Fin.sum_univ_two]

/-- For `m = 2`, `classicalGiniWeights` recovers `𝔼[X_{2:2} - X_{1:2}] / (2 μ)` and
`𝔼[|X₁ - X₂|] / (2 μ)` (Table 1, row 1). -/
theorem linearOrderStatIndex_classicalGiniWeights {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) :
    linearOrderStatIndex classicalGiniWeights ν =
      (∫ z : Fin 2 → ℝ, |z 0 - z 1| ∂(Measure.pi fun _ : Fin 2 ↦ ν)) /
        (2 * ∫ x, x ∂ν) := by
  let π := Measure.pi fun _ : Fin 2 ↦ ν
  have hcoord : ∀ j : Fin 2, Integrable (fun z : Fin 2 → ℝ ↦ z j) π := fun j ↦
    ((measurePreserving_eval (fun _ : Fin 2 ↦ ν) j).integrable_comp
      hint.aestronglyMeasurable).mpr hint
  have hmax : Integrable (fun z : Fin 2 → ℝ ↦ TauCeti.orderStatistic 1 z) π := by
    have h1 : (fun z : Fin 2 → ℝ ↦ TauCeti.orderStatistic 1 z) = fun z ↦ max (z 0) (z 1) := by
      ext z
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, TauCeti.orderStatistic_last]
      simp [Fin.univ_succ]
    rw [h1]
    exact (hcoord 0).sup (hcoord 1)
  have hmin : Integrable (fun z : Fin 2 → ℝ ↦ TauCeti.orderStatistic 0 z) π := by
    have h0 : (fun z : Fin 2 → ℝ ↦ TauCeti.orderStatistic 0 z) = fun z ↦ min (z 0) (z 1) := by
      ext z
      rw [TauCeti.orderStatistic_zero]
      simp [Fin.univ_succ]
    rw [h0]
    exact (hcoord 0).inf (hcoord 1)
  rw [linearOrderStatIndex_apply, Fin.sum_univ_two]
  simp only [classicalGiniWeights_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_one_mul, one_mul, integral_orderStatLaw, Nat.cast_ofNat, one_div]
  rw [← sub_eq_neg_add, ← integral_sub hmax hmin, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hlast : TauCeti.orderStatistic 1 z = max (z 0) (z 1) := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, TauCeti.orderStatistic_last]
    simp [Fin.univ_succ]
  have hzero : TauCeti.orderStatistic 0 z = min (z 0) (z 1) := by
    rw [TauCeti.orderStatistic_zero]
    simp [Fin.univ_succ]
  rw [hlast, hzero]
  rcases le_total (z 0) (z 1) with h | h
  · simp [sup_eq_right.mpr h, inf_eq_left.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]
  · simp [sup_eq_left.mpr h, inf_eq_right.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Weights for the `m`-th Gini index `IG_m` (`a_0 = -1`, `a_{m-1} = 1`, `0` otherwise;
Table 1, row 2). -/
def mthGiniWeights (m : ℕ) : Fin m → ℝ :=
  fun k ↦ if k.1 = 0 then -1 else if k.1 + 1 = m then 1 else 0

/-- Evaluation of `mthGiniWeights`. -/
@[simp]
theorem mthGiniWeights_apply (m : ℕ) (k : Fin m) :
    mthGiniWeights m k = if k.1 = 0 then -1 else if k.1 + 1 = m then 1 else 0 :=
  rfl

/-- For `m ≥ 2`, `mthGiniWeights m` has zero sum. -/
theorem isZeroSumWeights_mthGiniWeights {m : ℕ} (hm : 2 ≤ m) :
    IsZeroSumWeights (mthGiniWeights m) := by
  rw [isZeroSumWeights_iff]
  let i0 : Fin m := ⟨0, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hne : i0 ≠ ilast := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, ilast] at this
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ilast⟩)]
  have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin m)).erase i0).erase ilast,
      mthGiniWeights m x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    have hx0 : x.1 ≠ 0 := fun h ↦ hx.2 (Fin.ext h)
    have hxm : x.1 + 1 ≠ m := fun h ↦ hx.1 (Fin.ext (by dsimp [ilast]; omega))
    simp [mthGiniWeights_apply, hx0, hxm]
  rw [hrest]
  have h1 : ilast.1 ≠ 0 := by dsimp [ilast]; omega
  have h2 : ilast.1 + 1 = m := by dsimp [ilast]; omega
  simp [mthGiniWeights_apply, i0, h1, h2]

/-- Identity `linearOrderStatIndex (mthGiniWeights m) ν = (𝔼[X_{m:m}] - 𝔼[X_{1:m}]) / (m μ)`
(Table 1, row 2). -/
theorem linearOrderStatIndex_mthGiniWeights {m : ℕ} (hm : 2 ≤ m) (ν : Measure ℝ) :
    linearOrderStatIndex (mthGiniWeights m) ν =
      ((∫ x, x ∂orderStatLaw (⟨m - 1, by omega⟩ : Fin m) ν) -
        (∫ x, x ∂orderStatLaw (⟨0, by omega⟩ : Fin m) ν)) /
        ((m : ℝ) * ∫ x, x ∂ν) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hne : i0 ≠ ilast := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, ilast] at this
    omega
  rw [linearOrderStatIndex_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ilast⟩)]
  have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin m)).erase i0).erase ilast,
      mthGiniWeights m x * ∫ y, y ∂orderStatLaw x ν = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    have hx0 : x.1 ≠ 0 := fun h ↦ hx.2 (Fin.ext h)
    have hxm : x.1 + 1 ≠ m := fun h ↦ hx.1 (Fin.ext (by dsimp [ilast]; omega))
    simp [mthGiniWeights_apply, hx0, hxm]
  rw [hrest, add_zero]
  have h1 : ilast.1 ≠ 0 := by dsimp [ilast]; omega
  have h2 : ilast.1 + 1 = m := by dsimp [ilast]; omega
  simp only [mthGiniWeights_apply, i0, ↓reduceIte, h1, h2, neg_one_mul, one_mul, one_div]
  dsimp [ilast]
  ring

/-- Weights for the extended `m`-th Gini index `IG_m(j, k)` (`a_j = -1`, `a_k = 1`, `0` otherwise;
Table 1, row 3). -/
def extMthGiniWeights (m : ℕ) (j k : Fin m) : Fin m → ℝ :=
  fun i ↦ if i = j then -1 else if i = k then 1 else 0

/-- Evaluation of `extMthGiniWeights`. -/
@[simp]
theorem extMthGiniWeights_apply (m : ℕ) (j k i : Fin m) :
    extMthGiniWeights m j k i = if i = j then -1 else if i = k then 1 else 0 :=
  rfl

/-- For `j ≠ k`, `extMthGiniWeights m j k` has zero sum. -/
theorem isZeroSumWeights_extMthGiniWeights {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    IsZeroSumWeights (extMthGiniWeights m j k) := by
  rw [isZeroSumWeights_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin m)).erase j).erase k,
      extMthGiniWeights m j k x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    simp [extMthGiniWeights_apply, hx.1, hx.2]
  rw [hrest]
  simp [extMthGiniWeights_apply, hjk.symm]

/-- Identity `linearOrderStatIndex (extMthGiniWeights m j k) ν = (𝔼[X_{k:m}] - 𝔼[X_{j:m}]) / (m μ)`
for `j ≠ k` (Table 1, row 3). -/
theorem linearOrderStatIndex_extMthGiniWeights {m : ℕ} {j k : Fin m} (hjk : j ≠ k)
    (ν : Measure ℝ) :
    linearOrderStatIndex (extMthGiniWeights m j k) ν =
      ((∫ x, x ∂orderStatLaw k ν) - (∫ x, x ∂orderStatLaw j ν)) / ((m : ℝ) * ∫ x, x ∂ν) := by
  rw [linearOrderStatIndex_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin m)).erase j).erase k,
      extMthGiniWeights m j k x * ∫ y, y ∂orderStatLaw x ν = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    simp [extMthGiniWeights_apply, hx.1, hx.2]
  rw [hrest, add_zero]
  simp only [extMthGiniWeights_apply, ↓reduceIte, hjk.symm, neg_one_mul, one_mul, one_div]
  ring

/-- Corrected zero-sum weights for the integer-order S-Gini index `R_d` (`d ≥ 1`, Table 1 row 5):
`a_k = 1 - m * choose(m - (k + 1) + d - 1, m - (k + 1)) / choose(m + d - 1, m - 1)`. -/
def sGiniNatWeights (m d : ℕ) : Fin m → ℝ :=
  fun k ↦ 1 - (m : ℝ) *
    (Nat.choose (m - (k.1 + 1) + d - 1) (m - (k.1 + 1)) : ℝ) /
    (Nat.choose (m + d - 1) (m - 1) : ℝ)

/-- Evaluation of `sGiniNatWeights`. -/
@[simp]
theorem sGiniNatWeights_apply (m d : ℕ) (k : Fin m) :
    sGiniNatWeights m d k =
      1 - (m : ℝ) * (Nat.choose (m - (k.1 + 1) + d - 1) (m - (k.1 + 1)) : ℝ) /
        (Nat.choose (m + d - 1) (m - 1) : ℝ) :=
  rfl

/-- Hockey-stick binomial sum `∑_{r=0}^{m-1} choose(r + d - 1, r) = choose(m + d - 1, m - 1)`
for `m ≥ 1` and `d ≥ 1`. -/
private theorem sum_choose_add_sub_one {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∑ r ∈ Finset.range m, Nat.choose (r + d - 1) r = Nat.choose (m + d - 1) (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + d - 1 = (m + d - 1) + 1 := by omega
    have h2 : m + 1 - 1 = (m - 1) + 1 := by omega
    have h3 : (m - 1).succ = m := by omega
    rw [h1, h2, Nat.choose_succ_succ, h3]

/-- For `m ≥ 1` and `d ≥ 1`, `sGiniNatWeights m d` satisfies the zero-sum condition. -/
theorem isZeroSumWeights_sGiniNatWeights {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    IsZeroSumWeights (sGiniNatWeights m d) := by
  rw [isZeroSumWeights_iff]
  simp only [sGiniNatWeights_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum : ∑ k : Fin m, (Nat.choose (m - (k.1 + 1) + d - 1) (m - (k.1 + 1)) : ℝ) =
      (Nat.choose (m + d - 1) (m - 1) : ℝ) := by
    have hnat : ∑ k : Fin m, Nat.choose (m - (k.1 + 1) + d - 1) (m - (k.1 + 1)) =
        ∑ r ∈ Finset.range m, Nat.choose (r + d - 1) r := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
      have hrev : (Fin.revPerm k).1 = m - (k.1 + 1) := by
        simp [Fin.rev]
      rw [hrev]
    exact_mod_cast hnat.trans (sum_choose_add_sub_one hm hd)
  rw [hsum]
  have hpos : (Nat.choose (m + d - 1) (m - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m - 1 ≤ m + d - 1)).ne'
  field_simp [hpos]
  ring

/-- Weights `a_k = 1/m - δ_{k, 0}` for the lower extended Gini index `₁IG_m` (Remark 1). -/
def lowerExtGiniWeights (m : ℕ) : Fin m → ℝ :=
  fun k ↦ (1 / (m : ℝ)) - if k.1 = 0 then 1 else 0

/-- Evaluation of `lowerExtGiniWeights`. -/
@[simp]
theorem lowerExtGiniWeights_apply (m : ℕ) (k : Fin m) :
    lowerExtGiniWeights m k = (1 / (m : ℝ)) - if k.1 = 0 then 1 else 0 :=
  rfl

/-- Weights `a_k = δ_{k, m-1} - 1/m` for the upper extended Gini index `ᵐIG_m` (Remark 1). -/
def upperExtGiniWeights (m : ℕ) : Fin m → ℝ :=
  fun k ↦ (if k.1 + 1 = m then 1 else 0) - (1 / (m : ℝ))

/-- Evaluation of `upperExtGiniWeights`. -/
@[simp]
theorem upperExtGiniWeights_apply (m : ℕ) (k : Fin m) :
    upperExtGiniWeights m k = (if k.1 + 1 = m then 1 else 0) - (1 / (m : ℝ)) :=
  rfl

/-- Remark 1: `lowerExtGiniWeights m` yields `(μ - 𝔼[X_{1:m}]) / (m μ)` when
`∑_{k=0}^{m-1} 𝔼[X_{(k+1):m}] = m μ`. -/
theorem linearOrderStatIndex_lowerExtGiniWeights {m : ℕ} (hm : 1 ≤ m) {ν : Measure ℝ}
    (hsum : ∑ k : Fin m, ∫ x, x ∂orderStatLaw k ν = (m : ℝ) * ∫ x, x ∂ν) :
    linearOrderStatIndex (lowerExtGiniWeights m) ν =
      ((∫ x, x ∂ν) - (∫ x, x ∂orderStatLaw ⟨0, hm⟩ ν)) / ((m : ℝ) * ∫ x, x ∂ν) := by
  rw [linearOrderStatIndex_apply]
  let i0 : Fin m := ⟨0, hm⟩
  have h1 : ∑ k : Fin m, lowerExtGiniWeights m k * ∫ x, x ∂orderStatLaw k ν =
      (1 / (m : ℝ)) * ∑ k : Fin m, ∫ x, x ∂orderStatLaw k ν -
        ∫ x, x ∂orderStatLaw i0 ν := by
    simp only [lowerExtGiniWeights_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∑ x ∈ (Finset.univ : Finset (Fin m)).erase i0,
        (if x.1 = 0 then (1 : ℝ) else 0) * ∫ y, y ∂orderStatLaw x ν = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
      simp [hx0]
    rw [hrest, add_zero]
    simp [i0]
  rw [h1, hsum]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]
  ring

/-- Remark 1: `upperExtGiniWeights m` yields `(𝔼[X_{m:m}] - μ) / (m μ)` when
`∑_{k=0}^{m-1} 𝔼[X_{(k+1):m}] = m μ`. -/
theorem linearOrderStatIndex_upperExtGiniWeights {m : ℕ} (hm : 1 ≤ m) {ν : Measure ℝ}
    (hsum : ∑ k : Fin m, ∫ x, x ∂orderStatLaw k ν = (m : ℝ) * ∫ x, x ∂ν) :
    linearOrderStatIndex (upperExtGiniWeights m) ν =
      ((∫ x, x ∂orderStatLaw (⟨m - 1, by omega⟩ : Fin m) ν) - (∫ x, x ∂ν)) /
        ((m : ℝ) * ∫ x, x ∂ν) := by
  rw [linearOrderStatIndex_apply]
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have h1 : ∑ k : Fin m, upperExtGiniWeights m k * ∫ x, x ∂orderStatLaw k ν =
      (∫ x, x ∂orderStatLaw ilast ν) -
        (1 / (m : ℝ)) * ∑ k : Fin m, ∫ x, x ∂orderStatLaw k ν := by
    simp only [upperExtGiniWeights_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)]
    have hrest : ∑ x ∈ (Finset.univ : Finset (Fin m)).erase ilast,
        (if x.1 + 1 = m then (1 : ℝ) else 0) * ∫ y, y ∂orderStatLaw x ν = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxm : x.1 + 1 ≠ m := fun h ↦
        (Finset.mem_erase.mp hx).1 (Fin.ext (by dsimp [ilast]; omega))
      simp [hxm]
    rw [hrest, add_zero]
    have hlast : ilast.1 + 1 = m := by dsimp [ilast]; omega
    simp [hlast]
  rw [h1, hsum]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]
  ring

/-! ### Sample estimator `\hat{I}_m`, prefix maximum `X_{r:r}`, and bias `\Delta_{n,r}` -/

/-- The `k`-th order statistic (`0`-indexed) of the restriction of `x : Fin n → ℝ` to an
`m`-element subset `s ⊆ Fin n` ordered increasingly. -/
def subsampleOrderStat {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (k : Fin m) (x : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic k (fun i : Fin m ↦ x (s.orderEmbOfFin hs i))

/-- Definitional equation for `subsampleOrderStat`. -/
theorem subsampleOrderStat_def {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (k : Fin m) (x : Fin n → ℝ) :
    subsampleOrderStat s hs k x =
      TauCeti.orderStatistic k (fun i : Fin m ↦ x (s.orderEmbOfFin hs i)) :=
  rfl

/-- Measurability of `subsampleOrderStat s hs k`. -/
@[fun_prop]
theorem measurable_subsampleOrderStat {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (k : Fin m) : Measurable (subsampleOrderStat s hs k) := by
  unfold subsampleOrderStat
  exact (TauCeti.measurable_orderStatistic k).comp (by fun_prop)

/-- The sample mean `\overline{x} = (1 / n) \sum_{i=0}^{n-1} x_i`. -/
def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- Definitional equation for `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = (n : ℝ)⁻¹ * ∑ i : Fin n, x i :=
  rfl

/-- Evaluation lemma for `sampleMean`. -/
@[simp]
theorem sampleMean_apply {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = (n : ℝ)⁻¹ * ∑ i : Fin n, x i :=
  rfl

/-- Measurability of `sampleMean`. -/
@[fun_prop]
theorem measurable_sampleMean {n : ℕ} : Measurable (sampleMean (n := n)) := by
  unfold sampleMean
  fun_prop

/-- The U-statistic-type linear order-statistic inequality index estimator `\hat{I}_m`
(`\eqref{estimator}`): averages `\sum_{k} a_k X_{k:\mathbf{i}}` over all `m`-subsamples of
`Fin n` and divides by `m * \overline{x}` (yielding `0` when `\overline{x} = 0`). -/
def linearOrderStatEstimator {n m : ℕ} (a : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  ((Nat.choose n m : ℝ)⁻¹ *
      ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        ∑ k : Fin m, a k * subsampleOrderStat s.1 (Finset.mem_powersetCard.mp s.2).2 k x) /
    ((m : ℝ) * sampleMean x)

/-- Definitional equation for `linearOrderStatEstimator`. -/
theorem linearOrderStatEstimator_def {n m : ℕ} (a : Fin m → ℝ) (x : Fin n → ℝ) :
    linearOrderStatEstimator a x =
      ((Nat.choose n m : ℝ)⁻¹ *
          ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
            ∑ k : Fin m, a k * subsampleOrderStat s.1 (Finset.mem_powersetCard.mp s.2).2 k x) /
        ((m : ℝ) * sampleMean x) :=
  rfl

/-- Measurability of `linearOrderStatEstimator a`. -/
@[fun_prop]
theorem measurable_linearOrderStatEstimator {n m : ℕ} (a : Fin m → ℝ) :
    Measurable (linearOrderStatEstimator (n := n) a) := by
  unfold linearOrderStatEstimator
  fun_prop

/-- The prefix maximum `X_{r:r} = max {x_0, ..., x_{r-1}}` for `1 ≤ r ≤ n` (totalized to `0`
otherwise). -/
def prefixMax {n : ℕ} (r : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hr : 0 < r ∧ r ≤ n then
    TauCeti.orderStatistic ⟨r - 1, by omega⟩
      (fun i : Fin r ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hr.2⟩)
  else 0

/-- For `1 ≤ r ≤ n`, `prefixMax r x` equals `sup'` over `Fin r`. -/
theorem prefixMax_eq_sup' {n r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) (x : Fin n → ℝ) :
    prefixMax r x =
      (Finset.univ : Finset (Fin r)).sup' ⟨⟨0, hr0⟩, Finset.mem_univ _⟩
        (fun i : Fin r ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩) := by
  cases r with
  | zero => omega
  | succ r' =>
    have hr : 0 < r' + 1 ∧ r' + 1 ≤ n := ⟨hr0, hrn⟩
    rw [prefixMax, dite_eq_left hr]
    exact TauCeti.orderStatistic_last _

/-- Measurability of `prefixMax r`. -/
@[fun_prop]
theorem measurable_prefixMax {n : ℕ} (r : ℕ) : Measurable (prefixMax (n := n) r) := by
  unfold prefixMax
  split_ifs with hr
  · exact (TauCeti.measurable_orderStatistic _).comp (by fun_prop)
  · exact measurable_const

/-- For `1 ≤ r ≤ n` and nonnegative coordinates `0 ≤ x i`, `0 ≤ prefixMax r x`. -/
theorem prefixMax_nonneg {n r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ prefixMax r x := by
  rw [prefixMax_eq_sup' hr0 hrn]
  exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, hr0⟩ : Fin r)) (hx _)

/-- For `1 ≤ r ≤ n` and nonnegative coordinates `0 ≤ x i`, `prefixMax r x ≤ ∑ i, x i`. -/
theorem prefixMax_le_sum {n r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : prefixMax r x ≤ ∑ i : Fin n, x i := by
  rw [prefixMax_eq_sup' hr0 hrn]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  exact Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ _)

/-- For `1 ≤ r ≤ n` and nonnegative coordinates `0 ≤ x i`, `prefixMax r x / sampleMean x ≤ n`. -/
theorem prefixMax_div_sampleMean_le {n r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : prefixMax r x / sampleMean x ≤ (n : ℝ) := by
  rw [sampleMean_apply]
  have hsum : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx i
  rcases eq_or_lt_of_le hsum with h0 | hpos
  · simp [← h0]
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hr0 hrn)
    have hmean : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, x i := mul_pos (inv_pos.mpr hn) hpos
    rw [div_le_iff₀ hmean]
    calc
      prefixMax r x ≤ ∑ i : Fin n, x i := prefixMax_le_sum hr0 hrn hx
      _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

/-- The finite-sample bias `Bias(\hat{I}_m, I_m) = 𝔼[\hat{I}_m] - I_m` (Corollary 3). -/
def linearOrderStatBias {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (a : Fin m → ℝ) (P : Measure Ω) (X : Fin n → Ω → ℝ) (ν : Measure ℝ) : ℝ :=
  (∫ ω, linearOrderStatEstimator a (fun i ↦ X i ω) ∂P) - linearOrderStatIndex a ν

/-- Definitional equation for `linearOrderStatBias`. -/
theorem linearOrderStatBias_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (a : Fin m → ℝ) (P : Measure Ω) (X : Fin n → Ω → ℝ) (ν : Measure ℝ) :
    linearOrderStatBias a P X ν =
      (∫ ω, linearOrderStatEstimator a (fun i ↦ X i ω) ∂P) - linearOrderStatIndex a ν :=
  rfl

/-- Evaluation lemma for `linearOrderStatBias`. -/
@[simp]
theorem linearOrderStatBias_apply {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (a : Fin m → ℝ) (P : Measure Ω) (X : Fin n → Ω → ℝ) (ν : Measure ℝ) :
    linearOrderStatBias a P X ν =
      (∫ ω, linearOrderStatEstimator a (fun i ↦ X i ω) ∂P) - linearOrderStatIndex a ν :=
  rfl

/-- The rank-level normalization discrepancy factor `\Delta_{n,r}` (`\eqref{def-delta}`):
`\Delta_{n,r} = 𝔼[X_{r:r} / \overline{X}] - 𝔼[X_{r:r}] / μ`. -/
def biasRankFactor {Ω : Type*} [MeasurableSpace Ω] (n r : ℕ)
    (P : Measure Ω) (X : Fin n → Ω → ℝ) (ν : Measure ℝ) : ℝ :=
  (∫ ω, prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω) ∂P) -
    (∫ y : Fin n → ℝ, prefixMax r y ∂(Measure.pi fun _ : Fin n ↦ ν)) / (∫ x, x ∂ν)

/-- Definitional equation for `biasRankFactor`. -/
theorem biasRankFactor_def {Ω : Type*} [MeasurableSpace Ω] (n r : ℕ)
    (P : Measure Ω) (X : Fin n → Ω → ℝ) (ν : Measure ℝ) :
    biasRankFactor n r P X ν =
      (∫ ω, prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω) ∂P) -
        (∫ y : Fin n → ℝ, prefixMax r y ∂(Measure.pi fun _ : Fin n ↦ ν)) / (∫ x, x ∂ν) :=
  rfl

/-- Evaluation lemma for `biasRankFactor`. -/
@[simp]
theorem biasRankFactor_apply {Ω : Type*} [MeasurableSpace Ω] (n r : ℕ)
    (P : Measure Ω) (X : Fin n → Ω → ℝ) (ν : Measure ℝ) :
    biasRankFactor n r P X ν =
      (∫ ω, prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω) ∂P) -
        (∫ y : Fin n → ℝ, prefixMax r y ∂(Measure.pi fun _ : Fin n ↦ ν)) / (∫ x, x ∂ν) :=
  rfl

/-- For `1 ≤ r ≤ n` and a probability measure `ν`, the product-measure integral of `prefixMax r`
over `Fin n → ℝ` coincides with the `r`-sample maximum expectation
`∫ x, x ∂orderStatLaw ⟨r - 1, _⟩ ν`. -/
theorem integral_prefixMax_pi {n r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    (∫ y : Fin n → ℝ, prefixMax r y ∂(Measure.pi fun _ : Fin n ↦ ν)) =
      ∫ x, x ∂orderStatLaw ⟨r - 1, Nat.sub_lt hr0 (le_refl 1)⟩ ν := by
  have hr : 0 < r ∧ r ≤ n := ⟨hr0, hrn⟩
  rw [integral_orderStatLaw]
  let emb : Fin r ↪ Fin n := ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩,
    fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  have hproj := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ ν) emb
  rw [← hproj.map_eq, integral_map hproj.aemeasurable
    (TauCeti.measurable_orderStatistic _).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [prefixMax, dite_eq_left hr]
  rfl

end Papers.arxiv_2602_14861
