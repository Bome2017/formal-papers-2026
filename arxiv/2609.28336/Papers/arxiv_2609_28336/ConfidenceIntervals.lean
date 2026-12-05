module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_28336.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Confidence Intervals, Randomized Intervals, and Minimax Length

This module defines extended-real confidence intervals and minimax quantile lengths from Sections 2,
3, and Appendix C.1 of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- `intervalSet`, `intervalLength`: extended-real intervals $[l, u] \cap \mathbb{R}$ and their
  length `Metric.ediam (intervalSet l u) : ℝ≥0∞`, together with exact case evaluation,
  monotonicity, intersection bounds, and measurability.
- `ConfidenceInterval`, `RandConfidenceInterval`, `PointEstimator`: measurable confidence intervals,
  randomized confidence intervals (used in the causal reduction of Section 4), and measurable point
  estimators on $\mathbb{R}_\star^n$.
- `ciClassGaussian`, `ciClassGaussianRand`, `minimaxLengthGaussian`, `minimaxLengthGaussianRand`,
  `minimaxEstQuantile`: Gaussian adaptive confidence interval classes and minimax quantile lengths
  `eq:minimax-quantile-gaussian` and `L_est`.
- `ciClassNonparam`, `ciClassNonparamRand`, `minimaxLengthNonparam`, `minimaxLengthNonparamRand`:
  nonparametric adaptive confidence interval classes and minimax quantile lengths (Section 3).
- `epsSet`, `epsPrimeSet`, `epsFull`: contamination parameter sets $\mathcal{E}_{n,\alpha}$,
  $\mathcal{E}_n'$, and $\mathcal{E}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Extended-Real Intervals and Length -/

section IntervalLength

/-- Subset of `ℝ` determined by extended-real endpoints `l` and `u`. -/
def intervalSet (l u : EReal) : Set ℝ :=
  {x : ℝ | l ≤ (x : EReal) ∧ (x : EReal) ≤ u}

/-- Extended nonnegative length of the interval `[l, u] ∩ ℝ`, given by `Metric.ediam`. -/
def intervalLength (l u : EReal) : ℝ≥0∞ :=
  Metric.ediam (intervalSet l u)

@[simp]
lemma mem_intervalSet_iff {l u : EReal} {x : ℝ} :
    x ∈ intervalSet l u ↔ l ≤ (x : EReal) ∧ (x : EReal) ≤ u :=
  Iff.rfl

lemma intervalSet_coe_coe (a b : ℝ) :
    intervalSet (a : EReal) (b : EReal) = Set.Icc a b := by
  ext x
  simp [intervalSet, EReal.coe_le_coe_iff]

lemma intervalSet_bot_coe (b : ℝ) :
    intervalSet ⊥ (b : EReal) = Set.Iic b := by
  ext x
  simp [intervalSet, EReal.coe_le_coe_iff]

lemma intervalSet_coe_top (a : ℝ) :
    intervalSet (a : EReal) ⊤ = Set.Ici a := by
  ext x
  simp [intervalSet, EReal.coe_le_coe_iff]

lemma intervalSet_bot_top :
    intervalSet ⊥ ⊤ = Set.univ := by
  ext x
  simp [intervalSet]

lemma intervalSet_top_left (u : EReal) :
    intervalSet ⊤ u = ∅ := by
  ext x
  simp only [mem_intervalSet_iff, top_le_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hx ↦ absurd hx (EReal.coe_lt_top x).ne

lemma intervalSet_bot_right (l : EReal) :
    intervalSet l ⊥ = ∅ := by
  ext x
  simp only [mem_intervalSet_iff, le_bot_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hx
  exact (EReal.bot_lt_coe x).ne' hx

lemma intervalSet_inter (l₁ u₁ l₂ u₂ : EReal) :
    intervalSet (max l₁ l₂) (min u₁ u₂) = intervalSet l₁ u₁ ∩ intervalSet l₂ u₂ := by
  ext x
  simp only [mem_intervalSet_iff, max_le_iff, le_min_iff, Set.mem_inter_iff]
  tauto

lemma intervalSet_mono {l₁ u₁ l₂ u₂ : EReal} (hl : l₂ ≤ l₁) (hu : u₁ ≤ u₂) :
    intervalSet l₁ u₁ ⊆ intervalSet l₂ u₂ := fun _ hx ↦
  ⟨hl.trans hx.1, hx.2.trans hu⟩

lemma intervalSet_of_gt {l u : EReal} (h : u < l) : intervalSet l u = ∅ := by
  ext x
  simp only [mem_intervalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  exact absurd (h1.trans h2) (not_le.mpr h)

@[simp]
lemma intervalLength_coe_coe (a b : ℝ) :
    intervalLength (a : EReal) (b : EReal) = ENNReal.ofReal (b - a) := by
  rw [intervalLength, intervalSet_coe_coe, Real.ediam_Icc]

@[simp]
lemma intervalLength_top_left (u : EReal) : intervalLength ⊤ u = 0 := by
  rw [intervalLength, intervalSet_top_left, Metric.ediam_empty]

@[simp]
lemma intervalLength_bot_right (l : EReal) : intervalLength l ⊥ = 0 := by
  rw [intervalLength, intervalSet_bot_right, Metric.ediam_empty]

@[simp]
lemma intervalLength_bot_coe (b : ℝ) : intervalLength ⊥ (b : EReal) = ⊤ := by
  rw [intervalLength, intervalSet_bot_coe, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  let a : ℝ := b - (c : ℝ)
  have hmem_a : a ∈ Set.Iic b := by
    simp only [a, Set.mem_Iic, sub_le_self_iff]
    exact NNReal.coe_nonneg c
  have hmem_b : b ∈ Set.Iic b := Set.mem_Iic.mpr le_rfl
  calc
    (c : ℝ≥0∞) = ENNReal.ofReal (b - a) := by simp [a]
    _ = edist b a := by rw [edist_dist, Real.dist_eq, abs_of_nonneg (by simp [a])]
    _ ≤ Metric.ediam (Set.Iic b) := Metric.edist_le_ediam_of_mem hmem_b hmem_a

@[simp]
lemma intervalLength_coe_top (a : ℝ) : intervalLength (a : EReal) ⊤ = ⊤ := by
  rw [intervalLength, intervalSet_coe_top, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  let b : ℝ := a + (c : ℝ)
  have hmem_a : a ∈ Set.Ici a := Set.mem_Ici.mpr le_rfl
  have hmem_b : b ∈ Set.Ici a := by
    simp only [b, Set.mem_Ici, le_add_iff_nonneg_right]
    exact NNReal.coe_nonneg c
  calc
    (c : ℝ≥0∞) = ENNReal.ofReal (b - a) := by simp [b]
    _ = edist b a := by rw [edist_dist, Real.dist_eq, abs_of_nonneg (by simp [b])]
    _ ≤ Metric.ediam (Set.Ici a) := Metric.edist_le_ediam_of_mem hmem_b hmem_a

@[simp]
lemma intervalLength_bot_top : intervalLength ⊥ ⊤ = ⊤ := by
  rw [eq_top_iff]
  calc
    ⊤ = intervalLength ⊥ ((0 : ℝ) : EReal) := (intervalLength_bot_coe 0).symm
    _ ≤ intervalLength ⊥ ⊤ :=
      Metric.ediam_mono (intervalSet_mono le_rfl le_top)

lemma intervalLength_mono {l₁ u₁ l₂ u₂ : EReal} (hl : l₂ ≤ l₁) (hu : u₁ ≤ u₂) :
    intervalLength l₁ u₁ ≤ intervalLength l₂ u₂ :=
  Metric.ediam_mono (intervalSet_mono hl hu)

lemma intervalLength_of_gt {l u : EReal} (h : u < l) : intervalLength l u = 0 := by
  rw [intervalLength, intervalSet_of_gt h, Metric.ediam_empty]

lemma le_intervalLength_of_mem {l u : EReal} {x y : ℝ}
    (hx : x ∈ intervalSet l u) (hy : y ∈ intervalSet l u) :
    ENNReal.ofReal |x - y| ≤ intervalLength l u := by
  rw [intervalLength, ← Real.dist_eq, ← edist_dist]
  exact Metric.edist_le_ediam_of_mem hx hy

lemma intervalLength_eq_piecewise (l u : EReal) :
    intervalLength l u =
      if l = ⊤ ∨ u = ⊥ then 0
      else if l = ⊥ ∨ u = ⊤ then ⊤
      else ENNReal.ofReal (u.toReal - l.toReal) := by
  induction l using EReal.rec with
  | bot =>
    induction u using EReal.rec with
    | bot => simp
    | coe b => simp
    | top => simp
  | coe a =>
    induction u using EReal.rec with
    | bot => simp
    | coe b => simp
    | top => simp
  | top =>
    induction u using EReal.rec with
    | bot => simp
    | coe b => simp
    | top => simp

lemma measurable_intervalLength :
    Measurable (fun p : EReal × EReal ↦ intervalLength p.1 p.2) := by
  refine EReal.measurable_of_real_real ?_ ?_ ?_ ?_ ?_
  · have heq : (fun p : ℝ × ℝ ↦ intervalLength (p.1 : EReal) (p.2 : EReal)) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 - p.1) := by
      ext p; simp
    rw [heq]
    exact (measurable_snd.sub measurable_fst).ennreal_ofReal
  · have heq : (fun r : ℝ ↦ intervalLength ⊥ (r : EReal)) = fun _ ↦ ⊤ := by
      ext r; simp
    rw [heq]
    exact measurable_const
  · have heq : (fun r : ℝ ↦ intervalLength ⊤ (r : EReal)) = fun _ ↦ 0 := by
      ext r; simp
    rw [heq]
    exact measurable_const
  · have heq : (fun r : ℝ ↦ intervalLength (r : EReal) ⊥) = fun _ ↦ 0 := by
      ext r; simp
    rw [heq]
    exact measurable_const
  · have heq : (fun r : ℝ ↦ intervalLength (r : EReal) ⊤) = fun _ ↦ ⊤ := by
      ext r; simp
    rw [heq]
    exact measurable_const

lemma intervalLength_sub_interval {a₁ b₁ a₀ b₀ : ℝ} :
    intervalLength ((a₁ - b₀ : ℝ) : EReal) ((b₁ - a₀ : ℝ) : EReal) ≤
      intervalLength (a₁ : EReal) (b₁ : EReal) + intervalLength (a₀ : EReal) (b₀ : EReal) := by
  simp only [intervalLength_coe_coe]
  rw [show b₁ - a₀ - (a₁ - b₀) = (b₁ - a₁) + (b₀ - a₀) by ring]
  exact ENNReal.ofReal_add_le

end IntervalLength

/-! ### Confidence Intervals, Randomized Intervals, and Point Estimators -/

section ClassesAndMinimax

/-- A Borel measurable confidence interval on `Fin n → RStar` with extended-real endpoints. -/
structure ConfidenceInterval (n : ℕ) where
  /-- Lower endpoint of the confidence interval. -/
  lower : (Fin n → RStar) → EReal
  /-- Upper endpoint of the confidence interval. -/
  upper : (Fin n → RStar) → EReal
  /-- Measurability of the lower endpoint. -/
  measurable_lower : Measurable lower
  /-- Measurability of the upper endpoint. -/
  measurable_upper : Measurable upper

namespace ConfidenceInterval

variable {n : ℕ}

/-- The real interval `[ci.lower z, ci.upper z] ∩ ℝ`. -/
def set (ci : ConfidenceInterval n) (z : Fin n → RStar) : Set ℝ :=
  intervalSet (ci.lower z) (ci.upper z)

/-- The extended length `|ci(z)|` in `ℝ≥0∞`. -/
def length (ci : ConfidenceInterval n) (z : Fin n → RStar) : ℝ≥0∞ :=
  intervalLength (ci.lower z) (ci.upper z)

lemma measurable_length (ci : ConfidenceInterval n) : Measurable ci.length :=
  measurable_intervalLength.comp (ci.measurable_lower.prodMk ci.measurable_upper)

lemma measurableSet_mem (ci : ConfidenceInterval n) (θ : ℝ) :
    MeasurableSet {z : Fin n → RStar | θ ∈ ci.set z} :=
  (ci.measurable_lower measurableSet_Iic).inter (ci.measurable_upper measurableSet_Ici)

lemma measurableSet_not_mem (ci : ConfidenceInterval n) (θ : ℝ) :
    MeasurableSet {z : Fin n → RStar | θ ∉ ci.set z} :=
  (ci.measurableSet_mem θ).compl

lemma measurableSet_length_ge (ci : ConfidenceInterval n) (r : ℝ) :
    MeasurableSet {z : Fin n → RStar | ENNReal.ofReal r ≤ ci.length z} :=
  ci.measurable_length measurableSet_Ici

/-- Pointwise intersection of two confidence intervals. -/
def inter (ci₁ ci₂ : ConfidenceInterval n) : ConfidenceInterval n where
  lower z := max (ci₁.lower z) (ci₂.lower z)
  upper z := min (ci₁.upper z) (ci₂.upper z)
  measurable_lower := ci₁.measurable_lower.max ci₂.measurable_lower
  measurable_upper := ci₁.measurable_upper.min ci₂.measurable_upper

lemma inter_set (ci₁ ci₂ : ConfidenceInterval n) (z : Fin n → RStar) :
    (ci₁.inter ci₂).set z = ci₁.set z ∩ ci₂.set z :=
  intervalSet_inter (ci₁.lower z) (ci₁.upper z) (ci₂.lower z) (ci₂.upper z)

lemma inter_length_le_left (ci₁ ci₂ : ConfidenceInterval n) (z : Fin n → RStar) :
    (ci₁.inter ci₂).length z ≤ ci₁.length z :=
  intervalLength_mono (le_max_left _ _) (min_le_left _ _)

lemma inter_length_le_right (ci₁ ci₂ : ConfidenceInterval n) (z : Fin n → RStar) :
    (ci₁.inter ci₂).length z ≤ ci₂.length z :=
  intervalLength_mono (le_max_right _ _) (min_le_right _ _)

end ConfidenceInterval

/-- A randomized Borel measurable confidence interval on `Fin n → RStar`, using an independent
auxiliary probability space `(Aux, auxMeasure)`. -/
structure RandConfidenceInterval (n : ℕ) where
  /-- Auxiliary probability space supplying external randomness. -/
  Aux : Type
  /-- Measurable space instance on `Aux`. -/
  instMeas : MeasurableSpace Aux
  /-- Probability law of the external randomness. -/
  auxMeasure : Measure Aux
  /-- Proof that `auxMeasure` is a probability measure. -/
  isProb : IsProbabilityMeasure auxMeasure
  /-- Lower endpoint as a jointly measurable function of `(ω, z)`. -/
  lower : Aux → (Fin n → RStar) → EReal
  /-- Upper endpoint as a jointly measurable function of `(ω, z)`. -/
  upper : Aux → (Fin n → RStar) → EReal
  /-- Joint measurability of `lower`. -/
  measurable_lower : @Measurable (Aux × (Fin n → RStar)) EReal
    (@MeasurableSpace.prod Aux (Fin n → RStar) instMeas inferInstance) inferInstance
    (Function.uncurry lower)
  /-- Joint measurability of `upper`. -/
  measurable_upper : @Measurable (Aux × (Fin n → RStar)) EReal
    (@MeasurableSpace.prod Aux (Fin n → RStar) instMeas inferInstance) inferInstance
    (Function.uncurry upper)

namespace RandConfidenceInterval

variable {n : ℕ}

/-- Auxiliary measurable space instance on `ci.Aux`. -/
instance instMeasurableSpaceAux (ci : RandConfidenceInterval n) :
    MeasurableSpace ci.Aux := ci.instMeas

/-- Auxiliary probability measure instance on `ci.auxMeasure`. -/
instance instIsProbabilityMeasureAux (ci : RandConfidenceInterval n) :
    IsProbabilityMeasure ci.auxMeasure := ci.isProb

/-- Real interval at auxiliary seed `ω` and data `z`. -/
def set (ci : RandConfidenceInterval n) (ω : ci.Aux) (z : Fin n → RStar) : Set ℝ :=
  intervalSet (ci.lower ω z) (ci.upper ω z)

/-- Extended length at auxiliary seed `ω` and data `z`. -/
def length (ci : RandConfidenceInterval n) (ω : ci.Aux) (z : Fin n → RStar) : ℝ≥0∞ :=
  intervalLength (ci.lower ω z) (ci.upper ω z)

/-- Deterministic slice at fixed auxiliary seed `ω : ci.Aux`. -/
def slice (ci : RandConfidenceInterval n) (ω : ci.Aux) : ConfidenceInterval n where
  lower := ci.lower ω
  upper := ci.upper ω
  measurable_lower := ci.measurable_lower.comp (measurable_const.prodMk measurable_id)
  measurable_upper := ci.measurable_upper.comp (measurable_const.prodMk measurable_id)

lemma measurableSet_mem_prod (ci : RandConfidenceInterval n) (θ : ℝ) :
    MeasurableSet {p : ci.Aux × (Fin n → RStar) | θ ∈ ci.set p.1 p.2} :=
  (ci.measurable_lower measurableSet_Iic).inter (ci.measurable_upper measurableSet_Ici)

lemma measurableSet_length_ge_prod (ci : RandConfidenceInterval n) (r : ℝ) :
    MeasurableSet {p : ci.Aux × (Fin n → RStar) | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
  have hmlen : Measurable (fun p : ci.Aux × (Fin n → RStar) ↦ ci.length p.1 p.2) :=
    measurable_intervalLength.comp (ci.measurable_lower.prodMk ci.measurable_upper)
  exact hmlen measurableSet_Ici

/-- Joint product probability measure `(auxMeasure ⊗ M^⊗n)` on `Aux × (Fin n → RStar)`. -/
def jointMeasure (ci : RandConfidenceInterval n) (M : Measure RStar) :
    Measure (ci.Aux × (Fin n → RStar)) :=
  ci.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ M)

lemma covProb_eq_lintegral (ci : RandConfidenceInterval n) (M : Measure RStar)
    [IsProbabilityMeasure M] (θ : ℝ) :
    ci.jointMeasure M {p | θ ∈ ci.set p.1 p.2} =
      ∫⁻ ω, (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ci.slice ω).set z} ∂ci.auxMeasure := by
  rw [jointMeasure, Measure.prod_apply (ci.measurableSet_mem_prod θ)]
  rfl

lemma miscovProb_eq_lintegral (ci : RandConfidenceInterval n) (M : Measure RStar)
    [IsProbabilityMeasure M] (θ : ℝ) :
    ci.jointMeasure M {p | θ ∉ ci.set p.1 p.2} =
      ∫⁻ ω, (Measure.pi fun _ : Fin n ↦ M) {z | θ ∉ (ci.slice ω).set z} ∂ci.auxMeasure := by
  have hm : MeasurableSet {p : ci.Aux × (Fin n → RStar) | θ ∉ ci.set p.1 p.2} :=
    (ci.measurableSet_mem_prod θ).compl
  rw [jointMeasure, Measure.prod_apply hm]
  rfl

lemma lenGeProb_eq_lintegral (ci : RandConfidenceInterval n) (M : Measure RStar)
    [IsProbabilityMeasure M] (r : ℝ) :
    ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} =
      ∫⁻ ω, (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ (ci.slice ω).length z}
        ∂ci.auxMeasure := by
  rw [jointMeasure, Measure.prod_apply (ci.measurableSet_length_ge_prod r)]
  rfl

end RandConfidenceInterval

/-- Embed a deterministic confidence interval into `RandConfidenceInterval n` using `Unit`. -/
def ConfidenceInterval.toRand {n : ℕ} (ci : ConfidenceInterval n) : RandConfidenceInterval n where
  Aux := Unit
  instMeas := inferInstance
  auxMeasure := Measure.dirac ()
  isProb := inferInstance
  lower _ := ci.lower
  upper _ := ci.upper
  measurable_lower := ci.measurable_lower.comp measurable_snd
  measurable_upper := ci.measurable_upper.comp measurable_snd

lemma ConfidenceInterval.toRand_covProb {n : ℕ} (ci : ConfidenceInterval n)
    (M : Measure RStar) [IsProbabilityMeasure M] (θ : ℝ) :
    ci.toRand.jointMeasure M {p | θ ∈ ci.toRand.set p.1 p.2} =
      (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ ci.set z} := by
  rw [RandConfidenceInterval.covProb_eq_lintegral]
  have hconst : (fun ω : ci.toRand.Aux ↦
      (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ci.toRand.slice ω).set z}) =
      fun _ ↦ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ ci.set z} := rfl
  rw [hconst, lintegral_const, measure_univ, mul_one]

lemma ConfidenceInterval.toRand_lenGeProb {n : ℕ} (ci : ConfidenceInterval n)
    (M : Measure RStar) [IsProbabilityMeasure M] (r : ℝ) :
    ci.toRand.jointMeasure M {p | ENNReal.ofReal r ≤ ci.toRand.length p.1 p.2} =
      (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z} := by
  rw [RandConfidenceInterval.lenGeProb_eq_lintegral]
  have hconst : (fun ω : ci.toRand.Aux ↦
      (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ (ci.toRand.slice ω).length z}) =
      fun _ ↦ (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z} := rfl
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- Borel measurable point estimator $\hat{\theta} : \mathbb{R}_\star^n \to \mathbb{R}$. -/
structure PointEstimator (n : ℕ) where
  /-- Estimator map. -/
  est : (Fin n → RStar) → ℝ
  /-- Measurability of the estimator. -/
  measurable_est : Measurable est

/-! ### Contamination Parameter Sets and Minimax Quantiles -/

/-- The adaptive contamination parameter set
$\mathcal{E}_{n,\alpha} = \{(\epsilon_1, \epsilon_2) \in [0, 1]^2 : \epsilon_1 + \epsilon_2 \le
1 - 4\log_2(24/\alpha)/n\}$. -/
def epsSet (n : ℕ) (α : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 - 4 * Real.logb 2 (24 / α) / n}

/-- The lower-bound contamination parameter set
$\mathcal{E}_n' = \{(\epsilon_1, \epsilon_2) \in [0, 1]^2 : \epsilon_1 + \epsilon_2 \le
1 - 1/(2n)\}$. -/
def epsPrimeSet (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 - 1 / (2 * n)}

/-- The full valid contamination parameter triangle
$\mathcal{E} = \{(\epsilon_1, \epsilon_2) \in [0, 1]^2 : \epsilon_1 + \epsilon_2 \le 1\}$. -/
def epsFull : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma epsSet_subset_epsPrimeSet {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    epsSet n α ⊆ epsPrimeSet n := by
  rintro ⟨ε₁, ε₂⟩ ⟨h1, h2, h12⟩
  refine ⟨h1, h2, h12.trans ?_⟩
  have h24 : (24 : ℝ) ≤ 24 / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have h24gt : (2 : ℝ) ^ (4 : ℝ) ≤ 24 / α := by norm_num; linarith
  have hlog : 4 ≤ Real.logb 2 (24 / α) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr h24gt
  have hn0 : (0 : ℝ) < n := by positivity
  rw [sub_le_sub_iff_left, show (1 : ℝ) / (2 * n) = (1 / 2 : ℝ) / n by ring]
  exact div_le_div_of_nonneg_right (by linarith) hn0.le

lemma epsPrimeSet_subset_epsFull {n : ℕ} : epsPrimeSet n ⊆ epsFull := by
  rintro ⟨ε₁, ε₂⟩ ⟨h1, h2, h12⟩
  refine ⟨h1, h2, h12.trans ?_⟩
  have hnn : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  linarith

/-- Probability-measure instance for the canonical Gaussian carrier `normalDist θ σ`. -/
instance instIsProbabilityMeasureNormalDist (θ σ : ℝ) :
    IsProbabilityMeasure (normalDist θ σ) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩

/-- Gaussian class $\widehat{\mathcal{CI}}_{n,\alpha}(\mathcal{S}, \mathcal{E})$ of confidence
intervals with uniform coverage at least $1 - \alpha$ across $\sigma \in \mathcal{S}$ and
$(\epsilon_1, \epsilon_2) \in \mathcal{E}$. -/
def ciClassGaussian (n : ℕ) (α : ℝ) (S : Set ℝ) (E : Set (ℝ × ℝ)) :
    Set (ConfidenceInterval n) :=
  {ci | ∀ θ : ℝ, ∀ σ ∈ S, ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
    ∀ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
      ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ ci.set z}}

/-- Randomized Gaussian class $\widehat{\mathcal{CI}}^{\mathrm{rand}}_{n,\alpha}(\mathcal{S},
\mathcal{E})$. -/
def ciClassGaussianRand (n : ℕ) (α : ℝ) (S : Set ℝ) (E : Set (ℝ × ℝ)) :
    Set (RandConfidenceInterval n) :=
  {ci | ∀ θ : ℝ, ∀ σ ∈ S, ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
    ∀ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
      ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | θ ∈ ci.set p.1 p.2}}

lemma toRand_mem_ciClassGaussianRand {n : ℕ} {α : ℝ} {S : Set ℝ} {E : Set (ℝ × ℝ)}
    {ci : ConfidenceInterval n} (hci : ci ∈ ciClassGaussian n α S E) :
    ci.toRand ∈ ciClassGaussianRand n α S E := by
  intro θ σ hσ ε₁ ε₂ hε M hM
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  rw [ci.toRand_covProb M θ]
  exact hci θ σ hσ ε₁ ε₂ hε M hM

/-- Gaussian minimax quantile length $L_{n,\sigma,\epsilon_1,\epsilon_2}(\widehat{\mathcal{CI}})$
in $\mathbb{R}_{\ge 0}^\infty$ (`eq:minimax-quantile-gaussian`). -/
def minimaxLengthGaussian (n : ℕ) (α : ℝ) (C : Set (ConfidenceInterval n))
    (σ ε₁ ε₂ : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧
    (⨅ ci ∈ C, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
      (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z}) ≤
    ENNReal.ofReal α}, ENNReal.ofReal r

/-- Randomized Gaussian minimax quantile length. -/
def minimaxLengthGaussianRand (n : ℕ) (α : ℝ) (C : Set (RandConfidenceInterval n))
    (σ ε₁ ε₂ : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧
    (⨅ ci ∈ C, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
      ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) ≤
    ENNReal.ofReal α}, ENNReal.ofReal r

lemma minimaxLengthGaussianRand_le {n : ℕ} {α : ℝ} {S : Set ℝ} {E : Set (ℝ × ℝ)}
    (σ ε₁ ε₂ : ℝ) :
    minimaxLengthGaussianRand n α (ciClassGaussianRand n α S E) σ ε₁ ε₂ ≤
      minimaxLengthGaussian n α (ciClassGaussian n α S E) σ ε₁ ε₂ := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  refine le_trans ?_ hinf
  refine le_iInf₂ fun ci hci ↦ iInf₂_le ci.toRand (toRand_mem_ciClassGaussianRand hci) |>.trans ?_
  refine iSup_mono fun θ ↦ iSup₂_mono fun M hM ↦ ?_
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  rw [ci.toRand_lenGeProb M r]

lemma minimaxLengthGaussian_mono_class {n : ℕ} {α : ℝ} {C₁ C₂ : Set (ConfidenceInterval n)}
    (hsub : C₁ ⊆ C₂) (σ ε₁ ε₂ : ℝ) :
    minimaxLengthGaussian n α C₂ σ ε₁ ε₂ ≤ minimaxLengthGaussian n α C₁ σ ε₁ ε₂ := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  exact (le_iInf₂ fun ci hci ↦ iInf₂_le ci (hsub hci)).trans hinf

/-- Lower minimax $(1-\alpha)$-th quantile $L_{\mathrm{est}}(n, \sigma, \epsilon_1, \epsilon_2)$
for point estimation of $\theta$ (`prop:point-estimate-lb`). -/
def minimaxEstQuantile (n : ℕ) (α σ ε₁ ε₂ : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 ≤ r ∧
    (⨅ θHat : PointEstimator n, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
      (Measure.pi fun _ : Fin n ↦ M) {z | r < |θHat.est z - θ|}) ≤
    ENNReal.ofReal α}, ENNReal.ofReal r

/-- Nonparametric class $\widehat{\mathcal{CI}}_{n,\alpha}(\mathcal{P}, \mathcal{E})$ of
confidence intervals for the mean `∫ x, x ∂P` with uniform coverage at least $1 - \alpha$. -/
def ciClassNonparam (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ)) (E : Set (ℝ × ℝ)) :
    Set (ConfidenceInterval n) :=
  {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
    ∀ M ∈ realisableModel P ε₁ ε₂,
      ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | (∫ x, x ∂P) ∈ ci.set z}}

/-- Randomized nonparametric class $\widehat{\mathcal{CI}}^{\mathrm{rand}}_{n,\alpha}(\mathcal{P},
\mathcal{E})$. -/
def ciClassNonparamRand (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ)) (E : Set (ℝ × ℝ)) :
    Set (RandConfidenceInterval n) :=
  {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
    ∀ M ∈ realisableModel P ε₁ ε₂,
      ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | (∫ x, x ∂P) ∈ ci.set p.1 p.2}}

lemma toRand_mem_ciClassNonparamRand {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)} {E : Set (ℝ × ℝ)}
    {ci : ConfidenceInterval n} (hci : ci ∈ ciClassNonparam n α PSet E) :
    ci.toRand ∈ ciClassNonparamRand n α PSet E := by
  intro P hP hPprob ε₁ ε₂ hε M hM
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  rw [ci.toRand_covProb M (∫ x, x ∂P)]
  exact hci P hP hPprob ε₁ ε₂ hε M hM

/-- Nonparametric minimax quantile length $L_{n,\epsilon_1,\epsilon_2}(\widehat{\mathcal{CI}})$ in
$\mathbb{R}_{\ge 0}^\infty$ (Section 3). -/
def minimaxLengthNonparam (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ))
    (C : Set (ConfidenceInterval n)) (ε₁ ε₂ : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧
    (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ realisableModel P ε₁ ε₂,
      (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z}) ≤
    ENNReal.ofReal α}, ENNReal.ofReal r

/-- Randomized nonparametric minimax quantile length. -/
def minimaxLengthNonparamRand (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ))
    (C : Set (RandConfidenceInterval n)) (ε₁ ε₂ : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧
    (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ realisableModel P ε₁ ε₂,
      ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) ≤
    ENNReal.ofReal α}, ENNReal.ofReal r

lemma minimaxLengthNonparamRand_le {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)} {E : Set (ℝ × ℝ)}
    (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparamRand n α PSet (ciClassNonparamRand n α PSet E) ε₁ ε₂ ≤
      minimaxLengthNonparam n α PSet (ciClassNonparam n α PSet E) ε₁ ε₂ := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  refine le_trans ?_ hinf
  refine le_iInf₂ fun ci hci ↦ iInf₂_le ci.toRand (toRand_mem_ciClassNonparamRand hci) |>.trans ?_
  refine iSup₂_mono fun P _ ↦ iSup_mono fun hPprob ↦ iSup₂_mono fun M hM ↦ ?_
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  rw [ci.toRand_lenGeProb M r]

lemma minimaxLengthNonparam_mono_class {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)}
    {C₁ C₂ : Set (ConfidenceInterval n)} (hsub : C₁ ⊆ C₂) (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparam n α PSet C₂ ε₁ ε₂ ≤ minimaxLengthNonparam n α PSet C₁ ε₁ ε₂ := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  exact (le_iInf₂ fun ci hci ↦ iInf₂_le ci (hsub hci)).trans hinf

lemma minimaxLengthNonparamRand_mono_class {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)}
    {C₁ C₂ : Set (RandConfidenceInterval n)} (hsub : C₁ ⊆ C₂) (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparamRand n α PSet C₂ ε₁ ε₂ ≤ minimaxLengthNonparamRand n α PSet C₁ ε₁ ε₂ := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  exact (le_iInf₂ fun ci hci ↦ iInf₂_le ci (hsub hci)).trans hinf

lemma minimaxLengthNonparam_mono_model {n : ℕ} {α : ℝ} {PSet₁ PSet₂ : Set (Measure ℝ)}
    (hsub : PSet₁ ⊆ PSet₂) (C : Set (ConfidenceInterval n)) (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparam n α PSet₁ C ε₁ ε₂ ≤ minimaxLengthNonparam n α PSet₂ C ε₁ ε₂ := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  refine le_trans ?_ hinf
  refine iInf₂_mono fun _ _ ↦ ?_
  exact iSup_le fun P ↦ iSup_le fun hP ↦ le_iSup_of_le P (le_iSup_of_le (hsub hP) le_rfl)

lemma minimaxLengthNonparamRand_mono_model {n : ℕ} {α : ℝ} {PSet₁ PSet₂ : Set (Measure ℝ)}
    (hsub : PSet₁ ⊆ PSet₂) (C : Set (RandConfidenceInterval n)) (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparamRand n α PSet₁ C ε₁ ε₂ ≤ minimaxLengthNonparamRand n α PSet₂ C ε₁ ε₂ := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  refine le_trans ?_ hinf
  refine iInf₂_mono fun _ _ ↦ ?_
  exact iSup_le fun P ↦ iSup_le fun hP ↦ le_iSup_of_le P (le_iSup_of_le (hsub hP) le_rfl)

lemma intervalSet_def (l u : EReal) :
    intervalSet l u = {x : ℝ | l ≤ (x : EReal) ∧ (x : EReal) ≤ u} := rfl

lemma intervalLength_def (l u : EReal) :
    intervalLength l u = Metric.ediam (intervalSet l u) := rfl

lemma ConfidenceInterval.set_def {n : ℕ} (ci : ConfidenceInterval n) (z : Fin n → RStar) :
    ci.set z = intervalSet (ci.lower z) (ci.upper z) := rfl

lemma ConfidenceInterval.length_def {n : ℕ} (ci : ConfidenceInterval n) (z : Fin n → RStar) :
    ci.length z = intervalLength (ci.lower z) (ci.upper z) := rfl

@[simp]
lemma ConfidenceInterval.mem_set_iff {n : ℕ} {ci : ConfidenceInterval n} {z : Fin n → RStar}
    {x : ℝ} :
    x ∈ ci.set z ↔ ci.lower z ≤ (x : EReal) ∧ (x : EReal) ≤ ci.upper z := Iff.rfl

@[simp]
lemma ConfidenceInterval.inter_lower {n : ℕ} (ci₁ ci₂ : ConfidenceInterval n) (z : Fin n → RStar) :
    (ci₁.inter ci₂).lower z = max (ci₁.lower z) (ci₂.lower z) := rfl

@[simp]
lemma ConfidenceInterval.inter_upper {n : ℕ} (ci₁ ci₂ : ConfidenceInterval n) (z : Fin n → RStar) :
    (ci₁.inter ci₂).upper z = min (ci₁.upper z) (ci₂.upper z) := rfl

lemma RandConfidenceInterval.set_def {n : ℕ} (ci : RandConfidenceInterval n) (ω : ci.Aux)
    (z : Fin n → RStar) :
    ci.set ω z = intervalSet (ci.lower ω z) (ci.upper ω z) := rfl

lemma RandConfidenceInterval.length_def {n : ℕ} (ci : RandConfidenceInterval n) (ω : ci.Aux)
    (z : Fin n → RStar) :
    ci.length ω z = intervalLength (ci.lower ω z) (ci.upper ω z) := rfl

@[simp]
lemma RandConfidenceInterval.mem_set_iff {n : ℕ} {ci : RandConfidenceInterval n} {ω : ci.Aux}
    {z : Fin n → RStar} {x : ℝ} :
    x ∈ ci.set ω z ↔ ci.lower ω z ≤ (x : EReal) ∧ (x : EReal) ≤ ci.upper ω z := Iff.rfl

lemma RandConfidenceInterval.jointMeasure_def {n : ℕ} (ci : RandConfidenceInterval n)
    (M : Measure RStar) :
    ci.jointMeasure M = ci.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ M) := rfl

lemma epsSet_def (n : ℕ) (α : ℝ) :
    epsSet n α =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 - 4 * Real.logb 2 (24 / α) / n} := rfl

@[simp]
lemma mem_epsSet_iff {n : ℕ} {α ε₁ ε₂ : ℝ} :
    (ε₁, ε₂) ∈ epsSet n α ↔
      0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n := Iff.rfl

lemma epsPrimeSet_def (n : ℕ) :
    epsPrimeSet n = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 - 1 / (2 * n)} := rfl

@[simp]
lemma mem_epsPrimeSet_iff {n : ℕ} {ε₁ ε₂ : ℝ} :
    (ε₁, ε₂) ∈ epsPrimeSet n ↔ 0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ ε₁ + ε₂ ≤ 1 - 1 / (2 * n) := Iff.rfl

lemma epsFull_def :
    epsFull = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := rfl

@[simp]
lemma mem_epsFull_iff {ε₁ ε₂ : ℝ} :
    (ε₁, ε₂) ∈ epsFull ↔ 0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ ε₁ + ε₂ ≤ 1 := Iff.rfl

lemma ciClassGaussian_def (n : ℕ) (α : ℝ) (S : Set ℝ) (E : Set (ℝ × ℝ)) :
    ciClassGaussian n α S E =
      {ci | ∀ θ : ℝ, ∀ σ ∈ S, ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ ci.set z}} := rfl

lemma mem_ciClassGaussian_iff {n : ℕ} {α : ℝ} {S : Set ℝ} {E : Set (ℝ × ℝ)}
    {ci : ConfidenceInterval n} :
    ci ∈ ciClassGaussian n α S E ↔
      ∀ θ : ℝ, ∀ σ ∈ S, ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ ci.set z} := Iff.rfl

lemma ciClassGaussianRand_def (n : ℕ) (α : ℝ) (S : Set ℝ) (E : Set (ℝ × ℝ)) :
    ciClassGaussianRand n α S E =
      {ci | ∀ θ : ℝ, ∀ σ ∈ S, ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | θ ∈ ci.set p.1 p.2}} := rfl

lemma mem_ciClassGaussianRand_iff {n : ℕ} {α : ℝ} {S : Set ℝ} {E : Set (ℝ × ℝ)}
    {ci : RandConfidenceInterval n} :
    ci ∈ ciClassGaussianRand n α S E ↔
      ∀ θ : ℝ, ∀ σ ∈ S, ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | θ ∈ ci.set p.1 p.2} := Iff.rfl

lemma minimaxLengthGaussian_def (n : ℕ) (α : ℝ) (C : Set (ConfidenceInterval n))
    (σ ε₁ ε₂ : ℝ) :
    minimaxLengthGaussian n α C σ ε₁ ε₂ =
      ⨅ r ∈ {r : ℝ | 0 < r ∧
        (⨅ ci ∈ C, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r := rfl

lemma minimaxLengthGaussianRand_def (n : ℕ) (α : ℝ) (C : Set (RandConfidenceInterval n))
    (σ ε₁ ε₂ : ℝ) :
    minimaxLengthGaussianRand n α C σ ε₁ ε₂ =
      ⨅ r ∈ {r : ℝ | 0 < r ∧
        (⨅ ci ∈ C, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r := rfl

lemma minimaxEstQuantile_def (n : ℕ) (α σ ε₁ ε₂ : ℝ) :
    minimaxEstQuantile n α σ ε₁ ε₂ =
      ⨅ r ∈ {r : ℝ | 0 ≤ r ∧
        (⨅ θHat : PointEstimator n, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M) {z | r < |θHat.est z - θ|}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r := rfl

lemma ciClassNonparam_def (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ)) (E : Set (ℝ × ℝ)) :
    ciClassNonparam n α PSet E =
      {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel P ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | (∫ x, x ∂P) ∈ ci.set z}} :=
  rfl

lemma mem_ciClassNonparam_iff {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)} {E : Set (ℝ × ℝ)}
    {ci : ConfidenceInterval n} :
    ci ∈ ciClassNonparam n α PSet E ↔
      ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel P ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | (∫ x, x ∂P) ∈ ci.set z} :=
  Iff.rfl

lemma ciClassNonparamRand_def (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ)) (E : Set (ℝ × ℝ)) :
    ciClassNonparamRand n α PSet E =
      {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel P ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | (∫ x, x ∂P) ∈ ci.set p.1 p.2}} := rfl

lemma mem_ciClassNonparamRand_iff {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)} {E : Set (ℝ × ℝ)}
    {ci : RandConfidenceInterval n} :
    ci ∈ ciClassNonparamRand n α PSet E ↔
      ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ ε₁ ε₂, (ε₁, ε₂) ∈ E →
        ∀ M ∈ realisableModel P ε₁ ε₂,
          ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | (∫ x, x ∂P) ∈ ci.set p.1 p.2} := Iff.rfl

lemma minimaxLengthNonparam_def (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ))
    (C : Set (ConfidenceInterval n)) (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparam n α PSet C ε₁ ε₂ =
      ⨅ r ∈ {r : ℝ | 0 < r ∧
        (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ realisableModel P ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r := rfl

lemma minimaxLengthNonparamRand_def (n : ℕ) (α : ℝ) (PSet : Set (Measure ℝ))
    (C : Set (RandConfidenceInterval n)) (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparamRand n α PSet C ε₁ ε₂ =
      ⨅ r ∈ {r : ℝ | 0 < r ∧
        (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ realisableModel P ε₁ ε₂,
          ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r := rfl

end ClassesAndMinimax

end Papers.arxiv_2609_28336
