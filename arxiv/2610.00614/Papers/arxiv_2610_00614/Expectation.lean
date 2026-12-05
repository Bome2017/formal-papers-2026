module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_00614.Model

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Expected Total Path Length and First-Order Phase Transition

This module formalizes the quenched and annealed root-traversal query cost, exact expected total
path length, first-order asymptotic phase transition across $\alpha = -1$, second-order asymptotic
corrections inside the old-age phase ($\alpha < -1$ across the $\alpha = -2$ threshold), and the
exact young-age mean ($\alpha = 1$) from Section 4 of Gałązka and Wdowicka, *Total Path Length in
Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations* (`arXiv:2610.00614v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.00614».queryMeasure`, `Papers.«arxiv-2610.00614».powerQueryMeasure`,
  `Papers.«arxiv-2610.00614».treeQuerySigma`, `Papers.«arxiv-2610.00614».sampledTraversalCost`,
  `Papers.«arxiv-2610.00614».condExp_sampledTraversalCost_ae_eq`,
  `Papers.«arxiv-2610.00614».condExp_powerSampledTraversalCost_ae_eq`,
  `Papers.«arxiv-2610.00614».integral_condExp_powerSampledTraversalCost`:
  joint law of a weighted recursive tree and conditionally independent uniform query vertex,
  finite-$n$-tree $\sigma$-algebra, quenched conditional expectation $T_n / n$, and iterated
  expectation.
* `Papers.«arxiv-2610.00614».integral_totalPathLength_eq`,
  `Papers.«arxiv-2610.00614».integral_powerTotalPathLength_eq`:
  exact expected total path length $\mathbb{E}[T_n] = \sum_{j=1}^{n-1} (n - j) p_j$.
* `Papers.«arxiv-2610.00614».supercritKappa`, `Papers.«arxiv-2610.00614».criticalKappa`,
  `Papers.«arxiv-2610.00614».oldAgeMu`:
  explicit asymptotic constants $\kappa_\alpha$, $\kappa_{-1}$, and $\mu_\alpha$.
* `Papers.«arxiv-2610.00614».tendsto_expectedAvgDepth_sub_log_of_gt_neg_one`,
  `Papers.«arxiv-2610.00614».tendsto_expectedAvgDepth_sub_log_log_neg_one`,
  `Papers.«arxiv-2610.00614».tendsto_expectedAvgDepth_of_lt_neg_one`:
  first-order asymptotic regimes for $\mathbb{E}[T_n] / n$.
* `Papers.«arxiv-2610.00614».expectedAvgDepth_isEquivalent_of_gt_neg_one`,
  `Papers.«arxiv-2610.00614».expectedAvgDepth_isEquivalent_neg_one`,
  `Papers.«arxiv-2610.00614».expectedAvgDepth_isEquivalent_of_lt_neg_one`:
  average root-traversal complexity equivalences.
* `Papers.«arxiv-2610.00614».oldAge_secondOrder_of_gt_neg_two`,
  `Papers.«arxiv-2610.00614».oldAge_secondOrder_neg_two`,
  `Papers.«arxiv-2610.00614».oldAgeLambda`,
  `Papers.«arxiv-2610.00614».tendsto_oldAge_secondOrder_of_lt_neg_two`:
  second-order asymptotic expansion of $\mathbb{E}[T_n]$ inside the old-age phase $\alpha < -1$.
* `Papers.«arxiv-2610.00614».integral_youngAge_totalPathLength`:
  exact young-age expected total path length $\mathbb{E}[T_n] = 2 (n + 1) H_n - 4 n$
  at $\alpha = 1$.

## Source correspondence

* Section 4, Equation (`eq:conditional-average`): `queryMeasure`, `powerQueryMeasure`,
  `treeQuerySigma`, `sampledTraversalCost`, `condExp_sampledTraversalCost_ae_eq`,
  `condExp_powerSampledTraversalCost_ae_eq`, `integral_condExp_powerSampledTraversalCost`.
* Section 4, Theorem 4.1 (`thm:expectation`, `eq:ETexact`, `eq:kappa-alpha`, `eq:ET-log`,
  `eq:ET-loglog`, `eq:ET-constant`): `integral_totalPathLength_eq`,
  `integral_powerTotalPathLength_eq`, `supercritKappa`, `criticalKappa`, `oldAgeMu`,
  `tendsto_expectedAvgDepth_sub_log_of_gt_neg_one`,
  `tendsto_expectedAvgDepth_sub_log_log_neg_one`,
  `exists_tendsto_expectedAvgDepth_sub_log_log_neg_one`,
  `tendsto_expectedAvgDepth_of_lt_neg_one`.
* Section 4, Corollary 4.2 (`cor:complexity`):
  `expectedAvgDepth_isEquivalent_of_gt_neg_one`, `expectedAvgDepth_isEquivalent_neg_one`,
  `expectedAvgDepth_isEquivalent_of_lt_neg_one`,
  `expectedCondQueryCost_isEquivalent_of_gt_neg_one`,
  `expectedCondQueryCost_isEquivalent_neg_one`,
  `expectedCondQueryCost_isEquivalent_of_lt_neg_one`.
* Section 4.1, Proposition 4.3 (`prop:old-second`, `eq:old-correction`):
  `oldAge_secondOrder_of_gt_neg_two`, `oldAge_secondOrder_neg_two`, `oldAgeLambda`,
  `summable_mul_powerAttachmentProb_of_lt_neg_two`,
  `tendsto_oldAge_secondOrder_of_lt_neg_two`.
* Section 4.2, Corollary 4.4 (`cor:young-mean`, `eq:young-mean`):
  `integral_youngAge_totalPathLength`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology Asymptotics

namespace Papers.arxiv_2610_00614

private theorem sum_Icc_one_eq_sum_range_exp {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) := by
  have h : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]

private theorem harmonic_cast_eq_sum_range (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, 1 / (k + 1 : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih => rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]; simp [one_div]

private theorem tendsto_sub_atTop_nat_const (c : ℕ) :
    Tendsto (fun n : ℕ ↦ n - c) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + c, fun _ hn ↦ by omega⟩

private theorem one_le_powerCumulativeWeight (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ powerCumulativeWeight α j := by
  rw [powerCumulativeWeight_def, cumulativeWeight_def]
  have hmem : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_rfl, hj⟩
  have h1 : powerWeight α 1 = 1 := by rw [powerWeight_def, Nat.cast_one, Real.one_rpow]
  rw [← h1]
  exact Finset.single_le_sum (fun i hi ↦ (powerWeight_pos α i (Finset.mem_Icc.mp hi).1).le) hmem

private theorem powerAttachmentProb_le_rpow (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    powerAttachmentProb α j ≤ (j : ℝ) ^ α := by
  rw [powerAttachmentProb_def, attachmentProb_def, ← powerCumulativeWeight_def, powerWeight_def]
  exact div_le_self (by positivity) (one_le_powerCumulativeWeight α hj)

private theorem tendsto_one_sub_inv_rpow (r : ℝ) :
    Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (n : ℝ)⁻¹) ^ r) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hcont := (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto
  rw [Real.one_rpow] at hcont
  exact hcont.comp h1

/-! ### Conditional Average Root-Traversal Query Cost -/

private instance instIsProbabilityMeasureUniformUnivFin (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  have hne : (Set.univ : Set (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Set.mem_univ _⟩
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  exact isProbabilityMeasure_uniformOn Set.finite_univ hne

/-- Joint measure coupling a weighted recursive tree under `treeMeasure w hw` with a conditionally
independent uniform vertex draw on `Fin n` (a probability measure whenever $n \ne 0$). -/
noncomputable def queryMeasure (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ) :
    MeasureTheory.Measure (TreeSampleSpace × Fin n) :=
  (treeMeasure w hw).prod (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))

/-- Unfolding identity for `queryMeasure`. -/
theorem queryMeasure_def (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ) :
    queryMeasure w hw n =
      (treeMeasure w hw).prod
        (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  rfl

/-- `queryMeasure` is a probability measure whenever $n \ne 0$. -/
instance instIsProbabilityMeasureQueryMeasure (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ)
    [NeZero n] : MeasureTheory.IsProbabilityMeasure (queryMeasure w hw n) := by
  rw [queryMeasure_def]; infer_instance

/-- Joint tree-and-query measure specialized to power weights $w_i = i^\alpha$. -/
noncomputable def powerQueryMeasure (α : ℝ) (n : ℕ) :
    MeasureTheory.Measure (TreeSampleSpace × Fin n) :=
  queryMeasure (powerWeight α) (powerWeight_pos α) n

/-- Unfolding identity for `powerQueryMeasure`. -/
theorem powerQueryMeasure_def (α : ℝ) (n : ℕ) :
    powerQueryMeasure α n = queryMeasure (powerWeight α) (powerWeight_pos α) n := by
  rfl

/-- `powerQueryMeasure` is a probability measure for every real $\alpha$ and $n \ne 0$. -/
instance instIsProbabilityMeasurePowerQueryMeasure (α : ℝ) (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (powerQueryMeasure α n) :=
  instIsProbabilityMeasureQueryMeasure (powerWeight α) (powerWeight_pos α) n

/-- Sub-$\sigma$-algebra on `TreeSampleSpace × Fin n` generated by the finite $n$-vertex tree
`fun p ↦ treePrefix (n - 1) p.1`, i.e., the parent selections $(K_2, \ldots, K_n)$ of
$T_n^{(\alpha)}$. -/
@[implicit_reducible]
def treeQuerySigma (n : ℕ) : MeasurableSpace (TreeSampleSpace × Fin n) :=
  MeasurableSpace.comap (fun p ↦ treePrefix (n - 1) p.1) inferInstance

/-- Unfolding identity for `treeQuerySigma`. -/
theorem treeQuerySigma_def (n : ℕ) :
    treeQuerySigma n =
      MeasurableSpace.comap (fun p ↦ treePrefix (n - 1) p.1) inferInstance := by
  rfl

private theorem treeQuerySigma_le (n : ℕ) :
    treeQuerySigma n ≤ (inferInstance : MeasurableSpace (TreeSampleSpace × Fin n)) :=
  ((measurable_treePrefix (n - 1)).comp measurable_fst).comap_le

/-- Number of parent-pointer traversals performed by `traceToRoot` starting from the uniformly
sampled vertex $U_n \in \{1, \ldots, n\}$. -/
def sampledTraversalCost (n : ℕ) (p : TreeSampleSpace × Fin n) : ℝ :=
  (traceToRoot p.1 (p.2.val + 1) : ℝ)

/-- Unfolding identity for `sampledTraversalCost`. -/
theorem sampledTraversalCost_def (n : ℕ) (p : TreeSampleSpace × Fin n) :
    sampledTraversalCost n p = (traceToRoot p.1 (p.2.val + 1) : ℝ) := by
  rfl

/-- The pointer-chasing cost from sampled vertex $U_n$ equals its insertion depth $D_{U_n}$. -/
@[simp]
theorem sampledTraversalCost_eq_vertexDepth (n : ℕ) (p : TreeSampleSpace × Fin n) :
    sampledTraversalCost n p = (vertexDepth (p.2.val + 1) p.1 : ℝ) := by
  rw [sampledTraversalCost_def, traceToRoot_eq_vertexDepth (Nat.le_add_left 1 p.2.val)]

private theorem measurable_sampledTraversalCost (n : ℕ) : Measurable (sampledTraversalCost n) := by
  have heq : sampledTraversalCost n = fun p : TreeSampleSpace × Fin n ↦
      ∑ k : Fin n, if p.2 = k then (vertexDepth (k.val + 1) p.1 : ℝ) else 0 := by
    ext p
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim,
      sampledTraversalCost_eq_vertexDepth]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact Measurable.ite (measurable_snd (measurableSet_singleton k))
    (measurable_from_nat.comp ((measurable_vertexDepth (k.val + 1)).comp measurable_fst))
    measurable_const

private theorem integrable_sampledTraversalCost {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ)
    [NeZero n] : Integrable (sampledTraversalCost n) (queryMeasure w hw n) := by
  refine Integrable.of_bound (measurable_sampledTraversalCost n).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall fun p ↦ ?_)
  rw [sampledTraversalCost_eq_vertexDepth, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle := vertexDepth_le_sub_one (p.2.val + 1) p.1
  have hlt := p.2.isLt
  exact_mod_cast (by omega : vertexDepth (p.2.val + 1) p.1 ≤ n)

private theorem integral_sampledTraversalCost_fiber (n : ℕ) (ω : TreeSampleSpace) :
    (∫ k : Fin n, sampledTraversalCost n (ω, k)
      ∂Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) =
      totalPathLength n ω / (n : ℝ) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.integral_uniformOn_univ]
  simp only [Fintype.card_fin, smul_eq_mul, sampledTraversalCost_eq_vertexDepth]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ (vertexDepth (m + 1) ω : ℝ)) n,
    ← sum_Icc_one_eq_sum_range_exp n (fun i ↦ (vertexDepth i ω : ℝ)),
    ← totalPathLength_def, div_eq_inv_mul]

/-- Quenched average query cost: conditional on the finite $n$-vertex tree $T_n$, the expected
number of root-traversal pointer hops from a uniformly sampled vertex equals $T_n / n$ almost
surely. -/
theorem condExp_sampledTraversalCost_ae_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ)
    [NeZero n] :
    (queryMeasure w hw n)[sampledTraversalCost n | treeQuerySigma n] =ᵐ[queryMeasure w hw n]
      fun p ↦ totalPathLength n p.1 / (n : ℝ) := by
  let μ := queryMeasure w hw n
  let ν := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  let g : TreeSampleSpace × Fin n → ℝ := fun p ↦ totalPathLength n p.1 / (n : ℝ)
  have hm := treeQuerySigma_le n
  have hg_meas_m : Measurable[treeQuerySigma n] g := by
    have hf1 : @Measurable (TreeSampleSpace × Fin n) TreeSampleSpace
        (treeQuerySigma n) (MeasurableSpace.comap (treePrefix (n - 1)) inferInstance)
        Prod.fst := by
      rw [treeQuerySigma_def]
      change @Measurable (TreeSampleSpace × Fin n) TreeSampleSpace
        (MeasurableSpace.comap (treePrefix (n - 1) ∘ Prod.fst) inferInstance)
        (MeasurableSpace.comap (treePrefix (n - 1)) inferInstance) Prod.fst
      rw [← MeasurableSpace.comap_comp]
      exact Measurable.of_comap_le le_rfl
    exact ((measurable_comap_treePrefix_totalPathLength n).div_const (n : ℝ)).comp hf1
  have hg_int_prod : Integrable g ((treeMeasure w hw).prod ν) := by
    have hcomp : Integrable (fun ω ↦ totalPathLength n ω / (n : ℝ)) (treeMeasure w hw) :=
      ((memLp_totalPathLength w hw n 1).integrable le_rfl).div_const (n : ℝ)
    exact hcomp.comp_fst ν
  have hg_int : Integrable g μ := by
    rw [show μ = (treeMeasure w hw).prod ν from queryMeasure_def w hw n]; exact hg_int_prod
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_sampledTraversalCost hw n)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas_m.stronglyMeasurable.aestronglyMeasurable).symm
  rw [treeQuerySigma_def] at hs
  obtain ⟨S, hS, rfl⟩ := hs
  let A : Set TreeSampleSpace := treePrefix (n - 1) ⁻¹' S
  have hA : MeasurableSet A := measurable_treePrefix (n - 1) hS
  have hs_meas : MeasurableSet (Prod.fst ⁻¹' A : Set (TreeSampleSpace × Fin n)) :=
    measurable_fst hA
  have hint1 : Integrable ((Prod.fst ⁻¹' A).indicator g) ((treeMeasure w hw).prod ν) :=
    hg_int_prod.indicator hs_meas
  have hsc_prod : Integrable (sampledTraversalCost n) ((treeMeasure w hw).prod ν) := by
    rw [← queryMeasure_def w hw n]; exact integrable_sampledTraversalCost hw n
  have hint2 : Integrable ((Prod.fst ⁻¹' A).indicator (sampledTraversalCost n))
      ((treeMeasure w hw).prod ν) :=
    hsc_prod.indicator hs_meas
  change (∫ p in Prod.fst ⁻¹' A, g p ∂(treeMeasure w hw).prod ν) =
    ∫ p in Prod.fst ⁻¹' A, sampledTraversalCost n p ∂(treeMeasure w hw).prod ν
  rw [← integral_indicator hs_meas, ← integral_indicator hs_meas, integral_prod _ hint1,
    integral_prod _ hint2]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  by_cases hω : ω ∈ A
  · have hL : (fun y : Fin n ↦ (Prod.fst ⁻¹' A).indicator g (ω, y)) =
        fun _ ↦ totalPathLength n ω / (n : ℝ) := by
      ext y; exact Set.indicator_of_mem (show (ω, y) ∈ Prod.fst ⁻¹' A from hω) g
    have hR : (fun y : Fin n ↦ (Prod.fst ⁻¹' A).indicator (sampledTraversalCost n) (ω, y)) =
        fun y ↦ sampledTraversalCost n (ω, y) := by
      ext y
      exact Set.indicator_of_mem (show (ω, y) ∈ Prod.fst ⁻¹' A from hω) (sampledTraversalCost n)
    rw [hL, hR, integral_sampledTraversalCost_fiber n ω, integral_const, probReal_univ, one_smul]
  · have hL : (fun y : Fin n ↦ (Prod.fst ⁻¹' A).indicator g (ω, y)) = fun _ ↦ 0 := by
      ext y; exact Set.indicator_of_notMem (fun h : (ω, y) ∈ Prod.fst ⁻¹' A ↦ hω h) g
    have hR : (fun y : Fin n ↦ (Prod.fst ⁻¹' A).indicator (sampledTraversalCost n) (ω, y)) =
        fun _ ↦ 0 := by
      ext y
      exact Set.indicator_of_notMem (fun h : (ω, y) ∈ Prod.fst ⁻¹' A ↦ hω h)
        (sampledTraversalCost n)
    rw [hL, hR]

/-- Power-weight specialization of `condExp_sampledTraversalCost_ae_eq`. -/
theorem condExp_powerSampledTraversalCost_ae_eq (α : ℝ) (n : ℕ) [NeZero n] :
    (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] =ᵐ[powerQueryMeasure α n]
      fun p ↦ totalPathLength n p.1 / (n : ℝ) := by
  rw [powerQueryMeasure_def]
  exact condExp_sampledTraversalCost_ae_eq (powerWeight_pos α) n

/-- Iterated expectation of the conditional root-traversal query cost under `queryMeasure`. -/
theorem integral_condExp_sampledTraversalCost {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ)
    [NeZero n] :
    (∫ p, (queryMeasure w hw n)[sampledTraversalCost n | treeQuerySigma n] p
      ∂queryMeasure w hw n) =
      (∫ ω, totalPathLength n ω ∂treeMeasure w hw) / (n : ℝ) := by
  let ν := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  rw [integral_congr_ae (condExp_sampledTraversalCost_ae_eq hw n)]
  have hT_int : Integrable (fun ω ↦ totalPathLength n ω / (n : ℝ)) (treeMeasure w hw) :=
    ((memLp_totalPathLength w hw n 1).integrable le_rfl).div_const (n : ℝ)
  rw [queryMeasure_def, integral_prod _ (hT_int.comp_fst ν)]
  simp [integral_const, integral_div]

/-- Iterated expectation $\mathbb{E}[\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)})] = \mathbb{E}[T_n] / n$
under `powerQueryMeasure`. -/
theorem integral_condExp_powerSampledTraversalCost (α : ℝ) (n : ℕ) [NeZero n] :
    (∫ p, (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] p
      ∂powerQueryMeasure α n) =
      (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ) := by
  rw [powerQueryMeasure_def, powerTreeMeasure_def]
  exact integral_condExp_sampledTraversalCost (powerWeight_pos α) n

/-! ### Exact Expectation and First-Order Phase Transition -/

private theorem double_sum_Icc_eq_weighted_sum (p : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (i - 1), p j) =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((n - j : ℕ) : ℝ) * p j := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    simp only [Nat.add_sub_cancel]
    have hsplit := Finset.sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1) p
    simp only [show m - 1 + 1 = m by omega] at hsplit
    have hrhs := Finset.sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1)
      (fun j ↦ ((m + 1 - j : ℕ) : ℝ) * p j)
    simp only [show m - 1 + 1 = m by omega, show m + 1 - m = 1 by omega, Nat.cast_one,
      one_mul] at hrhs
    rw [hsplit, hrhs, ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (· + p m) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_le : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
    have hcast : ((m + 1 - j : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) + 1 := by
      rw [show m + 1 - j = (m - j) + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [hcast]; ring

/-- Exact expected total path length $\mathbb{E}[T_n] = \sum_{j=1}^{n-1} (n - j) p_j$ for any
positive deterministic weight sequence $w$ and $n \ge 1$. -/
theorem integral_totalPathLength_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, totalPathLength n ω ∂treeMeasure w hw) =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((n - j : ℕ) : ℝ) * attachmentProb w j := by
  have hfun : totalPathLength n = fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (vertexDepth i ω : ℝ) := by
    ext ω; exact totalPathLength_def n ω
  rw [hfun, integral_finsetSum (Finset.Icc 1 n) fun i _ ↦
    (memLp_vertexDepth w hw i 1).integrable le_rfl]
  rw [Finset.sum_congr rfl fun i hi ↦ integral_vertexDepth_eq hw (Finset.mem_Icc.mp hi).1]
  exact double_sum_Icc_eq_weighted_sum (attachmentProb w) hn

/-- Power-weight specialization of `integral_totalPathLength_eq`: for every $\alpha \in \mathbb{R}$
and $n \ge 1$, $\mathbb{E}[T_n] = \sum_{j=1}^{n-1} (n - j) p_j$. -/
theorem integral_powerTotalPathLength_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((n - j : ℕ) : ℝ) * powerAttachmentProb α j := by
  rw [powerTreeMeasure_def, integral_totalPathLength_eq (powerWeight_pos α) hn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [powerAttachmentProb_def]

private theorem expectedAvgDepth_eq_sub {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ}
    (hn : 1 ≤ n) :
    (∫ ω, totalPathLength n ω ∂treeMeasure w hw) / (n : ℝ) =
      (∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb w j) -
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * attachmentProb w j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_totalPathLength_eq hw hn]
  have hsum : (∑ j ∈ Finset.Icc 1 (n - 1), ((n - j : ℕ) : ℝ) * attachmentProb w j) =
      (n : ℝ) * (∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb w j) -
        ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * attachmentProb w j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ n)]; ring
  rw [hsum, sub_div, mul_div_cancel_left₀ _ hn0, div_eq_inv_mul]

private theorem tendsto_cesaro_Icc_mul {p : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun j : ℕ ↦ (j : ℝ) * p j) atTop (nhds c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * p j)
      atTop (nhds c) := by
  refine h.cesaro.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel, sum_Icc_one_eq_sum_range_exp]
  simp

/-- Summability of the supercritical series $\sum_{j \ge 1} (p_j - (\alpha + 1) / j)$ for
$\alpha > -1$. -/
theorem summable_powerAttachmentProb_sub_div {α : ℝ} (hα : -1 < α) :
    Summable (fun j : ℕ ↦ powerAttachmentProb α (j + 1) - (α + 1) / (j + 1 : ℝ)) :=
  (summable_abs_powerAttachmentProb_sub hα).of_abs

/-- Supercritical second-order constant
$\kappa_\alpha = (\alpha + 1) \gamma - (\alpha + 1) + \sum_{j \ge 1} (p_j - (\alpha + 1) / j)$
for $\alpha > -1$. -/
noncomputable def supercritKappa (α : ℝ) : ℝ :=
  (α + 1) * Real.eulerMascheroniConstant - (α + 1) +
    ∑' j : ℕ, (powerAttachmentProb α (j + 1) - (α + 1) / (j + 1 : ℝ))

/-- Unfolding identity for `supercritKappa`. -/
theorem supercritKappa_def (α : ℝ) :
    supercritKappa α =
      (α + 1) * Real.eulerMascheroniConstant - (α + 1) +
        ∑' j : ℕ, (powerAttachmentProb α (j + 1) - (α + 1) / (j + 1 : ℝ)) := by
  rfl

private theorem tendsto_mul_powerAttachmentProb_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * powerAttachmentProb α j) atTop (nhds (α + 1)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  obtain ⟨δ, hδ, hO⟩ := exists_powerAttachmentProb_sub_isBigO hα
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hzero : Tendsto (fun j : ℕ ↦ C * (j : ℝ) ^ (-δ)) atTop (nhds 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h
    exact h.congr fun _ ↦ rfl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero)
  filter_upwards [eventually_ge_atTop 1, hC] with j hj hCj
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hident : (j : ℝ) * powerAttachmentProb α j - (α + 1) =
      (j : ℝ) * (powerAttachmentProb α j - (α + 1) / (j : ℝ)) := by field_simp [hj_pos.ne']
  have hr_nn : 0 ≤ (j : ℝ) ^ (-1 - δ) := Real.rpow_nonneg hj_pos.le _
  rw [Real.norm_of_nonneg hr_nn] at hCj
  rw [hident, norm_mul, Real.norm_of_nonneg hj_pos.le]
  calc
    (j : ℝ) * ‖powerAttachmentProb α j - (α + 1) / (j : ℝ)‖
      ≤ (j : ℝ) * (C * (j : ℝ) ^ (-1 - δ)) := by gcongr
    _ = C * ((j : ℝ) ^ (1 : ℝ) * (j : ℝ) ^ (-1 - δ)) := by rw [Real.rpow_one]; ring
    _ = C * (j : ℝ) ^ (-δ) := by rw [← Real.rpow_add hj_pos]; congr 2; ring

/-- Supercritical expected average depth asymptotic: for $\alpha > -1$,
$\mathbb{E}[T_n] / n - (\alpha + 1) \log n \to \kappa_\alpha$ as $n \to \infty$. -/
theorem tendsto_expectedAvgDepth_sub_log_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ) -
        (α + 1) * Real.log n)
      Filter.atTop (nhds (supercritKappa α)) := by
  have hharm : Tendsto (fun n : ℕ ↦ (harmonic (n - 1) : ℝ) - Real.log n)
      atTop (nhds Real.eulerMascheroniConstant) := by
    refine (Real.tendsto_harmonic_sub_log_add_one.comp (tendsto_sub_atTop_nat_const 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  have hser := (summable_powerAttachmentProb_sub_div hα).hasSum.tendsto_sum_nat.comp
    (tendsto_sub_atTop_nat_const 1)
  have hces := tendsto_cesaro_Icc_mul (tendsto_mul_powerAttachmentProb_of_gt_neg_one hα)
  have hcomb := ((hharm.const_mul (α + 1)).add hser).sub hces
  rw [supercritKappa_def, show (α + 1) * Real.eulerMascheroniConstant - (α + 1) +
    (∑' j : ℕ, (powerAttachmentProb α (j + 1) - (α + 1) / (j + 1 : ℝ))) =
    (α + 1) * Real.eulerMascheroniConstant +
      (∑' j : ℕ, (powerAttachmentProb α (j + 1) - (α + 1) / (j + 1 : ℝ))) - (α + 1) by ring]
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [powerTreeMeasure_def, expectedAvgDepth_eq_sub (powerWeight_pos α) hn]
  have hp_eq : (∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb (powerWeight α) j) =
      (α + 1) * (harmonic (n - 1) : ℝ) +
        ∑ k ∈ Finset.range (n - 1),
          (powerAttachmentProb α (k + 1) - (α + 1) / (k + 1 : ℝ)) := by
    rw [sum_Icc_one_eq_sum_range_exp, harmonic_cast_eq_sum_range, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← powerAttachmentProb_def]; ring
  have hj_eq : (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * attachmentProb (powerWeight α) j) =
      ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb α j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [powerAttachmentProb_def]
  simp only [Function.comp_apply]; rw [hp_eq, hj_eq]; ring

private theorem log_add_one_sub_log_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hx1)
    rw [Real.log_div hx.ne' hx1.ne'] at h
    have halg : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp [hx1.ne']; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
    rw [Real.log_div hx1.ne' hx.ne'] at h
    have halg : (x + 1) / x - 1 = 1 / x := by field_simp [hx.ne']; ring
    linarith

private theorem summable_inv_mul_log_sq :
    Summable (fun j : ℕ ↦ 1 / ((j + 2 : ℝ) * (Real.log (j + 2)) ^ 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine summable_of_sum_range_le (c := 4 / Real.log 2) (fun _ ↦ by positivity) fun N ↦ ?_
  have hterm : ∀ j : ℕ, 1 / ((j + 2 : ℝ) * (Real.log (j + 2)) ^ 2) ≤
      4 * (1 / Real.log (j + 2) - 1 / Real.log (j + 3)) := by
    intro j
    let x : ℝ := (j : ℝ) + 2
    have hx2 : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log zero_lt_two hx2)
    have hlogx1 : 0 < Real.log (x + 1) := lt_trans hlogx (Real.log_lt_log hx0 (by linarith))
    have hdiff : 1 / (2 * x) ≤ Real.log (x + 1) - Real.log x :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans
        (log_add_one_sub_log_bounds hx0).1
    have hdiff0 : 0 ≤ Real.log (x + 1) - Real.log x :=
      (by positivity : (0 : ℝ) ≤ 1 / (2 * x)).trans hdiff
    have hlog_ub : Real.log (x + 1) ≤ 2 * Real.log x := by
      calc
        Real.log (x + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have hsub_inv : 1 / Real.log x - 1 / Real.log (x + 1) =
        (Real.log (x + 1) - Real.log x) / (Real.log x * Real.log (x + 1)) := by
      field_simp [hlogx.ne', hlogx1.ne']
    have hmain : 1 / (4 * x * (Real.log x) ^ 2) ≤ 1 / Real.log x - 1 / Real.log (x + 1) := by
      rw [hsub_inv]
      calc
        1 / (4 * x * (Real.log x) ^ 2)
          = (1 / (2 * x)) / (Real.log x * (2 * Real.log x)) := by
            field_simp [hx0.ne', hlogx.ne']; ring
        _ ≤ (Real.log (x + 1) - Real.log x) / (Real.log x * Real.log (x + 1)) := by gcongr
    have hmul4 : 1 / (x * (Real.log x) ^ 2) ≤ 4 * (1 / Real.log x - 1 / Real.log (x + 1)) := by
      have : 1 / (x * (Real.log x) ^ 2) = 4 * (1 / (4 * x * (Real.log x) ^ 2)) := by
        field_simp [hx0.ne', hlogx.ne']
      linarith
    have hx1_eq : x + 1 = (j + 3 : ℝ) := by dsimp [x]; ring
    simpa [x, hx1_eq] using hmul4
  calc
    (∑ j ∈ Finset.range N, 1 / ((j + 2 : ℝ) * (Real.log (j + 2)) ^ 2))
      ≤ ∑ j ∈ Finset.range N, 4 * (1 / Real.log (j + 2) - 1 / Real.log (j + 3)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 4 * ∑ j ∈ Finset.range N,
          (1 / Real.log ((j : ℝ) + 2) - 1 / Real.log (((j + 1 : ℕ) : ℝ) + 2)) := by
        rw [← Finset.mul_sum]
        exact congrArg (4 * ·) (Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf)
    _ = 4 * (1 / Real.log 2 - 1 / Real.log ((N : ℝ) + 2)) := by
        have htel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / Real.log ((k : ℝ) + 2)) N
        simp only [Nat.cast_zero, zero_add] at htel; rw [htel]
    _ ≤ 4 / Real.log 2 := by
        have hlogN : 0 ≤ 1 / Real.log ((N : ℝ) + 2) :=
          one_div_nonneg.mpr (hlog2.trans_le (Real.log_le_log zero_lt_two (by linarith))).le
        have h4 : 4 * (1 / Real.log 2) = 4 / Real.log 2 := mul_one_div 4 _
        linarith

/-- Summability of the first critical-regime comparison series
$\sum_{j \ge 2} (p_j - 1 / (j \log j))$ at $\alpha = -1$. -/
theorem summable_criticalAttachmentProb_sub_inv_mul_log :
    Summable (fun j : ℕ ↦ powerAttachmentProb (-1) (j + 2) -
      1 / ((j + 2 : ℝ) * Real.log (j + 2))) := by
  refine Summable.of_norm_bounded summable_inv_mul_log_sq fun j ↦ ?_
  let k : ℕ := j + 2
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hk_cast : (k : ℝ) = (j + 2 : ℝ) := by dsimp [k]; push_cast; ring
  have hlogk : 0 < Real.log (k : ℝ) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two (by exact_mod_cast hk2))
  have hγ_pos : 0 < Real.eulerMascheroniConstant := by
    have h0 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 0
    rwa [Real.eulerMascheroniSeq_zero] at h0
  have hdiff_gt : 0 < (harmonic k : ℝ) - Real.log (k : ℝ) := by
    have hlt := hγ_pos.trans (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k)
    simpa [Real.eulerMascheroniSeq', show k ≠ 0 by omega] using hlt
  have hdiff_le : (harmonic k : ℝ) - Real.log (k : ℝ) ≤ 1 := by
    have hle := Real.strictAnti_eulerMascheroniSeq'.antitone hk1
    rw [Real.eulerMascheroniSeq'_one] at hle
    simpa [Real.eulerMascheroniSeq', show k ≠ 0 by omega] using hle
  have hharm_gt : Real.log (k : ℝ) < (harmonic k : ℝ) := by linarith
  have hharm_pos : 0 < (harmonic k : ℝ) := hlogk.trans hharm_gt
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [show powerAttachmentProb (-1) (j + 2) = powerAttachmentProb (-1) k from rfl,
    powerAttachmentProb_neg_one hk1, ← hk_cast, Real.norm_eq_abs]
  have hident : 1 / ((k : ℝ) * (harmonic k : ℝ)) - 1 / ((k : ℝ) * Real.log (k : ℝ)) =
      -((harmonic k : ℝ) - Real.log (k : ℝ)) /
        ((k : ℝ) * (harmonic k : ℝ) * Real.log (k : ℝ)) := by
    field_simp [hk_pos.ne', hharm_pos.ne', hlogk.ne']; ring
  rw [hident, abs_div, abs_neg, abs_of_pos hdiff_gt,
    abs_of_pos (mul_pos (mul_pos hk_pos hharm_pos) hlogk)]
  calc
    ((harmonic k : ℝ) - Real.log (k : ℝ)) / ((k : ℝ) * (harmonic k : ℝ) * Real.log (k : ℝ))
      ≤ 1 / ((k : ℝ) * Real.log (k : ℝ) * Real.log (k : ℝ)) := by gcongr
    _ = 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by ring

/-- Summability of the second critical-regime Euler–Maclaurin series
$\sum_{j \ge 2} (1 / (j \log j) - (\log \log (j + 1) - \log \log j))$. -/
theorem summable_inv_mul_log_sub_log_log :
    Summable (fun j : ℕ ↦ 1 / ((j + 2 : ℝ) * Real.log (j + 2)) -
      (Real.log (Real.log (j + 3)) - Real.log (Real.log (j + 2)))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbounds : ∀ j : ℕ,
      0 ≤ 1 / ((j + 2 : ℝ) * Real.log (j + 2)) -
          (Real.log (Real.log (j + 3)) - Real.log (Real.log (j + 2))) ∧
        1 / ((j + 2 : ℝ) * Real.log (j + 2)) -
          (Real.log (Real.log (j + 3)) - Real.log (Real.log (j + 2))) ≤
          1 / ((j + 2 : ℝ) * Real.log (j + 2)) - 1 / ((j + 3 : ℝ) * Real.log (j + 3)) := by
    intro j
    let x : ℝ := (j : ℝ) + 2
    have hx2 : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx0 : 0 < x := by linarith
    have hx1_pos : 0 < x + 1 := by linarith
    have hu : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log zero_lt_two hx2)
    have hv : 0 < Real.log (x + 1) := lt_trans hu (Real.log_lt_log hx0 (by linarith))
    obtain ⟨hlb_x, hub_x⟩ := log_add_one_sub_log_bounds hx0
    have hub_ll : Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤
        1 / (x * Real.log x) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
      rw [Real.log_div hv.ne' hu.ne'] at h1
      have h2 : Real.log (x + 1) / Real.log x - 1 =
          (Real.log (x + 1) - Real.log x) / Real.log x := by field_simp [hu.ne']
      calc
        Real.log (Real.log (x + 1)) - Real.log (Real.log x)
          ≤ (Real.log (x + 1) - Real.log x) / Real.log x := by linarith
        _ ≤ (1 / x) / Real.log x := by gcongr
        _ = 1 / (x * Real.log x) := by field_simp [hx0.ne', hu.ne']
    have hlb_ll : 1 / ((x + 1) * Real.log (x + 1)) ≤
        Real.log (Real.log (x + 1)) - Real.log (Real.log x) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
      rw [Real.log_div hu.ne' hv.ne'] at h1
      have h2 : Real.log x / Real.log (x + 1) - 1 =
          -((Real.log (x + 1) - Real.log x) / Real.log (x + 1)) := by field_simp [hv.ne']; ring
      calc
        1 / ((x + 1) * Real.log (x + 1))
          = (1 / (x + 1)) / Real.log (x + 1) := by field_simp [hx1_pos.ne', hv.ne']
        _ ≤ (Real.log (x + 1) - Real.log x) / Real.log (x + 1) := by gcongr
        _ ≤ Real.log (Real.log (x + 1)) - Real.log (Real.log x) := by linarith
    have hx1_eq : x + 1 = (j + 3 : ℝ) := by dsimp [x]; ring
    exact ⟨by dsimp [x] at hub_ll; rw [hx1_eq] at hub_ll; linarith,
      by dsimp [x] at hlb_ll; rw [hx1_eq] at hlb_ll; linarith⟩
  refine summable_of_sum_range_le (c := 1 / (2 * Real.log 2)) (fun j ↦ (hbounds j).1) fun N ↦ ?_
  calc
    (∑ j ∈ Finset.range N, (1 / ((j + 2 : ℝ) * Real.log (j + 2)) -
        (Real.log (Real.log (j + 3)) - Real.log (Real.log (j + 2)))))
      ≤ ∑ j ∈ Finset.range N, (1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2)) -
          1 / ((((j + 1 : ℕ) : ℝ) + 2) * Real.log (((j + 1 : ℕ) : ℝ) + 2))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have heq3 : (((j + 1 : ℕ) : ℝ) + 2) = (j + 3 : ℝ) := by push_cast; ring
        rw [heq3]; exact (hbounds j).2
    _ = 1 / (2 * Real.log 2) - 1 / (((N : ℝ) + 2) * Real.log ((N : ℝ) + 2)) := by
        have htel := Finset.sum_range_sub'
          (fun k : ℕ ↦ 1 / (((k : ℝ) + 2) * Real.log ((k : ℝ) + 2))) N
        simpa using htel
    _ ≤ 1 / (2 * Real.log 2) := by
        have hlogN : 0 < Real.log ((N : ℝ) + 2) :=
          lt_of_lt_of_le hlog2 (Real.log_le_log zero_lt_two (by linarith))
        have hpos : 0 ≤ 1 / (((N : ℝ) + 2) * Real.log ((N : ℝ) + 2)) := by positivity
        linarith

/-- Explicit critical second-order constant $\kappa_{-1}$ in
$\mathbb{E}[T_n] / n = \log \log n + \kappa_{-1} + o(1)$ at $\alpha = -1$. -/
noncomputable def criticalKappa : ℝ :=
  -Real.log (Real.log 2) + powerAttachmentProb (-1) 1 +
    (∑' j : ℕ, (powerAttachmentProb (-1) (j + 2) -
      1 / ((j + 2 : ℝ) * Real.log (j + 2)))) +
    (∑' j : ℕ, (1 / ((j + 2 : ℝ) * Real.log (j + 2)) -
      (Real.log (Real.log (j + 3)) - Real.log (Real.log (j + 2)))))

/-- Unfolding identity for `criticalKappa`. -/
theorem criticalKappa_def :
    criticalKappa =
      -Real.log (Real.log 2) + powerAttachmentProb (-1) 1 +
        (∑' j : ℕ, (powerAttachmentProb (-1) (j + 2) -
          1 / ((j + 2 : ℝ) * Real.log (j + 2)))) +
        (∑' j : ℕ, (1 / ((j + 2 : ℝ) * Real.log (j + 2)) -
          (Real.log (Real.log (j + 3)) - Real.log (Real.log (j + 2))))) := by
  rfl

private theorem tendsto_mul_powerAttachmentProb_neg_one :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * powerAttachmentProb (-1) j) atTop (nhds 0) := by
  have hlog : Tendsto (fun j : ℕ ↦ (Real.log j)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_ge_atTop 1] with j hj
    rw [powerAttachmentProb_def]
    have hp := attachmentProb_pos (powerWeight_pos (-1)) hj; positivity
  · filter_upwards [eventually_ge_atTop 2] with j hj
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hlogj : 0 < Real.log (j : ℝ) :=
      lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two (by exact_mod_cast hj))
    have hγ_pos : 0 < Real.eulerMascheroniConstant := by
      have h0 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 0
      rwa [Real.eulerMascheroniSeq_zero] at h0
    have hlt := hγ_pos.trans (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' j)
    have hharm_gt : Real.log (j : ℝ) < (harmonic j : ℝ) := by
      simp only [Real.eulerMascheroniSeq', show j ≠ 0 by omega, ite_false] at hlt; linarith
    rw [powerAttachmentProb_neg_one hj1]
    have hsimp : (j : ℝ) * (1 / ((j : ℝ) * (harmonic j : ℝ))) = (harmonic j : ℝ)⁻¹ := by
      field_simp [hj_pos.ne', (hlogj.trans hharm_gt).ne']
    rw [hsimp]; exact inv_anti₀ hlogj hharm_gt.le

/-- Critical expected average depth asymptotic: at $\alpha = -1$,
$\mathbb{E}[T_n] / n - \log \log n \to \kappa_{-1}$ as $n \to \infty$. -/
theorem tendsto_expectedAvgDepth_sub_log_log_neg_one :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure (-1)) / (n : ℝ) -
        Real.log (Real.log n))
      Filter.atTop (nhds criticalKappa) := by
  have hs1 := summable_criticalAttachmentProb_sub_inv_mul_log.hasSum.tendsto_sum_nat.comp
    (tendsto_sub_atTop_nat_const 2)
  have hs2 := summable_inv_mul_log_sub_log_log.hasSum.tendsto_sum_nat.comp
    (tendsto_sub_atTop_nat_const 2)
  have hces := tendsto_cesaro_Icc_mul tendsto_mul_powerAttachmentProb_neg_one
  have hcomb := (((tendsto_const_nhds (x := -Real.log (Real.log 2) +
    powerAttachmentProb (-1) 1)).add hs1).add hs2).sub hces
  rw [sub_zero, ← criticalKappa_def] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  rw [powerTreeMeasure_def, expectedAvgDepth_eq_sub (powerWeight_pos (-1)) hn1]
  have hicc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum2 : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc 2 (n - 1), f j =
      ∑ k ∈ Finset.range (n - 2), f (k + 2) := by
    intro f
    have h2 : Finset.Icc 2 (n - 1) = Finset.Ico 2 n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [h2, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
  have htel : (∑ k ∈ Finset.range (n - 2),
      (Real.log (Real.log (k + 3 : ℝ)) - Real.log (Real.log (k + 2 : ℝ)))) =
      Real.log (Real.log n) - Real.log (Real.log 2) := by
    have ht := Finset.sum_range_sub (fun m : ℕ ↦ Real.log (Real.log ((m : ℝ) + 2))) (n - 2)
    have hn_eq : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_add_cancel]
    simp only [Nat.cast_zero, zero_add, hn_eq] at ht
    rw [← ht]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
  have hp_split : (∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb (powerWeight (-1)) j) =
      powerAttachmentProb (-1) 1 +
        (∑ k ∈ Finset.range (n - 2),
          (powerAttachmentProb (-1) (k + 2) - 1 / ((k + 2 : ℝ) * Real.log (k + 2)))) +
        (∑ k ∈ Finset.range (n - 2),
          (1 / ((k + 2 : ℝ) * Real.log (k + 2)) -
            (Real.log (Real.log (k + 3)) - Real.log (Real.log (k + 2))))) +
        (Real.log (Real.log n) - Real.log (Real.log 2)) := by
    rw [hicc, Finset.sum_insert (by simp), hsum2, ← htel, ← powerAttachmentProb_def]
    simp only [← powerAttachmentProb_def]
    rw [add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hj_eq : (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * attachmentProb (powerWeight (-1)) j) =
      ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb (-1) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [powerAttachmentProb_def]
  simp only [Function.comp_apply]; rw [hp_split, hj_eq]; ring

/-- Existential form of the critical expected average depth asymptotic at $\alpha = -1$. -/
theorem exists_tendsto_expectedAvgDepth_sub_log_log_neg_one :
    ∃ κ : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure (-1)) / (n : ℝ) -
        Real.log (Real.log n))
      Filter.atTop (nhds κ) :=
  ⟨criticalKappa, tendsto_expectedAvgDepth_sub_log_log_neg_one⟩

/-- Limiting average depth constant $\mu_\alpha = \sum_{j \ge 1} p_j$ in the old-age regime
$\alpha < -1$. -/
noncomputable def oldAgeMu (α : ℝ) : ℝ := ∑' j : ℕ, powerAttachmentProb α (j + 1)

/-- Unfolding identity for `oldAgeMu`. -/
theorem oldAgeMu_def (α : ℝ) : oldAgeMu α = ∑' j : ℕ, powerAttachmentProb α (j + 1) := by rfl

/-- For $\alpha < -1$, the limiting average depth $\mu_\alpha$ is strictly positive. -/
theorem oldAgeMu_pos {α : ℝ} (hα : α < -1) : 0 < oldAgeMu α := by
  rw [oldAgeMu_def]
  have hsum := summable_powerAttachmentProb_of_lt_neg_one hα
  have hle := hsum.le_tsum 0 fun k _ ↦ by
    rw [powerAttachmentProb_def]
    exact (attachmentProb_pos (powerWeight_pos α) (Nat.le_add_left 1 k)).le
  have hp1 : 0 < powerAttachmentProb α 1 := by
    rw [powerAttachmentProb_def]; exact attachmentProb_pos (powerWeight_pos α) le_rfl
  linarith

private theorem tendsto_mul_powerAttachmentProb_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * powerAttachmentProb α j) atTop (nhds 0) := by
  have hrpow : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (α + 1)) atTop (nhds 0) := by
    have hneg : 0 < -(α + 1) := by linarith
    refine ((tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop).congr fun j ↦ ?_
    simp [Function.comp_apply]
  refine squeeze_zero' ?_ ?_ hrpow
  · filter_upwards [eventually_ge_atTop 1] with j hj
    rw [powerAttachmentProb_def]
    have hp := attachmentProb_pos (powerWeight_pos α) hj; positivity
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    calc
      (j : ℝ) * powerAttachmentProb α j ≤ (j : ℝ) * (j : ℝ) ^ α := by
        gcongr; exact powerAttachmentProb_le_rpow α hj
      _ = (j : ℝ) ^ (α + 1) := by rw [Real.rpow_add_one hj_pos.ne' α, mul_comm]

/-- Old-age expected average depth limit: for $\alpha < -1$,
$\mathbb{E}[T_n] / n \to \mu_\alpha$ as $n \to \infty$. -/
theorem tendsto_expectedAvgDepth_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ))
      Filter.atTop (nhds (oldAgeMu α)) := by
  have hser : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n - 1), powerAttachmentProb α (k + 1))
      atTop (nhds (oldAgeMu α)) := by
    rw [oldAgeMu_def]
    exact (summable_powerAttachmentProb_of_lt_neg_one hα).hasSum.tendsto_sum_nat.comp
      (tendsto_sub_atTop_nat_const 1)
  have hces := tendsto_cesaro_Icc_mul (tendsto_mul_powerAttachmentProb_of_lt_neg_one hα)
  have hcomb := hser.sub hces
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [powerTreeMeasure_def, expectedAvgDepth_eq_sub (powerWeight_pos α) hn]
  have hp_eq : (∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb (powerWeight α) j) =
      ∑ k ∈ Finset.range (n - 1), powerAttachmentProb α (k + 1) := by
    rw [sum_Icc_one_eq_sum_range_exp]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [powerAttachmentProb_def]
  have hj_eq : (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * attachmentProb (powerWeight α) j) =
      ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb α j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [powerAttachmentProb_def]
  rw [hp_eq, hj_eq]

/-! ### Average Root-Traversal Complexity -/

private theorem isEquivalent_of_tendsto_sub {f g : ℕ → ℝ} {κ : ℝ}
    (hsub : Tendsto (fun n ↦ f n - g n) atTop (nhds κ))
    (hg : Tendsto g atTop atTop) :
    f ~[Filter.atTop] g :=
  Asymptotics.IsLittleO.isEquivalent <|
    (hsub.isBigO_one ℝ).trans_isLittleO
      (Asymptotics.isLittleO_one_left_iff ℝ |>.mpr (tendsto_norm_atTop_atTop.comp hg))

/-- Supercritical average depth equivalence: for $\alpha > -1$,
$\mathbb{E}[T_n] / n \sim (\alpha + 1) \log n$. -/
theorem expectedAvgDepth_isEquivalent_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (α + 1) * Real.log n) :=
  isEquivalent_of_tendsto_sub (tendsto_expectedAvgDepth_sub_log_of_gt_neg_one hα)
    (Tendsto.const_mul_atTop (by linarith : 0 < α + 1)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- Critical average depth equivalence: at $\alpha = -1$,
$\mathbb{E}[T_n] / n \sim \log \log n$. -/
theorem expectedAvgDepth_isEquivalent_neg_one :
    (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure (-1)) / (n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.log (Real.log n)) :=
  isEquivalent_of_tendsto_sub tendsto_expectedAvgDepth_sub_log_log_neg_one
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- Old-age average depth equivalence: for $\alpha < -1$,
$\mathbb{E}[T_n] / n \sim \mu_\alpha$. -/
theorem expectedAvgDepth_isEquivalent_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ)) ~[Filter.atTop]
      (fun _ : ℕ ↦ oldAgeMu α) := by
  have hpos : oldAgeMu α ≠ 0 := (oldAgeMu_pos hα).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ hpos)]
  have hlim := (tendsto_expectedAvgDepth_of_lt_neg_one hα).div_const (oldAgeMu α)
  rw [div_self hpos] at hlim
  exact hlim

private theorem expectedCondQueryCost_eventuallyEq (α : ℝ) :
    (fun n : ℕ ↦
      ∫ p, (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] p
        ∂(powerQueryMeasure α n)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) / (n : ℝ)) := by
  filter_upwards [eventually_ne_atTop 0] with n hn
  let _ : NeZero n := ⟨hn⟩
  exact integral_condExp_powerSampledTraversalCost α n

/-- Supercritical root-traversal complexity: for $\alpha > -1$,
$\mathbb{E}[\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)})] \sim (\alpha + 1) \log n$. -/
theorem expectedCondQueryCost_isEquivalent_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    (fun n : ℕ ↦
      ∫ p, (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] p
        ∂(powerQueryMeasure α n)) ~[Filter.atTop]
      (fun n : ℕ ↦ (α + 1) * Real.log n) :=
  (expectedCondQueryCost_eventuallyEq α).isEquivalent.trans
    (expectedAvgDepth_isEquivalent_of_gt_neg_one hα)

/-- Critical root-traversal complexity: at $\alpha = -1$,
$\mathbb{E}[\mathbb{E}(D_{U_n} \mid T_n^{(-1)})] \sim \log \log n$. -/
theorem expectedCondQueryCost_isEquivalent_neg_one :
    (fun n : ℕ ↦
      ∫ p, (powerQueryMeasure (-1) n)[sampledTraversalCost n | treeQuerySigma n] p
        ∂(powerQueryMeasure (-1) n)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.log (Real.log n)) :=
  (expectedCondQueryCost_eventuallyEq (-1)).isEquivalent.trans
    expectedAvgDepth_isEquivalent_neg_one

/-- Old-age root-traversal complexity: for $\alpha < -1$,
$\mathbb{E}[\mathbb{E}(D_{U_n} \mid T_n^{(\alpha)})] \sim \mu_\alpha$. -/
theorem expectedCondQueryCost_isEquivalent_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    (fun n : ℕ ↦
      ∫ p, (powerQueryMeasure α n)[sampledTraversalCost n | treeQuerySigma n] p
        ∂(powerQueryMeasure α n)) ~[Filter.atTop]
      (fun _ : ℕ ↦ oldAgeMu α) :=
  (expectedCondQueryCost_eventuallyEq α).isEquivalent.trans
    (expectedAvgDepth_isEquivalent_of_lt_neg_one hα)

/-! ### Second-Order Expectation Inside the Old-Age Phase -/

private theorem oldAge_correction_eq {α : ℝ} (hα : α < -1) {n : ℕ} (hn : 1 ≤ n) :
    oldAgeMu α * (n : ℝ) - (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) =
      (n : ℝ) * (∑' m : ℕ, powerAttachmentProb α (n + m)) +
        ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb α j := by
  have hsum := summable_powerAttachmentProb_of_lt_neg_one hα
  have hmu : oldAgeMu α = (∑ j ∈ Finset.Icc 1 (n - 1), powerAttachmentProb α j) +
      ∑' m : ℕ, powerAttachmentProb α (n + m) := by
    rw [oldAgeMu_def, ← hsum.sum_add_tsum_nat_add (n - 1), sum_Icc_one_eq_sum_range_exp]
    exact congrArg (_ + ·) (tsum_congr fun m ↦ congrArg (powerAttachmentProb α) (by omega))
  have hET : (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) =
      (n : ℝ) * (∑ j ∈ Finset.Icc 1 (n - 1), powerAttachmentProb α j) -
        ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb α j := by
    rw [integral_powerTotalPathLength_eq α hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ n)]; ring
  rw [hmu, hET]; ring

private theorem isEquivalent_tsum_tail {f g : ℕ → ℝ}
    (hfg : f ~[atTop] g) (hg_nonneg : ∀ k, 0 ≤ g k) (hg_sum : Summable g) :
    (fun n : ℕ ↦ ∑' m : ℕ, f (n + m)) ~[atTop] (fun n : ℕ ↦ ∑' m : ℕ, g (n + m)) := by
  have hf_sum : Summable f := by
    obtain ⟨C, hC⟩ := hfg.isBigO.bound
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded ((summable_nat_add_iff N).mpr (hg_sum.mul_left C)) fun m ↦ ?_
    simpa [Real.norm_of_nonneg (hg_nonneg (m + N))] using hN (m + N) (Nat.le_add_left N m)
  refine Asymptotics.IsLittleO.isEquivalent (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hfg.isLittleO hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hfn : Summable (fun m : ℕ ↦ f (n + m)) :=
    ((summable_nat_add_iff n).mpr hf_sum).congr fun m ↦ congrArg f (Nat.add_comm m n)
  have hgn : Summable (fun m : ℕ ↦ g (n + m)) :=
    ((summable_nat_add_iff n).mpr hg_sum).congr fun m ↦ congrArg g (Nat.add_comm m n)
  have hle_m : ∀ m : ℕ, ‖f (n + m) - g (n + m)‖ ≤ ε * g (n + m) := fun m ↦ by
    simpa [Real.norm_of_nonneg (hg_nonneg (n + m))] using hN (n + m) (by omega)
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖f (n + m) - g (n + m)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_m (hgn.mul_left ε)
  dsimp only [Pi.sub_apply]
  rw [← hfn.tsum_sub hgn, Real.norm_of_nonneg (tsum_nonneg fun m ↦ hg_nonneg (n + m))]
  calc
    ‖∑' m : ℕ, (f (n + m) - g (n + m))‖
      ≤ ∑' m : ℕ, ‖f (n + m) - g (n + m)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (ε * g (n + m)) := hnorm_sum.tsum_le_tsum hle_m (hgn.mul_left ε)
    _ = ε * ∑' m : ℕ, g (n + m) := tsum_mul_left

private theorem tsum_rpow_tail_bounds {α : ℝ} (hα : α < -1) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (α + 1) / (-α - 1) ≤ ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ α ∧
      ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ α ≤ ((n - 1 : ℕ) : ℝ) ^ (α + 1) / (-α - 1) := by
  let f : ℝ → ℝ := fun x ↦ x ^ α
  have hα0 : α ≤ 0 := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hanti1 : AntitoneOn f (Set.Ici ((n - 1 : ℕ) : ℝ)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (hn1_pos.trans_le (Set.mem_Ici.mp hx)) hxy hα0
  have hanti2 : AntitoneOn f (Set.Ici (n : ℝ)) :=
    hanti1.mono (Set.Ici_subset_Ici.mpr (by exact_mod_cast (show n - 1 ≤ n by omega)))
  have hsum_f : Summable (fun k : ℕ ↦ f k) := Real.summable_nat_rpow.mpr hα
  have hne1 : α + 1 ≠ 0 := by linarith
  have hne2 : -α - 1 ≠ 0 := by linarith
  constructor
  · have hlb := hanti2.integral_le_tsum_comp_add n hsum_f
      (fun t ht ↦ Real.rpow_nonneg (hn_pos.trans ht).le α)
    rw [show (∫ x in Set.Ioi (n : ℝ), f x) = -(n : ℝ) ^ (α + 1) / (α + 1) from
      integral_Ioi_rpow_of_lt hα hn_pos] at hlb
    have heq_sum : (∑' m : ℕ, f (m + n : ℕ)) = ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ α :=
      tsum_congr fun m ↦ by dsimp [f]; rw [add_comm]
    have halg : -(n : ℝ) ^ (α + 1) / (α + 1) = (n : ℝ) ^ (α + 1) / (-α - 1) := by
      field_simp [hne1, hne2]; ring
    linarith
  · have hub := hanti1.tsum_comp_add_le_integral (n - 1)
      (integrableOn_Ioi_rpow_of_lt hα hn1_pos)
      (fun t ht ↦ Real.rpow_nonneg (hn1_pos.trans ht).le α)
    rw [show (∫ x in Set.Ioi ((n - 1 : ℕ) : ℝ), f x) =
      -((n - 1 : ℕ) : ℝ) ^ (α + 1) / (α + 1) from integral_Ioi_rpow_of_lt hα hn1_pos] at hub
    have heq_sum : (∑' m : ℕ, f (m + (n - 1) + 1 : ℕ)) = ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ α :=
      tsum_congr fun m ↦ by dsimp [f]; congr 2; omega
    have halg : -((n - 1 : ℕ) : ℝ) ^ (α + 1) / (α + 1) =
        ((n - 1 : ℕ) : ℝ) ^ (α + 1) / (-α - 1) := by field_simp [hne1, hne2]; ring
    linarith

private theorem isEquivalent_tsum_rpow_tail {α : ℝ} (hα : α < -1) :
    (fun n : ℕ ↦ ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ α) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (-α - 1)) := by
  have hden : 0 < -α - 1 := by linarith
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_sub_inv_rpow (α + 1)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact (one_le_div (div_pos (by positivity) hden)).mpr (tsum_rpow_tail_bounds hα hn).1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hpos : 0 < (n : ℝ) ^ (α + 1) / (-α - 1) := div_pos (by positivity) hden
      have hub := (div_le_div_iff_of_pos_right hpos).mpr (tsum_rpow_tail_bounds hα hn).2
      have hrhs : (((n - 1 : ℕ) : ℝ) ^ (α + 1) / (-α - 1)) / ((n : ℝ) ^ (α + 1) / (-α - 1)) =
          ((1 : ℝ) - (n : ℝ)⁻¹) ^ (α + 1) := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hdiv : ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
        have hnn : 0 ≤ (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
        rw [div_div_div_cancel_right₀ hden.ne', hsub, ← Real.div_rpow hnn hn_pos.le, hdiv]
      rwa [hrhs] at hub
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_pos (by positivity) hden).ne'

private theorem sum_rpow_Icc_isEquivalent {β : ℝ} (hβ1 : -1 < β) (hβ0 : β < 0) :
    (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) ^ β) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β + 1) / (β + 1)) := by
  have hβp : 0 < β + 1 := by linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) ^ (β + 1) - 1) / (β + 1) ≤ ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ β ∧
        ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ β ≤ 1 + ((m : ℝ) ^ (β + 1) - 1) / (β + 1) := by
    intro m hm
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ β) (Set.Icc ((1 : ℕ) : ℝ) (m : ℝ)) := by
      intro x hx _ _ hxy
      simp only [Nat.cast_one, Set.mem_Icc] at hx
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy hβ0.le
    have hint : (∫ x : ℝ in ((1 : ℕ) : ℝ)..(m : ℝ), x ^ β) =
        ((m : ℝ) ^ (β + 1) - 1) / (β + 1) := by
      simp only [Nat.cast_one]
      rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩), Real.one_rpow]
      rw [Set.uIcc_of_le (by exact_mod_cast hm)]
      simp only [Set.mem_Icc, not_and_or, not_le]; left; norm_num
    have htop : (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ β) =
        (∑ j ∈ Finset.Ico 1 m, (j : ℝ) ^ β) + (m : ℝ) ^ β := by
      rw [← Finset.insert_right_Ico hm, Finset.sum_insert Finset.right_notMem_Ico, add_comm]
    have hbot : (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ β) =
        (∑ j ∈ Finset.Ico 1 m, ((j + 1 : ℕ) : ℝ) ^ β) + 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [sum_Icc_one_eq_sum_range_exp, Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      simp only [zero_add, Nat.cast_one, Real.one_rpow]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun r _ ↦ by congr 2; omega)
    have h1 := hanti.integral_le_sum_Ico hm
    have h2 := hanti.sum_le_integral_Ico hm
    rw [hint] at h1 h2
    exact ⟨by linarith [htop, show 0 ≤ (m : ℝ) ^ β by positivity], by linarith [hbot]⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hpow_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (β + 1))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hβp).comp tendsto_natCast_atTop_atTop)
    have h1mn := tendsto_one_sub_inv_rpow (β + 1)
    have hlow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (n : ℝ)⁻¹) ^ (β + 1) -
        ((n : ℝ) ^ (β + 1))⁻¹) atTop (nhds 1) := by simpa using h1mn.sub hpow_inv
    have hhigh : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (n : ℝ)⁻¹) ^ (β + 1) +
        β * ((n : ℝ) ^ (β + 1))⁻¹) atTop (nhds 1) := by simpa using h1mn.add (hpow_inv.const_mul β)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hden : 0 < (n : ℝ) ^ (β + 1) / (β + 1) := div_pos (by positivity) hβp
      have hlb := (div_le_div_iff_of_pos_right hden).mpr (hstep (n - 1) (by omega)).1
      have halg : (((n - 1 : ℕ) : ℝ) ^ (β + 1) - 1) / (β + 1) /
          ((n : ℝ) ^ (β + 1) / (β + 1)) =
          ((1 : ℝ) - (n : ℝ)⁻¹) ^ (β + 1) - ((n : ℝ) ^ (β + 1))⁻¹ := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hnn : 0 ≤ (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
        have hdiv : ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
        rw [div_div_div_cancel_right₀ hβp.ne', sub_div, hsub, ← Real.div_rpow hnn hn_pos.le,
          hdiv, one_div]
      rwa [halg] at hlb
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hden : 0 < (n : ℝ) ^ (β + 1) / (β + 1) := div_pos (by positivity) hβp
      have hub := (div_le_div_iff_of_pos_right hden).mpr (hstep (n - 1) (by omega)).2
      have halg : (1 + (((n - 1 : ℕ) : ℝ) ^ (β + 1) - 1) / (β + 1)) /
          ((n : ℝ) ^ (β + 1) / (β + 1)) =
          ((1 : ℝ) - (n : ℝ)⁻¹) ^ (β + 1) + β * ((n : ℝ) ^ (β + 1))⁻¹ := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hnn : 0 ≤ (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
        have hdiv : ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
        have hnum : 1 + (((n - 1 : ℕ) : ℝ) ^ (β + 1) - 1) / (β + 1) =
            (((n - 1 : ℕ) : ℝ) ^ (β + 1) + β) / (β + 1) := by field_simp [hβp.ne']; ring
        rw [hnum, div_div_div_cancel_right₀ hβp.ne', add_div, hsub,
          ← Real.div_rpow hnn hn_pos.le, hdiv, div_eq_mul_inv]
      rwa [halg] at hub
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_pos (by positivity) hβp).ne'

/-- Second-order expectation asymptotic for $-2 < \alpha < -1$:
$\mu_\alpha n - \mathbb{E}[T_n] \sim n^{\alpha + 2} / (\zeta(-\alpha) (-\alpha - 1) (\alpha + 2))$.
-/
theorem oldAge_secondOrder_of_gt_neg_two {α : ℝ} (hα2 : -2 < α) (hα1 : α < -1) :
    (fun n : ℕ ↦ oldAgeMu α * (n : ℝ) -
      ∫ ω, totalPathLength n ω ∂powerTreeMeasure α) ~[Filter.atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (α + 2) / ((riemannZeta (-(α : ℂ))).re * (-α - 1) * (α + 2))) := by
  let ζ : ℝ := (riemannZeta (-(α : ℂ))).re
  have hζ : 0 < ζ := riemannZeta_neg_re_pos hα1
  have hc1 : 0 < -α - 1 := by linarith
  have hc2 : 0 < α + 2 := by linarith
  let gTail : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (k : ℝ) ^ α / ζ
  have hp_equiv : (fun k : ℕ ↦ powerAttachmentProb α k) ~[atTop] gTail := by
    refine (powerAttachmentProb_isEquivalent_of_lt_neg_one hα1).trans
      (Filter.EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_ne_atTop 0] with k hk
    dsimp [gTail, ζ]; rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
  have hgTail_sum : Summable gTail := by
    refine ((Real.summable_nat_rpow.mpr hα1).div_const ζ).congr_atTop ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    dsimp [gTail]; rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
  have htail1 := isEquivalent_tsum_tail hp_equiv
    (fun k ↦ by dsimp [gTail]; split_ifs <;> positivity) hgTail_sum
  have htail2 : (fun n : ℕ ↦ ∑' m : ℕ, gTail (n + m)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (ζ * (-α - 1))) := by
    have hev : (fun n : ℕ ↦ ∑' m : ℕ, gTail (n + m)) =ᶠ[atTop]
        (fun n : ℕ ↦ (∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ α) / ζ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [← tsum_div_const]
      refine tsum_congr fun m ↦ ?_
      have hnm : n + m ≠ 0 := by omega
      dsimp [gTail]; rw [ite_eq_right_iff.mpr fun h ↦ (hnm h).elim]
    refine hev.isEquivalent.trans <|
      ((isEquivalent_tsum_rpow_tail hα1).div
        (Asymptotics.IsEquivalent.refl (u := fun _ ↦ ζ))).trans ?_
    exact Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
      dsimp; rw [div_div, mul_comm (-α - 1) ζ])
  have hA_equiv : (fun n : ℕ ↦ (n : ℝ) * ∑' m : ℕ, powerAttachmentProb α (n + m)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 2) / (ζ * (-α - 1))) := by
    refine ((Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).mul
      (htail1.trans htail2)).trans (Filter.EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp
    have hp : (n : ℝ) * (n : ℝ) ^ (α + 1) = (n : ℝ) ^ (α + 2) := by
      rw [mul_comm, ← Real.rpow_add_one hn_pos.ne' (α + 1)]; congr 1; ring
    rw [← mul_div_assoc, hp]
  let fSum : ℕ → ℝ := fun j ↦ (j : ℝ) * powerAttachmentProb α j
  let gSum : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (j : ℝ) ^ (α + 1) / ζ
  have hf_equiv : fSum ~[atTop] gSum := by
    refine ((Asymptotics.IsEquivalent.refl (u := fun j : ℕ ↦ (j : ℝ))).mul
      (powerAttachmentProb_isEquivalent_of_lt_neg_one hα1)).trans
      (Filter.EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    have hj0 : j ≠ 0 := by omega
    dsimp [fSum, gSum, ζ]
    rw [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim,
      ← mul_div_assoc, mul_comm (j : ℝ), ← Real.rpow_add_one hj_pos.ne' α]
  have hgSum_equiv : (fun n : ℕ ↦ ∑ j ∈ Finset.range n, gSum j) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 2) / (ζ * (α + 2))) := by
    have hev : (fun n : ℕ ↦ ∑ j ∈ Finset.range n, gSum j) =ᶠ[atTop]
        (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) ^ (α + 1)) / ζ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ', Nat.add_sub_cancel, sum_Icc_one_eq_sum_range_exp, Finset.sum_div]
      simp [gSum]
    refine hev.isEquivalent.trans <|
      ((sum_rpow_Icc_isEquivalent (β := α + 1) (by linarith) (by linarith)).div
        (Asymptotics.IsEquivalent.refl (u := fun _ ↦ ζ))).trans ?_
    exact Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
      dsimp; rw [show α + 1 + 1 = α + 2 by ring, div_div, mul_comm (α + 2) ζ])
  have hgSum_atTop : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, gSum j) atTop atTop :=
    hgSum_equiv.symm.tendsto_atTop
      (((tendsto_rpow_atTop hc2).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (mul_pos hζ hc2))
  have hsum_o : (fun n : ℕ ↦ (∑ j ∈ Finset.range n, fSum j) - ∑ j ∈ Finset.range n, gSum j)
      =o[atTop] (fun n : ℕ ↦ ∑ j ∈ Finset.range n, gSum j) := by
    simpa [Finset.sum_sub_distrib] using
      hf_equiv.isLittleO.sum_range (fun j ↦ by dsimp [gSum]; split_ifs <;> positivity) hgSum_atTop
  have hB_equiv : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb α j)
      ~[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α + 2) / (ζ * (α + 2))) := by
    have hev : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb α j)
        =ᶠ[atTop] (fun n : ℕ ↦ ∑ j ∈ Finset.range n, fSum j) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ', Nat.add_sub_cancel, sum_Icc_one_eq_sum_range_exp]; simp [fSum]
    exact hev.isEquivalent.trans (hsum_o.isEquivalent.trans hgSum_equiv)
  have hTarget_ne : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (α + 2) / (ζ * (-α - 1) * (α + 2)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_pos (by positivity) (mul_pos (mul_pos hζ hc1) hc2)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hTarget_ne]
  have hA1 := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_pos (by positivity) (mul_pos hζ hc1)).ne')).mp hA_equiv
  have hB1 := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_pos (by positivity) (mul_pos hζ hc2)).ne')).mp hB_equiv
  have hcomb := (hA1.mul_const (α + 2)).add (hB1.mul_const (-α - 1))
  rw [show 1 * (α + 2) + 1 * (-α - 1) = (1 : ℝ) by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow_ne : (n : ℝ) ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (α + 2)).ne'
  dsimp only [Pi.div_apply]
  rw [oldAge_correction_eq hα1 hn]
  dsimp [ζ] at *
  field_simp [hpow_ne, hζ.ne', hc1.ne', hc2.ne']

/-- Second-order expectation asymptotic at the $\alpha = -2$ threshold:
$\mathbb{E}[T_n] - (\mu_{-2} n - (\log n) / \zeta(2)) = O(1)$. -/
theorem oldAge_secondOrder_neg_two :
    (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure (-2)) -
      (oldAgeMu (-2) * (n : ℝ) - Real.log n / (riemannZeta 2).re)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  let ζ₂ : ℝ := (riemannZeta 2).re
  have hζ_eq : (riemannZeta (-((-2 : ℝ) : ℂ))).re = ζ₂ := by
    dsimp [ζ₂]; congr 2; push_cast; ring
  have hζ_pos : 0 < ζ₂ := by
    rw [← hζ_eq]; exact riemannZeta_neg_re_pos (by norm_num : (-2 : ℝ) < -1)
  have hζ_tsum : ζ₂ = ∑' k : ℕ, ((k + 1 : ℝ) ^ (-2 : ℝ)) := by
    rw [← hζ_eq]; exact riemannZeta_neg_re_eq_tsum (by norm_num : (-2 : ℝ) < -1)
  have hsum_inv2 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
    have hs : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    simpa [Nat.cast_add, Nat.cast_one] using hs
  have hW_gap : ∀ j : ℕ, 1 ≤ j →
      0 ≤ ζ₂ - powerCumulativeWeight (-2) j ∧
        ζ₂ - powerCumulativeWeight (-2) j ≤ 1 / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    have hsplit : ζ₂ = powerCumulativeWeight (-2) j +
        ∑' m : ℕ, ((m + j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [hζ_tsum, ← hsum_inv2.sum_add_tsum_nat_add j, powerCumulativeWeight_def,
        cumulativeWeight_def, sum_Icc_one_eq_sum_range_exp]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [powerWeight_def]
      · exact tsum_congr fun m ↦ by push_cast; ring_nf
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ici (j : ℝ)) := fun x hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (hj_pos.trans_le (Set.mem_Ici.mp hx)) hxy (by norm_num)
    have hub := hanti.tsum_comp_add_le_integral j
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hj_pos)
      (fun t ht ↦ Real.rpow_nonneg (hj_pos.trans ht).le (-2))
    rw [integral_Ioi_rpow_of_lt (by norm_num) hj_pos] at hub
    have hrhs : -(j : ℝ) ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 1 / (j : ℝ) := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp [hj_pos.ne']
    rw [hrhs] at hub
    have hnn : 0 ≤ ∑' m : ℕ, ((m + j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
      tsum_nonneg fun _ ↦ by positivity
    exact ⟨by linarith, by linarith⟩
  refine Asymptotics.IsBigO.of_bound (3 + 1 / ζ₂) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have htail_le : 0 ≤ (n : ℝ) * (∑' m : ℕ, powerAttachmentProb (-2) (n + m)) ∧
      (n : ℝ) * (∑' m : ℕ, powerAttachmentProb (-2) (n + m)) ≤ 2 := by
    have hsum_p : Summable (fun m : ℕ ↦ powerAttachmentProb (-2) (n + m)) :=
      ((summable_nat_add_iff (n - 1)).mpr
        (summable_powerAttachmentProb_of_lt_neg_one (by norm_num))).congr
        fun m ↦ congrArg (powerAttachmentProb (-2)) (by omega)
    have hsum_r : Summable (fun m : ℕ ↦ ((n + m : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      ((summable_nat_add_iff n).mpr
        (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))).congr
        fun _ ↦ by rw [add_comm]
    have hnn : 0 ≤ ∑' m : ℕ, powerAttachmentProb (-2) (n + m) :=
      tsum_nonneg fun _ ↦ by
        rw [powerAttachmentProb_def]
        exact (attachmentProb_pos (powerWeight_pos (-2)) (by omega)).le
    have hle_r : (∑' m : ℕ, powerAttachmentProb (-2) (n + m)) ≤
        ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 : ℝ) :=
      hsum_p.tsum_le_tsum (fun _ ↦ powerAttachmentProb_le_rpow (-2) (by omega)) hsum_r
    have hub_r := (tsum_rpow_tail_bounds (α := -2) (by norm_num) hn).2
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hr_simp : ((n - 1 : ℕ) : ℝ) ^ ((-2 : ℝ) + 1) / (-(-2 : ℝ) - 1) =
        1 / ((n - 1 : ℕ) : ℝ) := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, show -(-2 : ℝ) - 1 = 1 by norm_num,
        div_one, Real.rpow_neg_one, one_div]
    rw [hr_simp] at hub_r
    have hn_le : (n : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hn1_pos, Nat.cast_sub hn1, Nat.cast_one]
      linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    exact ⟨by positivity,
      (mul_le_mul_of_nonneg_left (hle_r.trans hub_r) (by positivity)).trans hn_le⟩
  have hsum_diff : 0 ≤ (∑ j ∈ Finset.Icc 1 (n - 1),
        ((j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ)))) ∧
      (∑ j ∈ Finset.Icc 1 (n - 1),
        ((j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ)))) ≤ 1 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (n - 1),
        0 ≤ (j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ)) ∧
          (j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ)) ≤
            ((j : ℝ) ^ (-2 : ℝ)) / ζ₂ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      have hWj_ge1 := one_le_powerCumulativeWeight (-2) hj1
      have hWj_pos : 0 < powerCumulativeWeight (-2) j := by linarith
      obtain ⟨hgap0, hgap_ub⟩ := hW_gap j hj1
      have hident : (j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ)) =
          (ζ₂ - powerCumulativeWeight (-2) j) /
            ((j : ℝ) * powerCumulativeWeight (-2) j * ζ₂) := by
        rw [powerAttachmentProb_def, attachmentProb_def, ← powerCumulativeWeight_def,
          powerWeight_def, show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hj_pos.le,
          Real.rpow_two, sq]
        field_simp [hj_pos.ne', hWj_pos.ne', hζ_pos.ne']
      rw [hident]
      refine ⟨by positivity, ?_⟩
      calc
        (ζ₂ - powerCumulativeWeight (-2) j) / ((j : ℝ) * powerCumulativeWeight (-2) j * ζ₂)
          ≤ (1 / (j : ℝ)) / ((j : ℝ) * 1 * ζ₂) := by gcongr
        _ = ((j : ℝ) ^ (-2 : ℝ)) / ζ₂ := by
            rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hj_pos.le, Real.rpow_two, sq]
            field_simp [hj_pos.ne', hζ_pos.ne']
    refine ⟨Finset.sum_nonneg fun j hj ↦ (hterm j hj).1, ?_⟩
    calc
      (∑ j ∈ Finset.Icc 1 (n - 1), ((j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ))))
        ≤ ∑ j ∈ Finset.Icc 1 (n - 1), ((j : ℝ) ^ (-2 : ℝ)) / ζ₂ :=
          Finset.sum_le_sum fun j hj ↦ (hterm j hj).2
      _ = (∑ k ∈ Finset.range (n - 1), ((k + 1 : ℝ) ^ (-2 : ℝ))) / ζ₂ := by
          rw [sum_Icc_one_eq_sum_range_exp, ← Finset.sum_div]
          exact congrArg (· / ζ₂) (Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl)
      _ ≤ (∑' k : ℕ, ((k + 1 : ℝ) ^ (-2 : ℝ))) / ζ₂ := by
          gcongr; exact hsum_inv2.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = 1 := by rw [← hζ_tsum, div_self hζ_pos.ne']
  have hharm_gap : 0 ≤ (harmonic (n - 1) : ℝ) - Real.log n ∧
      (harmonic (n - 1) : ℝ) - Real.log n ≤ 1 := by
    have hseq : (harmonic (n - 1) : ℝ) - Real.log n = Real.eulerMascheroniSeq (n - 1) := by
      simp only [Real.eulerMascheroniSeq, Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel]
    rw [hseq]
    have h0 := Real.strictMono_eulerMascheroniSeq.monotone (Nat.zero_le (n - 1))
    rw [Real.eulerMascheroniSeq_zero] at h0
    have h1 := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (n - 1)).trans
      Real.eulerMascheroniConstant_lt_two_thirds
    exact ⟨h0, by linarith⟩
  have hmain_eq : (∫ ω, totalPathLength n ω ∂powerTreeMeasure (-2)) -
      (oldAgeMu (-2) * (n : ℝ) - Real.log n / ζ₂) =
      -((n : ℝ) * (∑' m : ℕ, powerAttachmentProb (-2) (n + m)) +
        (∑ j ∈ Finset.Icc 1 (n - 1),
          ((j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ)))) +
        ((harmonic (n - 1) : ℝ) - Real.log n) / ζ₂) := by
    have hold := oldAge_correction_eq (α := -2) (by norm_num) hn1
    have hharm_sum : (∑ j ∈ Finset.Icc 1 (n - 1), 1 / (ζ₂ * (j : ℝ))) =
        (harmonic (n - 1) : ℝ) / ζ₂ := by
      rw [sum_Icc_one_eq_sum_range_exp, harmonic_cast_eq_sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hζ_pos.ne', hk]
    have hsplit_sum : (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb (-2) j) =
        (∑ j ∈ Finset.Icc 1 (n - 1),
          ((j : ℝ) * powerAttachmentProb (-2) j - 1 / (ζ₂ * (j : ℝ)))) +
          (harmonic (n - 1) : ℝ) / ζ₂ := by
      rw [← hharm_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [sub_div (harmonic (n - 1) : ℝ) (Real.log n) ζ₂]
  rw [Real.norm_eq_abs, norm_one, mul_one]
  change |(∫ ω, totalPathLength n ω ∂powerTreeMeasure (-2)) -
    (oldAgeMu (-2) * (n : ℝ) - Real.log n / ζ₂)| ≤ 3 + 1 / ζ₂
  rw [hmain_eq, abs_neg, abs_of_nonneg (by
    have := htail_le.1; have := hsum_diff.1; have := div_nonneg hharm_gap.1 hζ_pos.le
    linarith)]
  linarith [htail_le.2, hsum_diff.2, div_le_div_of_nonneg_right hharm_gap.2 hζ_pos.le]

/-- Summability of $\sum_{j \ge 1} j p_j$ in the deep old-age regime $\alpha < -2$. -/
theorem summable_mul_powerAttachmentProb_of_lt_neg_two {α : ℝ} (hα : α < -2) :
    Summable (fun j : ℕ ↦ (j + 1 : ℝ) * powerAttachmentProb α (j + 1)) := by
  have hdom : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (α + 1)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  refine Summable.of_nonneg_of_le
    (fun j ↦ by
      rw [powerAttachmentProb_def]
      have hp := attachmentProb_pos (powerWeight_pos α) (Nat.le_add_left 1 j); positivity)
    (fun j ↦ ?_) hdom
  have hj1 : 1 ≤ j + 1 := Nat.le_add_left 1 j
  have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := by exact_mod_cast hj1
  calc
    (j + 1 : ℝ) * powerAttachmentProb α (j + 1)
      = ((j + 1 : ℕ) : ℝ) * powerAttachmentProb α (j + 1) := by push_cast; rfl
    _ ≤ ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ α := by
        gcongr; exact powerAttachmentProb_le_rpow α hj1
    _ = ((j + 1 : ℕ) : ℝ) ^ (α + 1) := by rw [Real.rpow_add_one hj_pos.ne' α, mul_comm]

/-- Second-order constant $\lambda_\alpha = \sum_{j \ge 1} j p_j$ in the deep old-age regime
$\alpha < -2$. -/
noncomputable def oldAgeLambda (α : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℝ) * powerAttachmentProb α (j + 1))

/-- Unfolding identity for `oldAgeLambda`. -/
theorem oldAgeLambda_def (α : ℝ) :
    oldAgeLambda α = ∑' j : ℕ, ((j + 1 : ℝ) * powerAttachmentProb α (j + 1)) := by
  rfl

/-- Second-order expectation limit for $\alpha < -2$:
$\mathbb{E}[T_n] - (\mu_\alpha n - \lambda_\alpha) \to 0$ as $n \to \infty$. -/
theorem tendsto_oldAge_secondOrder_of_lt_neg_two {α : ℝ} (hα : α < -2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, totalPathLength n ω ∂powerTreeMeasure α) -
        (oldAgeMu α * (n : ℝ) - oldAgeLambda α))
      Filter.atTop (nhds 0) := by
  have hsum := summable_mul_powerAttachmentProb_of_lt_neg_two hα
  let L : ℝ := ∑' j : ℕ, ((j + 1 : ℝ) * powerAttachmentProb α (j + 1))
  have hrem : Tendsto
      (fun M : ℕ ↦ L - ∑ j ∈ Finset.range M, ((j + 1 : ℝ) * powerAttachmentProb α (j + 1)))
      atTop (nhds 0) := by
    simpa [L] using (tendsto_const_nhds (x := L)).sub hsum.hasSum.tendsto_sum_nat
  have htail_zero : Tendsto
      (fun n : ℕ ↦ ∑' m : ℕ, ((m + (n - 1) : ℕ) + 1 : ℝ) *
        powerAttachmentProb α ((m + (n - 1)) + 1))
      atTop (nhds 0) := by
    refine (hrem.comp (tendsto_sub_atTop_nat_const 1)).congr fun n ↦ ?_
    simp only [Function.comp_apply, L]
    rw [← hsum.sum_add_tsum_nat_add (n - 1), add_sub_cancel_left]
  have hntail : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' m : ℕ, powerAttachmentProb α (n + m))
      atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ htail_zero
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hnn : 0 ≤ ∑' m : ℕ, powerAttachmentProb α (n + m) :=
        tsum_nonneg fun _ ↦ by
          rw [powerAttachmentProb_def]
          exact (attachmentProb_pos (powerWeight_pos α) (by omega)).le
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs1 : Summable (fun m : ℕ ↦ (n : ℝ) * powerAttachmentProb α (n + m)) :=
        (((summable_nat_add_iff (n - 1)).mpr
          (summable_powerAttachmentProb_of_lt_neg_one (by linarith))).congr
          fun _ ↦ congrArg (powerAttachmentProb α) (by omega)).mul_left (n : ℝ)
      have hs2 : Summable (fun m : ℕ ↦ ((m + (n - 1) : ℕ) + 1 : ℝ) *
          powerAttachmentProb α ((m + (n - 1)) + 1)) :=
        ((summable_nat_add_iff (n - 1)).mpr hsum).congr fun _ ↦ by push_cast; rfl
      rw [← tsum_mul_left]
      refine hs1.tsum_le_tsum (fun m ↦ ?_) hs2
      have hidx : (m + (n - 1)) + 1 = n + m := by omega
      have hle_cast : (n : ℝ) ≤ ((m + (n - 1) : ℕ) + 1 : ℝ) := by
        have : (n : ℝ) ≤ (((m + (n - 1)) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ _)
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hp_nn : 0 ≤ powerAttachmentProb α (n + m) := by
        rw [powerAttachmentProb_def]
        exact (attachmentProb_pos (powerWeight_pos α) (by omega)).le
      rw [hidx]; exact mul_le_mul_of_nonneg_right hle_cast hp_nn
  have hpart : Tendsto
      (fun n : ℕ ↦ oldAgeLambda α -
        ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℝ) * powerAttachmentProb α (k + 1)))
      atTop (nhds 0) := by
    rw [oldAgeLambda_def]; exact hrem.comp (tendsto_sub_atTop_nat_const 1)
  have hcomb := hpart.sub hntail
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hold := oldAge_correction_eq (by linarith : α < -1) hn
  have hsum_eq : (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * powerAttachmentProb α j) =
      ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℝ) * powerAttachmentProb α (k + 1)) := by
    rw [sum_Icc_one_eq_sum_range_exp]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  linarith

/-! ### Exact Young-Age Mean -/

/-- For the young-age preferential tree ($\alpha = 1$), the expected total path length is
$\mathbb{E}[T_n] = 2 (n + 1) H_n - 4 n$ for every $n \in \mathbb{N}$. -/
theorem integral_youngAge_totalPathLength (n : ℕ) :
    (∫ ω, totalPathLength n ω ∂powerTreeMeasure 1) =
      2 * (n + 1 : ℝ) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp [harmonic_zero]
  · rw [integral_powerTotalPathLength_eq 1 hn]
    have hterm : ∀ j ∈ Finset.Icc 1 (n - 1),
        ((n - j : ℕ) : ℝ) * powerAttachmentProb 1 j =
          2 * (n + 1 : ℝ) * (1 / (j + 1 : ℝ)) - 2 := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      rw [powerAttachmentProb_one hj1, Nat.cast_sub (by omega : j ≤ n)]
      have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj1_ne]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul, Nat.cast_sub hn,
      Nat.cast_one]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hharm : (harmonic (m + 1) : ℝ) =
        (∑ j ∈ Finset.Icc 1 m, 1 / (j + 1 : ℝ)) + 1 := by
      rw [harmonic_cast_eq_sum_range, Finset.sum_range_succ', sum_Icc_one_eq_sum_range_exp]
      simp only [Nat.cast_zero, zero_add, div_one]
    simp only [Nat.add_sub_cancel]; rw [hharm]; push_cast; ring

end Papers.arxiv_2610_00614
