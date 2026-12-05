module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Lower bounds for Bayesian CVaR in interactive problems with
   local differential privacy", arXiv:2610.28153 (v1), https://arxiv.org/abs/2610.28153.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28153.Defs
public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Generalized Interactive Fano Inequality and Bayesian CVaR Lower Bounds

This module formalizes the generalized interactive Fano inequality via auxiliary uniform
randomization, Bernoulli Csiszár `f`-divergence inversion, fixed-prior Bayesian Conditional
Value-at-Risk (CVaR) lower bounds via normalized hinge transforms, reverse Kullback–Leibler
Bernoulli inverse bounds, and the reusable Bayesian CVaR converse template under standard Lean
axioms:

* Expected transformed losses `expectedTransform` and `refExpectedTransform`, prior-averaged
  Csiszár `f`-divergence `avgFDivergence`, and Bernoulli `f`-divergence feasible sets and lower /
  upper inverses (`bernoulliFeasibleSet`, `bernoulliLowerInv`, `bernoulliUpperInv`).
* Auxiliary uniform randomization on `[0, 1]` (`binaryReductionStat`), exact Bernoulli pushforward
  identification, the generalized interactive Fano `f`-divergence contraction and two-sided
  inversion (`generalized_fano_bernoulli_fDiv_le`, `generalized_fano_two_sided`, plus general
  Markov-kernel forms), and the single-threshold indicator specialization
  (`generalized_fano_tail_prob_fDiv_le`, `generalized_fano_tail_prob_two_sided`).
* Normalized hinge transform `hingeTransform`, reference excess loss `refExcessLoss`, and the
  fixed-prior Bayesian CVaR lower bound (`bayesian_cvar_lower_bound`,
  `bayesian_cvar_lower_bound_ereal`, and subclass infimum corollaries).
* Reverse-KL specialization (`avgFDivergence_neg_log`, `reverse_kl_bernoulli_lower_bound`,
  `bernoulliLowerInv_reverse_kl_ge_of_beta`, `bernoulliLowerInv_reverse_kl_ge_quarter`) and the
  proxy-loss Bayesian CVaR converse method (`bayesian_cvar_reverse_kl_beta_method`,
  `bayesian_cvar_reverse_kl_quarter_method`, and real-valued / optimal-risk corollaries).
-/

public section

namespace Papers.arxiv_2610_28153

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Transformed-Loss Expectations, Prior-Averaged `f`-Divergence, and Bernoulli Inverses -/

/-- Under a probability measure `P`, the Bochner integral of any `[0, 1]`-valued function lies in
`[0, 1]`. -/
theorem integral_mem_Icc_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, g ω ∂P) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω ↦ (hg ω).1, ?_⟩
  by_cases hint : Integrable g P
  · refine (integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ (hg ω).2).trans_eq ?_
    simp [probReal_univ]
  · rw [integral_undef hint]
    exact zero_le_one

/-- Expected transformed loss `∫ p, φ (L p) ∂(bayesianJointLaw μ env alg)` under the Bayesian
model-dependent interactive experiment. -/
noncomputable def expectedTransform {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (L : M × Transcript A Y T → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p, φ (L p) ∂(bayesianJointLaw μ env alg)

/-- Unapplied definitional equality for `expectedTransform`. -/
theorem expectedTransform_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (L : M × Transcript A Y T → ℝ) :
    expectedTransform μ env alg L = fun φ ↦ ∫ p, φ (L p) ∂(bayesianJointLaw μ env alg) := by rfl

@[simp, grind =]
theorem expectedTransform_apply {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (L : M × Transcript A Y T → ℝ) (φ : ℝ → ℝ) :
    expectedTransform μ env alg L φ = ∫ p, φ (L p) ∂(bayesianJointLaw μ env alg) := by rfl

/-- When `μ` is a probability prior and `φ (L (m, h)) ∈ [0, 1]` pointwise, the expected transformed
loss `expectedTransform μ env alg L φ` lies in `[0, 1]`. -/
theorem expectedTransform_mem_Icc {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} {μ : Measure M} [IsProbabilityMeasure μ]
    {env : ISDMEnv M A Y T} {alg : ISDMProcedure A Y T}
    {L : M × Transcript A Y T → ℝ} {φ : ℝ → ℝ}
    (hφ_bdd : ∀ m h, φ (L (m, h)) ∈ Set.Icc (0 : ℝ) 1) :
    expectedTransform μ env alg L φ ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc_of_mem_Icc (bayesianJointLaw μ env alg) fun p ↦ hφ_bdd p.1 p.2

/-- Reference expected transformed loss `∫ p, φ (L p) ∂(μ.prod Q)` under independent model `M ~ μ`
and reference transcript distribution `Q`. -/
noncomputable def refExpectedTransform {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (μ : Measure M) (Q : Measure H) (L : M × H → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p, φ (L p) ∂(μ.prod Q)

/-- Unapplied definitional equality for `refExpectedTransform`. -/
theorem refExpectedTransform_def {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (μ : Measure M) (Q : Measure H) (L : M × H → ℝ) :
    refExpectedTransform μ Q L = fun φ ↦ ∫ p, φ (L p) ∂(μ.prod Q) := by rfl

@[simp, grind =]
theorem refExpectedTransform_apply {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (μ : Measure M) (Q : Measure H) (L : M × H → ℝ) (φ : ℝ → ℝ) :
    refExpectedTransform μ Q L φ = ∫ p, φ (L p) ∂(μ.prod Q) := by rfl

/-- When `μ` and `Q` are probability measures and `φ (L (m, h)) ∈ [0, 1]` pointwise,
`refExpectedTransform μ Q L φ` lies in `[0, 1]`. -/
theorem refExpectedTransform_mem_Icc {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    {μ : Measure M} [IsProbabilityMeasure μ] {Q : Measure H} [IsProbabilityMeasure Q]
    {L : M × H → ℝ} {φ : ℝ → ℝ} (hφ_bdd : ∀ m h, φ (L (m, h)) ∈ Set.Icc (0 : ℝ) 1) :
    refExpectedTransform μ Q L φ ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc_of_mem_Icc (μ.prod Q) fun p ↦ hφ_bdd p.1 p.2

/-- Prior-averaged Csiszár `f`-divergence `∫⁻ m, csiszarFDiv f (transcriptLaw env alg m) Q ∂μ`
between the model-dependent transcript laws and a reference distribution `Q`. -/
noncomputable def avgFDivergence {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (f : ℝ → ℝ) (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (Q : Measure (Transcript A Y T)) : ℝ≥0∞ :=
  ∫⁻ m, csiszarFDiv f (transcriptLaw env alg m) Q ∂μ

/-- Unapplied definitional equality for `avgFDivergence`. -/
theorem avgFDivergence_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (f : ℝ → ℝ) (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) :
    avgFDivergence f μ env alg =
      fun Q ↦ ∫⁻ m, csiszarFDiv f (transcriptLaw env alg m) Q ∂μ := by rfl

@[simp, grind =]
theorem avgFDivergence_apply {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (f : ℝ → ℝ) (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (Q : Measure (Transcript A Y T)) :
    avgFDivergence f μ env alg Q =
      ∫⁻ m, csiszarFDiv f (transcriptLaw env alg m) Q ∂μ := by rfl

/-- Feasible set of Bernoulli parameters `a ∈ [0, 1]` whose Csiszár `f`-divergence from
`bernoulliMeasure true false b` is at most `B`. -/
def bernoulliFeasibleSet (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) : Set ℝ :=
  {a : ℝ | ∃ ha : a ∈ Set.Icc 0 1,
    csiszarFDiv f (bernoulliMeasure true false ⟨a, ha⟩) (bernoulliMeasure true false b) ≤ B}

/-- Unapplied definitional equality for `bernoulliFeasibleSet`. -/
theorem bernoulliFeasibleSet_def (f : ℝ → ℝ) (B : ℝ≥0∞) :
    bernoulliFeasibleSet f B = fun b ↦
      {a : ℝ | ∃ ha : a ∈ Set.Icc 0 1,
        csiszarFDiv f (bernoulliMeasure true false ⟨a, ha⟩)
          (bernoulliMeasure true false b) ≤ B} := by rfl

@[simp, grind =]
theorem mem_bernoulliFeasibleSet {f : ℝ → ℝ} {B : ℝ≥0∞} {b : unitInterval} {a : ℝ} :
    a ∈ bernoulliFeasibleSet f B b ↔
      ∃ ha : a ∈ Set.Icc 0 1,
        csiszarFDiv f (bernoulliMeasure true false ⟨a, ha⟩)
          (bernoulliMeasure true false b) ≤ B := Iff.rfl

/-- Lower Bernoulli `f`-divergence inverse `sInf (bernoulliFeasibleSet f B b)`. -/
noncomputable def bernoulliLowerInv (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) : ℝ :=
  sInf (bernoulliFeasibleSet f B b)

/-- Unapplied definitional equality for `bernoulliLowerInv`. -/
theorem bernoulliLowerInv_def (f : ℝ → ℝ) (B : ℝ≥0∞) :
    bernoulliLowerInv f B = fun b ↦ sInf (bernoulliFeasibleSet f B b) := by rfl

@[simp, grind =]
theorem bernoulliLowerInv_apply (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliLowerInv f B b = sInf (bernoulliFeasibleSet f B b) := by rfl

/-- Upper Bernoulli `f`-divergence inverse `sSup (bernoulliFeasibleSet f B b)`. -/
noncomputable def bernoulliUpperInv (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) : ℝ :=
  sSup (bernoulliFeasibleSet f B b)

/-- Unapplied definitional equality for `bernoulliUpperInv`. -/
theorem bernoulliUpperInv_def (f : ℝ → ℝ) (B : ℝ≥0∞) :
    bernoulliUpperInv f B = fun b ↦ sSup (bernoulliFeasibleSet f B b) := by rfl

@[simp, grind =]
theorem bernoulliUpperInv_apply (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliUpperInv f B b = sSup (bernoulliFeasibleSet f B b) := by rfl

/-- Every element of `bernoulliFeasibleSet f B b` belongs to `[0, 1]`. -/
theorem bernoulliFeasibleSet_subset_Icc (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliFeasibleSet f B b ⊆ Set.Icc 0 1 := by
  rintro a ⟨ha, -⟩; exact ha

/-- `bernoulliFeasibleSet f B b` is bounded below by `0`. -/
theorem bddBelow_bernoulliFeasibleSet (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    BddBelow (bernoulliFeasibleSet f B b) :=
  ⟨0, fun _ ha ↦ ha.1.1⟩

/-- `bernoulliFeasibleSet f B b` is bounded above by `1`. -/
theorem bddAbove_bernoulliFeasibleSet (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    BddAbove (bernoulliFeasibleSet f B b) :=
  ⟨1, fun _ ha ↦ ha.1.2⟩

/-- When `f 1 = 0`, the reference parameter `(b : ℝ)` belongs to `bernoulliFeasibleSet f B b`. -/
theorem self_mem_bernoulliFeasibleSet {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) (b : unitInterval) :
    (b : ℝ) ∈ bernoulliFeasibleSet f B b :=
  ⟨b.2, by simp [csiszarFDiv_self hf1]⟩

/-- When `f 1 = 0`, `bernoulliFeasibleSet f B b` is nonempty. -/
theorem bernoulliFeasibleSet_nonempty {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) (b : unitInterval) :
    (bernoulliFeasibleSet f B b).Nonempty :=
  ⟨b, self_mem_bernoulliFeasibleSet hf1 B b⟩

/-- Monotonicity of `bernoulliFeasibleSet f B b` with respect to the divergence budget `B`. -/
theorem bernoulliFeasibleSet_mono {f : ℝ → ℝ} {B₁ B₂ : ℝ≥0∞} (hB : B₁ ≤ B₂) (b : unitInterval) :
    bernoulliFeasibleSet f B₁ b ⊆ bernoulliFeasibleSet f B₂ b := by
  rintro a ⟨ha, hle⟩; exact ⟨ha, hle.trans hB⟩

/-- Nonnegativity of the lower Bernoulli `f`-divergence inverse. -/
theorem bernoulliLowerInv_nonneg (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    0 ≤ bernoulliLowerInv f B b := by
  rw [bernoulliLowerInv_apply]
  exact Real.sInf_nonneg fun _ ha ↦ ha.1.1

/-- When `f 1 = 0`, `bernoulliLowerInv f B b ≤ b`. -/
theorem bernoulliLowerInv_le_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliLowerInv f B b ≤ (b : ℝ) :=
  csInf_le (bddBelow_bernoulliFeasibleSet f B b) (self_mem_bernoulliFeasibleSet hf1 B b)

/-- When `f 1 = 0`, `b ≤ bernoulliUpperInv f B b`. -/
theorem self_le_bernoulliUpperInv {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) (b : unitInterval) :
    (b : ℝ) ≤ bernoulliUpperInv f B b :=
  le_csSup (bddAbove_bernoulliFeasibleSet f B b) (self_mem_bernoulliFeasibleSet hf1 B b)

/-- Upper bound `bernoulliUpperInv f B b ≤ 1` for the upper Bernoulli `f`-divergence inverse. -/
theorem bernoulliUpperInv_le_one (f : ℝ → ℝ) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliUpperInv f B b ≤ 1 := by
  rw [bernoulliUpperInv_apply]
  rcases (bernoulliFeasibleSet f B b).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact zero_le_one
  · exact csSup_le hne fun _ ha ↦ ha.1.2

/-- When `f 1 = 0`, `bernoulliLowerInv f B b ∈ [0, 1]`. -/
theorem bernoulliLowerInv_mem_Icc {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliLowerInv f B b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bernoulliLowerInv_nonneg f B b, (bernoulliLowerInv_le_self hf1 B b).trans b.2.2⟩

/-- When `f 1 = 0`, `bernoulliUpperInv f B b ∈ [0, 1]`. -/
theorem bernoulliUpperInv_mem_Icc {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) (b : unitInterval) :
    bernoulliUpperInv f B b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨b.2.1.trans (self_le_bernoulliUpperInv hf1 B b), bernoulliUpperInv_le_one f B b⟩

/-- Sandwich bound for any `a : unitInterval` satisfying the Bernoulli `f`-divergence constraint
`csiszarFDiv f (bernoulliMeasure true false a) (bernoulliMeasure true false b) ≤ B`. -/
theorem bernoulliLowerInv_le_and_le_bernoulliUpperInv {f : ℝ → ℝ} {B : ℝ≥0∞}
    {a b : unitInterval}
    (hle : csiszarFDiv f (bernoulliMeasure true false a) (bernoulliMeasure true false b) ≤ B) :
    bernoulliLowerInv f B b ≤ (a : ℝ) ∧ (a : ℝ) ≤ bernoulliUpperInv f B b := by
  have hmem : (a : ℝ) ∈ bernoulliFeasibleSet f B b := ⟨a.2, hle⟩
  exact ⟨csInf_le (bddBelow_bernoulliFeasibleSet f B b) hmem,
    le_csSup (bddAbove_bernoulliFeasibleSet f B b) hmem⟩

/-- Greatest-lower-bound criterion for `bernoulliLowerInv f B b` when `f 1 = 0`. -/
theorem le_bernoulliLowerInv_of_forall {f : ℝ → ℝ} (hf1 : f 1 = 0) {B : ℝ≥0∞} {b : unitInterval}
    {c : ℝ}
    (hc : ∀ a : unitInterval,
      csiszarFDiv f (bernoulliMeasure true false a) (bernoulliMeasure true false b) ≤ B →
        c ≤ (a : ℝ)) :
    c ≤ bernoulliLowerInv f B b := by
  rw [bernoulliLowerInv_apply]
  exact le_csInf (bernoulliFeasibleSet_nonempty hf1 B b) fun a ⟨ha, hdiv⟩ ↦ hc ⟨a, ha⟩ hdiv

/-- Antitonicity of `bernoulliLowerInv f B b` in the divergence budget `B` when `f 1 = 0`. -/
theorem bernoulliLowerInv_anti {f : ℝ → ℝ} (hf1 : f 1 = 0) {B₁ B₂ : ℝ≥0∞} (hB : B₁ ≤ B₂)
    (b : unitInterval) :
    bernoulliLowerInv f B₂ b ≤ bernoulliLowerInv f B₁ b :=
  csInf_le_csInf (bddBelow_bernoulliFeasibleSet f B₂ b) (bernoulliFeasibleSet_nonempty hf1 B₁ b)
    (bernoulliFeasibleSet_mono hB b)

/-- Monotonicity of `bernoulliUpperInv f B b` in the divergence budget `B` when `f 1 = 0`. -/
theorem bernoulliUpperInv_mono {f : ℝ → ℝ} (hf1 : f 1 = 0) {B₁ B₂ : ℝ≥0∞} (hB : B₁ ≤ B₂)
    (b : unitInterval) :
    bernoulliUpperInv f B₁ b ≤ bernoulliUpperInv f B₂ b :=
  csSup_le_csSup (bddAbove_bernoulliFeasibleSet f B₂ b) (bernoulliFeasibleSet_nonempty hf1 B₁ b)
    (bernoulliFeasibleSet_mono hB b)

/-! ### 2. Generalized Interactive Fano Inequality -/

private noncomputable def unifIcc01 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance isProbabilityMeasure_unifIcc01 : IsProbabilityMeasure unifIcc01 where
  measure_univ := by
    simp [unifIcc01, Real.volume_Icc]

/-- Randomized binary reduction statistic `decide (p.2 ≤ φ (L p.1))` comparing an auxiliary uniform
draw `p.2 ∈ [0, 1]` against the transformed loss `φ (L p.1)`. -/
noncomputable def binaryReductionStat {Ω : Type*} (L : Ω → ℝ) (φ : ℝ → ℝ) (p : Ω × ℝ) : Bool :=
  decide (p.2 ≤ φ (L p.1))

/-- Unapplied definitional equality for `binaryReductionStat`. -/
theorem binaryReductionStat_def {Ω : Type*} (L : Ω → ℝ) (φ : ℝ → ℝ) :
    binaryReductionStat L φ = fun p : Ω × ℝ ↦ decide (p.2 ≤ φ (L p.1)) := by rfl

@[simp, grind =]
theorem binaryReductionStat_apply {Ω : Type*} (L : Ω → ℝ) (φ : ℝ → ℝ) (p : Ω × ℝ) :
    binaryReductionStat L φ p = decide (p.2 ≤ φ (L p.1)) := by rfl

/-- Measurability of `binaryReductionStat L φ` when `L` and `φ` are measurable. -/
theorem measurable_binaryReductionStat {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → ℝ} (hL : Measurable L) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (binaryReductionStat L φ) := by
  let S : Set (Ω × ℝ) := {p | p.2 ≤ φ (L p.1)}
  have hS : MeasurableSet S := measurableSet_le measurable_snd ((hφ.comp hL).comp measurable_fst)
  have heq : binaryReductionStat L φ = (fun n : ℕ ↦ (n == 1)) ∘ S.indicator (fun _ ↦ 1) := by
    funext p
    by_cases hp : p.2 ≤ φ (L p.1)
    · have hpS : p ∈ S := hp
      simp [binaryReductionStat_apply, hp, Set.indicator_of_mem hpS]
    · have hpS : p ∉ S := hp
      simp [binaryReductionStat_apply, hp, Set.indicator_of_notMem hpS]
  rw [heq]
  exact Measurable.comp (fun _ _ ↦ trivial) (measurable_const.indicator hS)

private lemma map_prod_unifIcc01_decide_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g)
    (hg_bdd : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) :
    (P.prod unifIcc01).map (fun p : Ω × ℝ ↦ decide (p.2 ≤ g p.1)) =
      bernoulliMeasure true false ⟨∫ ω, g ω ∂P, integral_mem_Icc_of_mem_Icc P hg_bdd⟩ := by
  let S : Set (Ω × ℝ) := {p | p.2 ≤ g p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (hg.comp measurable_fst)
  let ind : Ω × ℝ → ℕ := S.indicator (fun _ ↦ 1)
  let toBool : ℕ → Bool := (· == 1)
  have hind : Measurable ind := measurable_const.indicator hS
  have htoBool : Measurable toBool := fun _ _ ↦ trivial
  have hfun : (fun p : Ω × ℝ ↦ decide (p.2 ≤ g p.1)) = toBool ∘ ind := by
    funext p
    by_cases hp : p.2 ≤ g p.1
    · have hpS : p ∈ S := hp
      simp [hp, toBool, ind, Set.indicator_of_mem hpS]
    · have hpS : p ∉ S := hp
      simp [hp, toBool, ind, Set.indicator_of_notMem hpS]
  have hprobS : (P.prod unifIcc01).real S = ∫ ω, g ω ∂P := by
    have hmeas_S : (P.prod unifIcc01) S = ENNReal.ofReal (∫ ω, g ω ∂P) := by
      rw [Measure.prod_apply hS]
      have hslice : ∀ ω : Ω, unifIcc01 (Prod.mk ω ⁻¹' S) = ENNReal.ofReal (g ω) := by
        intro ω
        have hpre : Prod.mk ω ⁻¹' S = Set.Iic (g ω) := rfl
        have hinter : Set.Iic (g ω) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (g ω) := by
          ext u
          simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans (hg_bdd ω).2⟩⟩
        rw [hpre, unifIcc01, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc,
          sub_zero]
      simp_rw [hslice]
      have hint : Integrable g P :=
        integrable_of_nonneg_of_le hg.aemeasurable (Filter.Eventually.of_forall hg_bdd)
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ω ↦ (hg_bdd ω).1)).symm
    rw [measureReal_def, hmeas_S,
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (hg_bdd ω).1)]
  rw [hfun, ← Measure.map_map htoBool hind,
    (hasLaw_indicator_bernoulliMeasure (1 : ℕ) hS.nullMeasurableSet
      (P := P.prod unifIcc01)).map_eq,
    map_bernoulliMeasure]
  congr 1
  exact Subtype.ext hprobS

/-- Pushforward of `P.prod (volume.restrict (Set.Icc 0 1))` under `binaryReductionStat L φ`
identifies with `bernoulliMeasure true false ⟨∫ ω, φ (L ω) ∂P, ...⟩`. -/
theorem map_binaryReductionStat_eq_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_bdd : ∀ ω, φ (L ω) ∈ Set.Icc (0 : ℝ) 1) :
    (P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map (binaryReductionStat L φ) =
      bernoulliMeasure true false
        ⟨∫ ω, φ (L ω) ∂P, integral_mem_Icc_of_mem_Icc P hφ_bdd⟩ :=
  map_prod_unifIcc01_decide_le P (hφ.comp hL) hφ_bdd

/-- General Markov-kernel form of the generalized interactive Fano `f`-divergence inequality:
comparing a joint law `μ ⊗ₘ κ` against a product reference `μ.prod Q` contracts under
`binaryReductionStat L φ` to a Bernoulli `f`-divergence bounded by `∫⁻ m, csiszarFDiv f (κ m) Q ∂μ`.
-/
theorem kernel_fano_bernoulli_fDiv_le {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    [MeasurableSpace.CountableOrCountablyGenerated M H]
    {μ : Measure M} [IsProbabilityMeasure μ] (κ : Kernel M H) [IsMarkovKernel κ]
    {Q : Measure H} [IsProbabilityMeasure Q]
    {L : M × H → ℝ} (hL : Measurable L) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_bdd : ∀ m h, φ (L (m, h)) ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    csiszarFDiv f
      (bernoulliMeasure true false
        ⟨∫ p, φ (L p) ∂(μ ⊗ₘ κ),
          integral_mem_Icc_of_mem_Icc (μ ⊗ₘ κ) fun p ↦ hφ_bdd p.1 p.2⟩)
      (bernoulliMeasure true false ⟨refExpectedTransform μ Q L φ,
        refExpectedTransform_mem_Icc hφ_bdd⟩) ≤
      ∫⁻ m, csiszarFDiv f (κ m) Q ∂μ := by
  set P₀ : Measure (M × H) := μ ⊗ₘ κ
  set P₁ : Measure (M × H) := μ.prod Q
  have hlaw₀ : bernoulliMeasure true false
      ⟨∫ p, φ (L p) ∂P₀, integral_mem_Icc_of_mem_Icc P₀ fun p ↦ hφ_bdd p.1 p.2⟩ =
      (P₀.prod unifIcc01).map (binaryReductionStat L φ) :=
    (map_prod_unifIcc01_decide_le P₀ (hφ.comp hL) fun p ↦ hφ_bdd p.1 p.2).symm
  have hlaw₁ : bernoulliMeasure true false
      ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩ =
      (P₁.prod unifIcc01).map (binaryReductionStat L φ) :=
    (map_prod_unifIcc01_decide_le P₁ (hφ.comp hL) fun p ↦ hφ_bdd p.1 p.2).symm
  calc csiszarFDiv f
        (bernoulliMeasure true false
          ⟨∫ p, φ (L p) ∂P₀, integral_mem_Icc_of_mem_Icc P₀ fun p ↦ hφ_bdd p.1 p.2⟩)
        (bernoulliMeasure true false
          ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩)
      = csiszarFDiv f ((P₀.prod unifIcc01).map (binaryReductionStat L φ))
          ((P₁.prod unifIcc01).map (binaryReductionStat L φ)) := by rw [hlaw₀, hlaw₁]
    _ ≤ csiszarFDiv f (P₀.prod unifIcc01) (P₁.prod unifIcc01) :=
        csiszarFDiv_map_le hf hf1 _ _ (measurable_binaryReductionStat hL hφ)
    _ = csiszarFDiv f P₀ P₁ := csiszarFDiv_prod_right hf P₀ P₁ unifIcc01
    _ = ∫⁻ m, csiszarFDiv f (κ m) Q ∂μ := csiszarFDiv_compProd_const_right hf μ κ Q

/-- General Markov-kernel two-sided Bernoulli `f`-divergence inverse bound on
`∫ p, φ (L p) ∂(μ ⊗ₘ κ)`. -/
theorem kernel_fano_two_sided {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    [MeasurableSpace.CountableOrCountablyGenerated M H]
    {μ : Measure M} [IsProbabilityMeasure μ] (κ : Kernel M H) [IsMarkovKernel κ]
    {Q : Measure H} [IsProbabilityMeasure Q]
    {L : M × H → ℝ} (hL : Measurable L) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_bdd : ∀ m h, φ (L (m, h)) ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    bernoulliLowerInv f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ)
        ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩ ≤
      (∫ p, φ (L p) ∂(μ ⊗ₘ κ)) ∧
    (∫ p, φ (L p) ∂(μ ⊗ₘ κ)) ≤
      bernoulliUpperInv f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ)
        ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩ :=
  bernoulliLowerInv_le_and_le_bernoulliUpperInv
    (kernel_fano_bernoulli_fDiv_le κ hL hφ hφ_bdd hf hf1)

/-- Generalized interactive Fano `f`-divergence inequality: the Bernoulli `f`-divergence between the
model-dependent expected transform `expectedTransform μ env alg L φ` and the reference expected
transform `refExpectedTransform μ Q L φ` is bounded above by `avgFDivergence f μ env alg Q`. -/
theorem generalized_fano_bernoulli_fDiv_le {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_bdd : ∀ m h, φ (L (m, h)) ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    csiszarFDiv f
      (bernoulliMeasure true false
        ⟨expectedTransform μ env alg L φ, expectedTransform_mem_Icc hφ_bdd⟩)
      (bernoulliMeasure true false
        ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩) ≤
      avgFDivergence f μ env alg Q := by
  simpa only [expectedTransform_apply, bayesianJointLaw_def, avgFDivergence_apply,
    transcriptLaw_apply] using
    kernel_fano_bernoulli_fDiv_le (transcriptKernel env alg) hL hφ hφ_bdd hf hf1

/-- Generalized interactive Fano two-sided inversion bound: `expectedTransform μ env alg L φ` is
sandwiched between `bernoulliLowerInv` and `bernoulliUpperInv` at budget
`avgFDivergence f μ env alg Q` and reference parameter `refExpectedTransform μ Q L φ`. -/
theorem generalized_fano_two_sided {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_bdd : ∀ m h, φ (L (m, h)) ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    bernoulliLowerInv f (avgFDivergence f μ env alg Q)
        ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩ ≤
      expectedTransform μ env alg L φ ∧
    expectedTransform μ env alg L φ ≤
      bernoulliUpperInv f (avgFDivergence f μ env alg Q)
        ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩ :=
  bernoulliLowerInv_le_and_le_bernoulliUpperInv
    (generalized_fano_bernoulli_fDiv_le env alg hL hφ hφ_bdd hf hf1)

private lemma integral_indicator_Ici_comp_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {L : Ω → ℝ} (hL : Measurable L) (t₀ : ℝ) :
    (∫ ω, (Set.Ici t₀).indicator (1 : ℝ → ℝ) (L ω) ∂P) = P.real {ω | t₀ ≤ L ω} := by
  have heq : (fun ω ↦ (Set.Ici t₀).indicator (1 : ℝ → ℝ) (L ω)) =
      {ω | t₀ ≤ L ω}.indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases h : t₀ ≤ L ω
    · have h1 : L ω ∈ Set.Ici t₀ := h
      have h2 : ω ∈ {ω | t₀ ≤ L ω} := h
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : L ω ∉ Set.Ici t₀ := h
      have h2 : ω ∉ {ω | t₀ ≤ L ω} := h
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [heq]
  exact integral_indicator_one (measurableSet_Ici.preimage hL)

/-- Single-threshold tail-event specialization of the generalized interactive Fano inequality,
obtained by choosing `φ = (Set.Ici t₀).indicator 1`. -/
theorem generalized_fano_tail_prob_fDiv_le {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L) (t₀ : ℝ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    csiszarFDiv f
      (bernoulliMeasure true false
        ⟨(bayesianJointLaw μ env alg).real {p | t₀ ≤ L p}, by simp⟩)
      (bernoulliMeasure true false
        ⟨(μ.prod Q).real {p | t₀ ≤ L p}, by simp⟩) ≤
      avgFDivergence f μ env alg Q := by
  let φ : ℝ → ℝ := (Set.Ici t₀).indicator 1
  have hφ : Measurable φ := measurable_const.indicator measurableSet_Ici
  have hφ_bdd : ∀ m h, φ (L (m, h)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro m h
    dsimp [φ]
    by_cases ht : L (m, h) ∈ Set.Ici t₀
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  have hexp : expectedTransform μ env alg L φ =
      (bayesianJointLaw μ env alg).real {p | t₀ ≤ L p} := by
    rw [expectedTransform_apply]
    exact integral_indicator_Ici_comp_eq_measureReal (bayesianJointLaw μ env alg) hL t₀
  have href : refExpectedTransform μ Q L φ = (μ.prod Q).real {p | t₀ ≤ L p} := by
    rw [refExpectedTransform_apply]
    exact integral_indicator_Ici_comp_eq_measureReal (μ.prod Q) hL t₀
  have hmain := generalized_fano_bernoulli_fDiv_le (μ := μ) env alg (Q := Q) hL hφ hφ_bdd hf hf1
  have hp₁ : (⟨(bayesianJointLaw μ env alg).real {p | t₀ ≤ L p}, by simp⟩ : unitInterval) =
      ⟨expectedTransform μ env alg L φ, expectedTransform_mem_Icc hφ_bdd⟩ :=
    Subtype.ext hexp.symm
  have hp₂ : (⟨(μ.prod Q).real {p | t₀ ≤ L p}, by simp⟩ : unitInterval) =
      ⟨refExpectedTransform μ Q L φ, refExpectedTransform_mem_Icc hφ_bdd⟩ :=
    Subtype.ext href.symm
  rwa [hp₁, hp₂]

/-- Two-sided Bernoulli inverse bound on the tail probability `ℙ_{μ, alg}(L ≥ t₀)` via the
reference tail probability `(μ.prod Q)(L ≥ t₀)`. -/
theorem generalized_fano_tail_prob_two_sided {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L) (t₀ : ℝ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    bernoulliLowerInv f (avgFDivergence f μ env alg Q)
        ⟨(μ.prod Q).real {p | t₀ ≤ L p}, by simp⟩ ≤
      (bayesianJointLaw μ env alg).real {p | t₀ ≤ L p} ∧
    (bayesianJointLaw μ env alg).real {p | t₀ ≤ L p} ≤
      bernoulliUpperInv f (avgFDivergence f μ env alg Q)
        ⟨(μ.prod Q).real {p | t₀ ≤ L p}, by simp⟩ :=
  bernoulliLowerInv_le_and_le_bernoulliUpperInv
    (generalized_fano_tail_prob_fDiv_le env alg hL t₀ hf hf1)

/-! ### 3. Fixed-Prior Bayesian CVaR Lower Bound and Reverse-KL Bernoulli Inverse -/

/-- Normalized hinge transform `max (ℓ - s) 0 / L_max` mapping bounded losses `ℓ ∈ [0, L_max]`
into `[0, 1]` for thresholds `s ∈ [0, L_max]`. -/
noncomputable def hingeTransform (L_max s ℓ : ℝ) : ℝ :=
  max (ℓ - s) 0 / L_max

/-- Unapplied definitional equality for `hingeTransform`. -/
theorem hingeTransform_def (L_max s : ℝ) :
    hingeTransform L_max s = fun ℓ ↦ max (ℓ - s) 0 / L_max := by rfl

@[simp, grind =]
theorem hingeTransform_apply (L_max s ℓ : ℝ) :
    hingeTransform L_max s ℓ = max (ℓ - s) 0 / L_max := by rfl

/-- Measurability of `hingeTransform L_max s`. -/
theorem measurable_hingeTransform (L_max s : ℝ) : Measurable (hingeTransform L_max s) := by
  rw [hingeTransform_def]; fun_prop

/-- Normalized reference excess loss `L_max⁻¹ * ∫ p, max (L p - s) 0 ∂(μ.prod Q)` under
independent model `M ~ μ` and reference transcript distribution `Q`. -/
noncomputable def refExcessLoss {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (μ : Measure M) (Q : Measure H) (L_max : ℝ) (L : M × H → ℝ) (s : ℝ) : ℝ :=
  L_max⁻¹ * ∫ p, max (L p - s) 0 ∂(μ.prod Q)

/-- Unapplied definitional equality for `refExcessLoss`. -/
theorem refExcessLoss_def {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (μ : Measure M) (Q : Measure H) (L_max : ℝ) (L : M × H → ℝ) :
    refExcessLoss μ Q L_max L = fun s ↦ L_max⁻¹ * ∫ p, max (L p - s) 0 ∂(μ.prod Q) := by rfl

@[simp, grind =]
theorem refExcessLoss_apply {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (μ : Measure M) (Q : Measure H) (L_max : ℝ) (L : M × H → ℝ) (s : ℝ) :
    refExcessLoss μ Q L_max L s = L_max⁻¹ * ∫ p, max (L p - s) 0 ∂(μ.prod Q) := by rfl

/-- Identification of `refExpectedTransform` under `hingeTransform L_max s` with `refExcessLoss`. -/
theorem refExpectedTransform_hingeTransform_eq {M H : Type*} [MeasurableSpace M]
    [MeasurableSpace H] (μ : Measure M) (Q : Measure H) (L_max : ℝ) (L : M × H → ℝ) (s : ℝ) :
    refExpectedTransform μ Q L (hingeTransform L_max s) = refExcessLoss μ Q L_max L s := by
  rw [refExpectedTransform_apply, refExcessLoss_apply]
  simp_rw [hingeTransform_apply]
  rw [integral_div, div_eq_inv_mul]

/-- Identification of `expectedTransform` under `hingeTransform L_max s` with the scaled Bayesian
excess-loss expectation. -/
theorem expectedTransform_hingeTransform_eq {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (L_max : ℝ) (L : M × Transcript A Y T → ℝ) (s : ℝ) :
    expectedTransform μ env alg L (hingeTransform L_max s) =
      L_max⁻¹ * ∫ p, max (L p - s) 0 ∂(bayesianJointLaw μ env alg) := by
  rw [expectedTransform_apply]
  simp_rw [hingeTransform_apply]
  rw [integral_div, div_eq_inv_mul]

/-- When `0 < L_max`, `s ∈ [0, L_max]`, and `0 ≤ ℓ ≤ L_max`, `hingeTransform L_max s ℓ ∈ [0, 1]`. -/
theorem hingeTransform_mem_Icc {L_max s ℓ : ℝ} (hLmax : 0 < L_max)
    (hs : s ∈ Set.Icc (0 : ℝ) L_max) (hℓ : 0 ≤ ℓ ∧ ℓ ≤ L_max) :
    hingeTransform L_max s ℓ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hingeTransform_apply]
  refine ⟨div_nonneg (le_max_right _ _) hLmax.le, (div_le_one hLmax).mpr ?_⟩
  exact max_le (by linarith [hs.1, hℓ.2]) hLmax.le

/-- When `0 < L_max`, `s ∈ [0, L_max]`, and `0 ≤ L ≤ L_max` pointwise, `refExcessLoss μ Q L_max L s`
belongs to `[0, 1]`. -/
theorem refExcessLoss_mem_Icc {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    {μ : Measure M} [IsProbabilityMeasure μ] {Q : Measure H} [IsProbabilityMeasure Q]
    {L_max s : ℝ} (hLmax : 0 < L_max) (hs : s ∈ Set.Icc (0 : ℝ) L_max)
    {L : M × H → ℝ} (hL_bdd : ∀ m h, 0 ≤ L (m, h) ∧ L (m, h) ≤ L_max) :
    refExcessLoss μ Q L_max L s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← refExpectedTransform_hingeTransform_eq]
  exact refExpectedTransform_mem_Icc fun m h ↦ hingeTransform_mem_Icc hLmax hs (hL_bdd m h)

/-- Real-valued fixed-prior Bayesian CVaR lower bound for bounded nonnegative losses `0 ≤ L ≤ L_max`
via Bernoulli `f`-divergence inversion of the normalized hinge transform across `s ∈ [0, L_max]`. -/
theorem bayesian_cvar_lower_bound {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {α L_max : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max)
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L)
    (hL_bdd : ∀ p, 0 ≤ L p ∧ L p ≤ L_max)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    (⨅ s : Set.Icc (0 : ℝ) L_max,
      s.1 + L_max / (1 - α) *
        bernoulliLowerInv f (avgFDivergence f μ env alg Q)
          ⟨refExcessLoss μ Q L_max L s.1,
            refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩) ≤
      bayesianCVaRReal μ env alg α L := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have : Nonempty (Set.Icc (0 : ℝ) L_max) := ⟨⟨0, le_rfl, hLmax.le⟩⟩
  rw [bayesianCVaRReal_apply, rvExpectedShortfall_eq_iInf_Icc hα hLmax.le hL.aemeasurable hL_bdd]
  have hbdd : BddBelow (Set.range fun s : Set.Icc (0 : ℝ) L_max ↦
      s.1 + L_max / (1 - α) *
        bernoulliLowerInv f (avgFDivergence f μ env alg Q)
          ⟨refExcessLoss μ Q L_max L s.1,
            refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact add_nonneg s.2.1 (mul_nonneg (div_nonneg hLmax.le h1α.le)
      (bernoulliLowerInv_nonneg _ _ _))
  refine ciInf_mono hbdd fun s ↦ ?_
  have hfano := (generalized_fano_two_sided (μ := μ) env alg (Q := Q) hL
    (measurable_hingeTransform L_max s.1)
    (fun m h ↦ hingeTransform_mem_Icc hLmax s.2 (hL_bdd (m, h))) hf hf1).1
  have hb_eq : (⟨refExpectedTransform μ Q L (hingeTransform L_max s.1),
      refExpectedTransform_mem_Icc
        fun m h ↦ hingeTransform_mem_Icc hLmax s.2 (hL_bdd (m, h))⟩ : unitInterval) =
      ⟨refExcessLoss μ Q L_max L s.1,
        refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩ :=
    Subtype.ext (refExpectedTransform_hingeTransform_eq μ Q L_max L s.1)
  rw [hb_eq, expectedTransform_hingeTransform_eq] at hfano
  have hexcess : L_max * bernoulliLowerInv f (avgFDivergence f μ env alg Q)
      ⟨refExcessLoss μ Q L_max L s.1,
        refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩ ≤
      ∫ p, max (L p - s.1) 0 ∂(bayesianJointLaw μ env alg) := by
    have hmul := mul_le_mul_of_nonneg_left hfano hLmax.le
    rwa [← mul_assoc, mul_inv_cancel₀ hLmax.ne', one_mul] at hmul
  have hscaled := mul_le_mul_of_nonneg_left hexcess (inv_nonneg.mpr h1α.le)
  have hrew : (1 - α)⁻¹ * (L_max * bernoulliLowerInv f (avgFDivergence f μ env alg Q)
      ⟨refExcessLoss μ Q L_max L s.1,
        refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩) =
      L_max / (1 - α) * bernoulliLowerInv f (avgFDivergence f μ env alg Q)
        ⟨refExcessLoss μ Q L_max L s.1,
          refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩ := by ring
  linarith

/-- Extended `EReal`-valued fixed-prior Bayesian CVaR lower bound for bounded nonnegative losses
`0 ≤ L ≤ L_max`. -/
theorem bayesian_cvar_lower_bound_ereal {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {α L_max : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max)
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L)
    (hL_bdd : ∀ p, 0 ≤ L p ∧ L p ≤ L_max)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    (((⨅ s : Set.Icc (0 : ℝ) L_max,
      s.1 + L_max / (1 - α) *
        bernoulliLowerInv f (avgFDivergence f μ env alg Q)
          ⟨refExcessLoss μ Q L_max L s.1,
            refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩) : ℝ) : EReal) ≤
      bayesianCVaR μ env alg α L := by
  have hint : Integrable L (bayesianJointLaw μ env alg) :=
    integrable_of_nonneg_of_le hL.aemeasurable (Filter.Eventually.of_forall hL_bdd)
  rw [bayesianCVaR_eq_coe_bayesianCVaRReal hα hint, EReal.coe_le_coe_iff]
  exact bayesian_cvar_lower_bound env alg hα hLmax hL hL_bdd hf hf1

/-- Subclass infimum Bayesian CVaR lower bound over any subset `S` of interactive procedures. -/
theorem bayesian_cvar_subclass_inf_lower_bound {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (S : Set (ISDMProcedure A Y T)) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {α L_max : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max)
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L)
    (hL_bdd : ∀ p, 0 ≤ L p ∧ L p ≤ L_max)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    (⨅ alg ∈ S,
      (((⨅ s : Set.Icc (0 : ℝ) L_max,
        s.1 + L_max / (1 - α) *
          bernoulliLowerInv f (avgFDivergence f μ env alg Q)
            ⟨refExcessLoss μ Q L_max L s.1,
              refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩) : ℝ) : EReal)) ≤
      ⨅ alg ∈ S, bayesianCVaR μ env alg α L :=
  iInf₂_mono fun alg _ ↦ bayesian_cvar_lower_bound_ereal env alg hα hLmax hL hL_bdd hf hf1

/-- Uniform-budget subclass infimum Bayesian CVaR lower bound: if `avgFDivergence f μ env alg Q ≤ B`
for every procedure `alg ∈ S`, the lower bound with budget `B` holds uniformly across `S`. -/
theorem bayesian_cvar_subclass_inf_lower_bound_of_budget {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (S : Set (ISDMProcedure A Y T)) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {α L_max : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max)
    {L : M × Transcript A Y T → ℝ} (hL : Measurable L)
    (hL_bdd : ∀ p, 0 ≤ L p ∧ L p ≤ L_max)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {B : ℝ≥0∞} (hB : ∀ alg ∈ S, avgFDivergence f μ env alg Q ≤ B) :
    (((⨅ s : Set.Icc (0 : ℝ) L_max,
      s.1 + L_max / (1 - α) *
        bernoulliLowerInv f B
          ⟨refExcessLoss μ Q L_max L s.1,
            refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩) : ℝ) : EReal) ≤
      ⨅ alg ∈ S, bayesianCVaR μ env alg α L := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have : Nonempty (Set.Icc (0 : ℝ) L_max) := ⟨⟨0, le_rfl, hLmax.le⟩⟩
  refine le_iInf₂ fun alg halg ↦ ?_
  refine (EReal.coe_le_coe_iff.mpr ?_).trans
    (bayesian_cvar_lower_bound_ereal (μ := μ) env alg (Q := Q) hα hLmax hL hL_bdd hf hf1)
  have hbdd : BddBelow (Set.range fun s : Set.Icc (0 : ℝ) L_max ↦
      s.1 + L_max / (1 - α) *
        bernoulliLowerInv f B
          ⟨refExcessLoss μ Q L_max L s.1,
            refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hL_bdd (m, h)⟩) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact add_nonneg s.2.1 (mul_nonneg (div_nonneg hLmax.le h1α.le)
      (bernoulliLowerInv_nonneg _ _ _))
  refine ciInf_mono hbdd fun s ↦ add_le_add le_rfl ?_
  exact mul_le_mul_of_nonneg_left (bernoulliLowerInv_anti hf1 (hB alg halg) _)
    (div_nonneg hLmax.le h1α.le)

/-- Reverse-KL identification of `avgFDivergence`: for generator `u ↦ -Real.log u`, the
prior-averaged `f`-divergence equals `∫⁻ m, klDiv Q (transcriptLaw env alg m) ∂μ`. -/
theorem avgFDivergence_neg_log {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (Q : Measure (Transcript A Y T)) [IsProbabilityMeasure Q] :
    avgFDivergence (fun u ↦ -Real.log u) μ env alg Q =
      ∫⁻ m, klDiv Q (transcriptLaw env alg m) ∂μ := by
  rw [avgFDivergence_apply]
  exact lintegral_congr fun m ↦ csiszarFDiv_neg_log (transcriptLaw env alg m) Q

/-- Exponential lower bound on `a : unitInterval` from an upper bound
`klDiv (bernoulliMeasure true false b) (bernoulliMeasure true false a) ≤ ENNReal.ofReal B`
on reverse binary Kullback–Leibler divergence for `0 < b` and `0 ≤ B`. -/
theorem reverse_kl_bernoulli_lower_bound {a b : unitInterval} (hb0 : 0 < (b : ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hkl : klDiv (bernoulliMeasure true false b) (bernoulliMeasure true false a) ≤
      ENNReal.ofReal B) :
    Real.exp (-(B + Real.binEntropy (b : ℝ)) / (b : ℝ)) ≤ (a : ℝ) := by
  rw [← binaryKL_def b a] at hkl
  have ha0 : 0 < (a : ℝ) := by
    rcases (unitInterval.nonneg a).eq_or_lt with ha_eq | ha_pos
    · exfalso
      have ha_zero : a = 0 := Subtype.ext ha_eq.symm
      have hb_ne : b ≠ 0 := fun hb_z ↦ hb0.ne' (congrArg Subtype.val hb_z)
      rw [ha_zero, binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ absurd h hb_ne] at hkl
      exact ENNReal.ofReal_ne_top (top_unique hkl)
    · exact ha_pos
  rcases (unitInterval.le_one b).eq_or_lt with hb1 | hb1
  · have hb_one : b = 1 := Subtype.ext hb1
    rw [hb_one, binaryKL_one_left ha0] at hkl
    have hlog : -Real.log (a : ℝ) ≤ B := (ENNReal.ofReal_le_ofReal_iff hB).mp hkl
    rw [hb1, Real.binEntropy_one, add_zero, div_one, ← Real.exp_log ha0]
    exact Real.exp_le_exp.mpr (by linarith)
  · have ha1 : (a : ℝ) < 1 := by
      rcases (unitInterval.le_one a).eq_or_lt with ha_eq | ha_lt
      · exfalso
        have ha_one : a = 1 := Subtype.ext ha_eq
        have hb_ne : b ≠ 1 := fun hb_o ↦ hb1.ne (congrArg Subtype.val hb_o)
        rw [ha_one, binaryKL_one_right, ite_eq_right_iff.mpr fun h ↦ absurd h hb_ne] at hkl
        exact ENNReal.ofReal_ne_top (top_unique hkl)
      · exact ha_lt
    rw [binaryKL_of_pos_of_lt_one b ha0 ha1] at hkl
    have hreal : (b : ℝ) * Real.log ((b : ℝ) / a) +
        (1 - (b : ℝ)) * Real.log ((1 - (b : ℝ)) / (1 - a)) ≤ B :=
      (ENNReal.ofReal_le_ofReal_iff hB).mp hkl
    have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr hb1
    have h1a_pos : 0 < 1 - (a : ℝ) := sub_pos.mpr ha1
    rw [Real.log_div hb0.ne' ha0.ne', Real.log_div h1b_pos.ne' h1a_pos.ne'] at hreal
    have hent : Real.binEntropy (b : ℝ) =
        -((b : ℝ) * Real.log (b : ℝ)) - (1 - (b : ℝ)) * Real.log (1 - (b : ℝ)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      ring
    have hlog1a : Real.log (1 - (a : ℝ)) ≤ 0 :=
      Real.log_nonpos h1a_pos.le (by linarith)
    have hprod_np : (1 - (b : ℝ)) * Real.log (1 - (a : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1b_pos.le hlog1a
    have hlin : -(b : ℝ) * Real.log (a : ℝ) ≤ B + Real.binEntropy (b : ℝ) := by linarith
    have hdiv : -(B + Real.binEntropy (b : ℝ)) / (b : ℝ) ≤ Real.log (a : ℝ) := by
      rw [div_le_iff₀ hb0]
      linarith
    rw [← Real.exp_log ha0]
    exact Real.exp_le_exp.mpr hdiv

/-- General `β`-threshold lower bound on the reverse-KL Bernoulli inverse: whenever `0 < β ≤ b`,
`0 ≤ B`, and `B_f ≤ ENNReal.ofReal B`,
`(1 / 2 ^ (1 / β)) * Real.exp (-B / β) ≤ bernoulliLowerInv (fun u ↦ -Real.log u) B_f b`. -/
theorem bernoulliLowerInv_reverse_kl_ge_of_beta {β B : ℝ} {B_f : ℝ≥0∞} {b : unitInterval}
    (hβ0 : 0 < β) (hβb : β ≤ (b : ℝ)) (hB : 0 ≤ B) (hBf : B_f ≤ ENNReal.ofReal B) :
    (1 / (2 : ℝ) ^ (1 / β)) * Real.exp (-B / β) ≤
      bernoulliLowerInv (fun u ↦ -Real.log u) B_f b := by
  have hf1 : (fun u : ℝ ↦ -Real.log u) 1 = 0 := by simp
  refine le_bernoulliLowerInv_of_forall hf1 fun a ha ↦ ?_
  rw [csiszarFDiv_neg_log] at ha
  have hb0 : 0 < (b : ℝ) := hβ0.trans_le hβb
  have hrev := reverse_kl_bernoulli_lower_bound hb0 hB (ha.trans hBf)
  have hent_nn : 0 ≤ Real.binEntropy (b : ℝ) := Real.binEntropy_nonneg b.2.1 b.2.2
  have hent_le : Real.binEntropy (b : ℝ) ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hquot : (B + Real.binEntropy (b : ℝ)) / (b : ℝ) ≤ (B + Real.log 2) / β := by
    calc (B + Real.binEntropy (b : ℝ)) / (b : ℝ)
        ≤ (B + Real.log 2) / (b : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add le_rfl hent_le) hb0.le
      _ = (B + Real.log 2) * (b : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (B + Real.log 2) * β⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hβ0 hβb)
            (add_nonneg hB (hent_nn.trans hent_le))
      _ = (B + Real.log 2) / β := (div_eq_mul_inv _ _).symm
  have hlhs_eq : (1 / (2 : ℝ) ^ (1 / β)) * Real.exp (-B / β) =
      Real.exp (-(B + Real.log 2) / β) := by
    rw [Real.rpow_def_of_pos two_pos, one_div (Real.exp _), ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hlhs_eq]
  have hneg : -(B + Real.log 2) / β ≤ -(B + Real.binEntropy (b : ℝ)) / (b : ℝ) := by
    rw [neg_div, neg_div]
    exact neg_le_neg hquot
  exact (Real.exp_le_exp.mpr hneg).trans hrev

/-- Exact `ENNReal.ofReal B` specialization of `bernoulliLowerInv_reverse_kl_ge_of_beta`. -/
theorem bernoulliLowerInv_reverse_kl_ge_of_beta_ofReal {β B : ℝ} {b : unitInterval}
    (hβ0 : 0 < β) (hβb : β ≤ (b : ℝ)) (hB : 0 ≤ B) :
    (1 / (2 : ℝ) ^ (1 / β)) * Real.exp (-B / β) ≤
      bernoulliLowerInv (fun u ↦ -Real.log u) (ENNReal.ofReal B) b :=
  bernoulliLowerInv_reverse_kl_ge_of_beta hβ0 hβb hB le_rfl

/-- Quarter-threshold specialization (`β = 1 / 4`) of the reverse-KL Bernoulli inverse lower bound:
for `1 / 4 ≤ b`, `0 ≤ B`, and `B_f ≤ ENNReal.ofReal B`,
`(1 / 16) * Real.exp (-4 * B) ≤ bernoulliLowerInv (fun u ↦ -Real.log u) B_f b`. -/
theorem bernoulliLowerInv_reverse_kl_ge_quarter {B : ℝ} {B_f : ℝ≥0∞} {b : unitInterval}
    (hb : (1 / 4 : ℝ) ≤ (b : ℝ)) (hB : 0 ≤ B) (hBf : B_f ≤ ENNReal.ofReal B) :
    (1 / 16 : ℝ) * Real.exp (-4 * B) ≤
      bernoulliLowerInv (fun u ↦ -Real.log u) B_f b := by
  have h := bernoulliLowerInv_reverse_kl_ge_of_beta (by norm_num : (0 : ℝ) < 1 / 4) hb hB hBf
  have hpow : (1 / (2 : ℝ) ^ (1 / (1 / 4 : ℝ))) = (1 / 16 : ℝ) := by norm_num
  have hexp : -B / (1 / 4 : ℝ) = -4 * B := by ring
  rwa [hpow, hexp] at h

/-- Exact `ENNReal.ofReal B` specialization of `bernoulliLowerInv_reverse_kl_ge_quarter`. -/
theorem bernoulliLowerInv_reverse_kl_ge_quarter_ofReal {B : ℝ} {b : unitInterval}
    (hb : (1 / 4 : ℝ) ≤ (b : ℝ)) (hB : 0 ≤ B) :
    (1 / 16 : ℝ) * Real.exp (-4 * B) ≤
      bernoulliLowerInv (fun u ↦ -Real.log u) (ENNReal.ofReal B) b :=
  bernoulliLowerInv_reverse_kl_ge_quarter hb hB le_rfl

/-- Exactness of Bernoulli inverses at zero reverse-KL budget: `bernoulliLowerInv` and
`bernoulliUpperInv` both equal `b`. -/
theorem bernoulliInv_neg_log_zero (b : unitInterval) :
    bernoulliLowerInv (fun u ↦ -Real.log u) 0 b = (b : ℝ) ∧
      bernoulliUpperInv (fun u ↦ -Real.log u) 0 b = (b : ℝ) := by
  have hset : bernoulliFeasibleSet (fun u ↦ -Real.log u) 0 b = {(b : ℝ)} := by
    ext a
    simp only [mem_bernoulliFeasibleSet, nonpos_iff_eq_zero, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨ha, h0⟩
      rw [csiszarFDiv_neg_log, ← binaryKL_def, binaryKL_eq_zero_iff] at h0
      exact (congrArg Subtype.val h0).symm
    · rintro rfl
      exact ⟨b.2, by simp⟩
  rw [bernoulliLowerInv_apply, bernoulliUpperInv_apply, hset, csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

/-! ### 4. Reusable Bayesian CVaR Reverse-KL Converse Template -/

/-- General `β`-threshold proxy-loss Bayesian CVaR reverse-KL converse template: if `0 ≤ ℓ ≤ L_max`
with `ℓ ≤ L` pointwise, `β ≤ refExcessLoss μ Q L_max ℓ s` for all `s ∈ [0, s₀]`, and the
prior-averaged reverse-KL budget is at most `ENNReal.ofReal B_bar`, then
`bayesianCVaR μ env alg α L` is bounded below by
`min s₀ (L_max / ((2 ^ (1 / β)) * (1 - α)) * Real.exp (-B_bar / β))`. -/
theorem bayesian_cvar_reverse_kl_beta_method {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {α L_max β s₀ B_bar : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max) (hβ : 0 < β)
    {ℓ L : M × Transcript A Y T → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_bdd : ∀ p, 0 ≤ ℓ p ∧ ℓ p ≤ L_max) (hℓL : ∀ p, ℓ p ≤ L p)
    (href : ∀ s ∈ Set.Icc (0 : ℝ) s₀, β ≤ refExcessLoss μ Q L_max ℓ s)
    (hB_nn : 0 ≤ B_bar)
    (hB_le : (∫⁻ m, klDiv Q (transcriptLaw env alg m) ∂μ) ≤ ENNReal.ofReal B_bar) :
    ((min s₀ (L_max / ((2 : ℝ) ^ (1 / β) * (1 - α)) * Real.exp (-B_bar / β)) : ℝ) : EReal) ≤
      bayesianCVaR μ env alg α L := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ -Real.log u) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have hf1 : (fun u : ℝ ↦ -Real.log u) 1 = 0 := by simp
  have : Nonempty (Set.Icc (0 : ℝ) L_max) := ⟨⟨0, le_rfl, hLmax.le⟩⟩
  have hmono : bayesianCVaR μ env alg α ℓ ≤ bayesianCVaR μ env alg α L := by
    rw [bayesianCVaR_apply, bayesianCVaR_apply]
    exact cvarEReal_mono hℓL
  refine le_trans ?_ hmono
  refine le_trans ?_
    (bayesian_cvar_lower_bound_ereal (μ := μ) env alg (Q := Q) hα hLmax hℓ_meas hℓ_bdd hcvx hf1)
  rw [EReal.coe_le_coe_iff]
  refine le_ciInf fun s ↦ ?_
  rcases le_or_gt s.1 s₀ with hs_le | hs_gt
  · have hb_ge : β ≤ refExcessLoss μ Q L_max ℓ s.1 := href s.1 ⟨s.2.1, hs_le⟩
    have hBf : avgFDivergence (fun u ↦ -Real.log u) μ env alg Q ≤ ENNReal.ofReal B_bar := by
      rwa [avgFDivergence_neg_log]
    have hinv := bernoulliLowerInv_reverse_kl_ge_of_beta
      (b := ⟨refExcessLoss μ Q L_max ℓ s.1,
        refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hℓ_bdd (m, h)⟩)
      hβ hb_ge hB_nn hBf
    have hmul := mul_le_mul_of_nonneg_left hinv (div_nonneg hLmax.le h1α.le)
    have hrew : L_max / (1 - α) * ((1 / (2 : ℝ) ^ (1 / β)) * Real.exp (-B_bar / β)) =
        L_max / ((2 : ℝ) ^ (1 / β) * (1 - α)) * Real.exp (-B_bar / β) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    exact (min_le_right _ _).trans (by linarith [s.2.1])
  · have hterm_nn : 0 ≤ L_max / (1 - α) *
        bernoulliLowerInv (fun u ↦ -Real.log u)
          (avgFDivergence (fun u ↦ -Real.log u) μ env alg Q)
          ⟨refExcessLoss μ Q L_max ℓ s.1,
            refExcessLoss_mem_Icc hLmax s.2 fun m h ↦ hℓ_bdd (m, h)⟩ :=
      mul_nonneg (div_nonneg hLmax.le h1α.le) (bernoulliLowerInv_nonneg _ _ _)
    exact (min_le_left _ _).trans (by linarith)

/-- Quarter-threshold (`β = 1 / 4`) proxy-loss Bayesian CVaR reverse-KL converse template: if
`0 ≤ ℓ ≤ L_max` with `ℓ ≤ L` pointwise, `1 / 4 ≤ refExcessLoss μ Q L_max ℓ s` for all
`s ∈ [0, s₀]`, and `(∫⁻ m, klDiv Q (transcriptLaw env alg m) ∂μ) ≤ ENNReal.ofReal B_bar`, then
`((min s₀ (L_max / (16 * (1 - α)) * Real.exp (-4 * B_bar)) : ℝ) : EReal) ≤
bayesianCVaR μ env alg α L`. -/
theorem bayesian_cvar_reverse_kl_quarter_method {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {α L_max s₀ B_bar : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max)
    {ℓ L : M × Transcript A Y T → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_bdd : ∀ p, 0 ≤ ℓ p ∧ ℓ p ≤ L_max) (hℓL : ∀ p, ℓ p ≤ L p)
    (href : ∀ s ∈ Set.Icc (0 : ℝ) s₀, (1 / 4 : ℝ) ≤ refExcessLoss μ Q L_max ℓ s)
    (hB_nn : 0 ≤ B_bar)
    (hB_le : (∫⁻ m, klDiv Q (transcriptLaw env alg m) ∂μ) ≤ ENNReal.ofReal B_bar) :
    ((min s₀ (L_max / (16 * (1 - α)) * Real.exp (-4 * B_bar)) : ℝ) : EReal) ≤
      bayesianCVaR μ env alg α L := by
  have h := bayesian_cvar_reverse_kl_beta_method env alg hα hLmax (by norm_num : (0 : ℝ) < 1 / 4)
    hℓ_meas hℓ_bdd hℓL href hB_nn hB_le
  have hpow : (2 : ℝ) ^ (1 / (1 / 4 : ℝ)) = 16 := by norm_num
  have hexp : -B_bar / (1 / 4 : ℝ) = -4 * B_bar := by ring
  rwa [hpow, hexp] at h

/-- Real-valued counterpart of `bayesian_cvar_reverse_kl_quarter_method` when the target loss `L`
is Bochner integrable under `bayesianJointLaw μ env alg`. -/
theorem bayesian_cvar_real_reverse_kl_quarter_method {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {Q : Measure (Transcript A Y T)} [IsProbabilityMeasure Q]
    {α L_max s₀ B_bar : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max)
    {ℓ L : M × Transcript A Y T → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_bdd : ∀ p, 0 ≤ ℓ p ∧ ℓ p ≤ L_max) (hℓL : ∀ p, ℓ p ≤ L p)
    (hL_int : Integrable L (bayesianJointLaw μ env alg))
    (href : ∀ s ∈ Set.Icc (0 : ℝ) s₀, (1 / 4 : ℝ) ≤ refExcessLoss μ Q L_max ℓ s)
    (hB_nn : 0 ≤ B_bar)
    (hB_le : (∫⁻ m, klDiv Q (transcriptLaw env alg m) ∂μ) ≤ ENNReal.ofReal B_bar) :
    min s₀ (L_max / (16 * (1 - α)) * Real.exp (-4 * B_bar)) ≤
      bayesianCVaRReal μ env alg α L := by
  have h := bayesian_cvar_reverse_kl_quarter_method env alg hα hLmax hℓ_meas hℓ_bdd hℓL href
    hB_nn hB_le
  rwa [bayesianCVaR_eq_coe_bayesianCVaRReal hα hL_int, EReal.coe_le_coe_iff] at h

/-- Optimal-procedure Bayesian CVaR reverse-KL converse template when the reference distribution
`Q` and divergence bound `B_bar` may depend on the candidate procedure `alg` (or are uniform). -/
theorem optimalBayesianCVaR_reverse_kl_quarter_method {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated M (Transcript A Y T)]
    {μ : Measure M} [IsProbabilityMeasure μ] (env : ISDMEnv M A Y T)
    (Q : ISDMProcedure A Y T → Measure (Transcript A Y T))
    [∀ alg, IsProbabilityMeasure (Q alg)]
    {α L_max s₀ B_bar : ℝ} (hα : α ∈ Set.Ioo 0 1) (hLmax : 0 < L_max)
    {ℓ L : M × Transcript A Y T → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_bdd : ∀ p, 0 ≤ ℓ p ∧ ℓ p ≤ L_max) (hℓL : ∀ p, ℓ p ≤ L p)
    (href : ∀ alg, ∀ s ∈ Set.Icc (0 : ℝ) s₀, (1 / 4 : ℝ) ≤ refExcessLoss μ (Q alg) L_max ℓ s)
    (hB_nn : 0 ≤ B_bar)
    (hB_le : ∀ alg,
      (∫⁻ m, klDiv (Q alg) (transcriptLaw env alg m) ∂μ) ≤ ENNReal.ofReal B_bar) :
    ((min s₀ (L_max / (16 * (1 - α)) * Real.exp (-4 * B_bar)) : ℝ) : EReal) ≤
      optimalBayesianCVaR μ env α L := by
  rw [optimalBayesianCVaR_apply]
  exact le_iInf fun alg ↦ bayesian_cvar_reverse_kl_quarter_method env alg hα hLmax hℓ_meas hℓ_bdd
    hℓL (href alg) hB_nn (hB_le alg)

end Papers.arxiv_2610_28153
