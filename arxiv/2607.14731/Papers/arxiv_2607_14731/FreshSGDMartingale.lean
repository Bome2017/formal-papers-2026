module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.FreshSGD

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Doob Martingale Averaged Multiplier Lower Bound for Fresh-Sample SGD

This module formalizes Lemma 19 (`\label{lem:fresh_replacement_multiplier_lb}`,
`neurips_2026.tex:3908–4282`) from `arXiv:2607.14731v1` under standard Lean axioms, together with
the exact `Bernoulli(1 / M)` product law `bernoulliBoolMeasure`, pushforward bridges from
`P.freshHistLaw` and mutually independent `Bernoulli(1 / M)` tuples (`iIndepFun`), and the
explicit finite-horizon Doob martingale orthogonality decomposition.

## Main declarations

* `Papers.arxiv_2607_14731.bernoulliStepMeasure`,
  `Papers.arxiv_2607_14731.bernoulliBoolMeasure`: i.i.d. `Bernoulli(1 / M)` product law and its
  pushforward bridges from `P.freshStepLaw`, `P.freshHistLaw`, deterministic client draws, and
  arbitrary `ProbabilityTheory.iIndepFun` tuples.
* `Papers.arxiv_2607_14731.bernoulliCount`, `Papers.arxiv_2607_14731.avgMultiplier`,
  `Papers.arxiv_2607_14731.canonicalBernoulli`: partial count `S_t` and averaged multiplier
  `Z_N(q) = \frac{1}{N} \sum_{t=0}^{N-1} q^{S_t}`.
* `Papers.arxiv_2607_14731.doobBeta`, `Papers.arxiv_2607_14731.doobAlpha`,
  `Papers.arxiv_2607_14731.doobVar`, `Papers.arxiv_2607_14731.doobMartingale`,
  `Papers.arxiv_2607_14731.doobIncrement`: explicit Doob martingale and orthogonal difference
  telescope for `Z_N(q)`.
* `Papers.arxiv_2607_14731.avgMultiplier_sq_integral_ge_of_near_one`,
  `Papers.arxiv_2607_14731.avgMultiplier_sq_integral_ge_of_le_neg_two`,
  `Papers.arxiv_2607_14731.fresh_replacement_multiplier_lb_case1`,
  `Papers.arxiv_2607_14731.fresh_replacement_multiplier_lb_case2`,
  `Papers.arxiv_2607_14731.fresh_replacement_multiplier_lb_freshHist`: Lemma 19 lower bounds
  (`c₁ = 9 / 16` for `q ∈ [1 - 1 / (4 T), 1]` and `c₂ = 1 / 24` for `q ≤ -2`).
* `Papers.arxiv_2607_14731.splitProjLeft`, `Papers.arxiv_2607_14731.splitProjRight`,
  `Papers.arxiv_2607_14731.splitInl`, `Papers.arxiv_2607_14731.splitInr`,
  `Papers.arxiv_2607_14731.splitVec`, `Papers.arxiv_2607_14731.directSumProblem`,
  `Papers.arxiv_2607_14731.inHeteroSmoothClassAt_directSum`,
  `Papers.arxiv_2607_14731.integral_globalObj_freshSGDOutput_directSum`: orthogonal coordinate
  direct sums preserving smoothness, convexity, `\zeta_\star`, `\tau`, and decomposing
  `freshSGDOutput` expectations additively.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Bernoulli(1 / M) Product Measure and Pushforward Bridges -/

section BernoulliMeasure

/-- Single-step `Bernoulli(1 / M)` probability measure on `Bool` assigning probability `(M : ℝ)⁻¹`
to `true` and `1 - (M : ℝ)⁻¹` to `false`. -/
def bernoulliStepMeasure (M : ℕ) : Measure Bool :=
  ((1 : ENNReal) - (M : ENNReal)⁻¹) • Measure.dirac false + (M : ENNReal)⁻¹ • Measure.dirac true

/-- Definitional unfolding of `bernoulliStepMeasure`. -/
theorem bernoulliStepMeasure_def (M : ℕ) :
    bernoulliStepMeasure M =
      ((1 : ENNReal) - (M : ENNReal)⁻¹) • Measure.dirac false +
        (M : ENNReal)⁻¹ • Measure.dirac true := by rfl

/-- `N`-step i.i.d. `Bernoulli(1 / M)` product probability measure on `Fin N → Bool`. -/
def bernoulliBoolMeasure (M N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ : Fin N ↦ bernoulliStepMeasure M

/-- Definitional unfolding of `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (M N : ℕ) :
    bernoulliBoolMeasure M N = Measure.pi fun _ : Fin N ↦ bernoulliStepMeasure M := by rfl

private lemma ennreal_inv_natCast_le_one {M : ℕ} (hM : 1 ≤ M) : (M : ENNReal)⁻¹ ≤ 1 := by
  have h1 : (1 : ENNReal) ≤ (M : ENNReal) := by exact_mod_cast hM
  simpa using ENNReal.inv_le_inv.mpr h1

/-- For `1 ≤ M`, `bernoulliStepMeasure M` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliStepMeasure {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (bernoulliStepMeasure M) := by
  refine ⟨?_⟩
  rw [bernoulliStepMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsub_add_cancel_of_le (ennreal_inv_natCast_le_one hM)

/-- For `1 ≤ M`, `bernoulliBoolMeasure M N` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    IsProbabilityMeasure (bernoulliBoolMeasure M N) := by
  have := isProbabilityMeasure_bernoulliStepMeasure hM
  rw [bernoulliBoolMeasure_def]
  infer_instance

/-- Every real-valued function on `Bool` is integrable under `bernoulliStepMeasure M` (`1 ≤ M`). -/
theorem integrable_bernoulliStepMeasure {M : ℕ} (hM : 1 ≤ M) (g : Bool → ℝ) :
    Integrable g (bernoulliStepMeasure M) := by
  have : IsProbabilityMeasure (bernoulliStepMeasure M) :=
    isProbabilityMeasure_bernoulliStepMeasure hM
  exact Integrable.of_finite

/-- Exact expectation formula under `bernoulliStepMeasure M` for `1 ≤ M`. -/
theorem integral_bernoulliStepMeasure {M : ℕ} (hM : 1 ≤ M) (g : Bool → ℝ) :
    ∫ b, g b ∂(bernoulliStepMeasure M) = (1 - (M : ℝ)⁻¹) * g false + (M : ℝ)⁻¹ * g true := by
  have hinv_le : (M : ENNReal)⁻¹ ≤ 1 := ennreal_inv_natCast_le_one hM
  have hinv_ne : (M : ENNReal)⁻¹ ≠ ⊤ := lt_of_le_of_lt hinv_le ENNReal.one_lt_top |>.ne
  have hsub_ne : (1 : ENNReal) - (M : ENNReal)⁻¹ ≠ ⊤ :=
    lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top |>.ne
  have hi0 : Integrable g (((1 : ENNReal) - (M : ENNReal)⁻¹) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure hsub_ne
  have hi1 : Integrable g ((M : ENNReal)⁻¹ • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure hinv_ne
  rw [bernoulliStepMeasure_def, integral_add_measure hi0 hi1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [smul_eq_mul]

/-- Mass of `{true}` under `bernoulliStepMeasure M`. -/
@[simp]
theorem bernoulliStepMeasure_singleton_true (M : ℕ) :
    bernoulliStepMeasure M {true} = (M : ENNReal)⁻¹ := by
  rw [bernoulliStepMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton true)]

/-- Mass of `{false}` under `bernoulliStepMeasure M`. -/
@[simp]
theorem bernoulliStepMeasure_singleton_false (M : ℕ) :
    bernoulliStepMeasure M {false} = 1 - (M : ENNReal)⁻¹ := by
  rw [bernoulliStepMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton false)]

private lemma eq_bernoulliStepMeasure_of_true {M : ℕ} (hM : 1 ≤ M) {ν : Measure Bool}
    [IsProbabilityMeasure ν] (hν : ν {true} = (M : ENNReal)⁻¹) :
    ν = bernoulliStepMeasure M := by
  have hfalse : ν {false} = 1 - (M : ENNReal)⁻¹ := by
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    have hadd : ν {false} + ν {true} = 1 := by
      rw [add_comm, ← measure_union hdisj (measurableSet_singleton false), huniv, measure_univ]
    rw [hν] at hadd
    have hinv_ne : (M : ENNReal)⁻¹ ≠ ⊤ :=
      lt_of_le_of_lt (ennreal_inv_natCast_le_one hM) ENNReal.one_lt_top |>.ne
    exact ENNReal.eq_sub_of_add_eq hinv_ne hadd
  refine Measure.ext_of_singleton fun b ↦ ?_
  cases b
  · rw [hfalse, bernoulliStepMeasure_singleton_false M]
  · rw [hν, bernoulliStepMeasure_singleton_true M]

private lemma finset_sum_smul_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (c : ENNReal) (μ : ι → Measure α) (A : Set α) :
    (∑ m ∈ s, c • μ m) A = ∑ m ∈ s, c * μ m A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih, smul_apply, smul_eq_mul]

/-- Pushing `P.freshStepLaw` forward along a single-step `Bool` indicator with law
`bernoulliStepMeasure M` yields `bernoulliBoolMeasure M N` on `P.freshHistLaw N`. -/
theorem map_freshHistLaw_eq_bernoulliBoolMeasure {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hP : InProblemClassAt P H B σ xStar) {φ : FreshStepSample M 𝒵 → Bool}
    (hφ_meas : Measurable φ) (hφ_step : P.freshStepLaw.map φ = bernoulliStepMeasure M) (N : ℕ) :
    (P.freshHistLaw N).map (fun ω : FreshHist M 𝒵 N ↦ fun s : Fin N ↦ φ (ω s)) =
      bernoulliBoolMeasure M N := by
  have hstep : IsProbabilityMeasure P.freshStepLaw := hP.isProbabilityMeasure_freshStepLaw
  have hbern : IsProbabilityMeasure (bernoulliStepMeasure M) :=
    isProbabilityMeasure_bernoulliStepMeasure hP.M_pos
  have hmp : MeasurePreserving φ P.freshStepLaw (bernoulliStepMeasure M) := ⟨hφ_meas, hφ_step⟩
  have hpi := measurePreserving_pi (fun _ : Fin N ↦ P.freshStepLaw)
    (fun _ : Fin N ↦ bernoulliStepMeasure M) (fun _ ↦ hmp)
  rw [ProblemInstance.freshHistLaw_def, bernoulliBoolMeasure_def]
  exact hpi.map_eq

/-- Under `InProblemClassAt`, the indicator `p ↦ decide (p.1 = m₀)` has law
`bernoulliStepMeasure M` under `P.freshStepLaw`. -/
theorem map_freshStepLaw_fst_eq_bernoulliStepMeasure {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hP : InProblemClassAt P H B σ xStar) (m₀ : Fin M) :
    P.freshStepLaw.map (fun p : FreshStepSample M 𝒵 ↦ decide (p.1 = m₀)) =
      bernoulliStepMeasure M := by
  have hstep : IsProbabilityMeasure P.freshStepLaw := hP.isProbabilityMeasure_freshStepLaw
  have hmeas : Measurable (fun p : FreshStepSample M 𝒵 ↦ decide (p.1 = m₀)) :=
    (measurable_from_top (f := fun m : Fin M ↦ decide (m = m₀))).comp measurable_fst
  have : IsProbabilityMeasure (P.freshStepLaw.map fun p ↦ decide (p.1 = m₀)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hstep
  refine eq_bernoulliStepMeasure_of_true hP.M_pos ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton true), ProblemInstance.freshStepLaw_def,
    finset_sum_smul_measure_apply]
  have hpre : (fun p : FreshStepSample M 𝒵 ↦ decide (p.1 = m₀)) ⁻¹' ({true} : Set Bool) =
      ({m₀} : Set (Fin M)) ×ˢ Set.univ := by ext p; simp [Set.mem_prod]
  rw [hpre]
  have hterm : ∀ m : Fin M,
      ((Measure.dirac m).prod (P.dist m)) (({m₀} : Set (Fin M)) ×ˢ Set.univ) =
        if m = m₀ then 1 else 0 := fun m ↦ by
    have : IsProbabilityMeasure (P.dist m) := hP.isProbabilityMeasure m
    rw [Measure.prod_prod, measure_univ, mul_one,
      Measure.dirac_apply' m (measurableSet_singleton m₀)]
    by_cases hm : m = m₀
    · subst hm; simp
    · simp [hm, Set.mem_singleton_iff]
  simp_rw [hterm, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ m₀]
  simp

/-- Under `InProblemClassAt`, the coordinate indicator history `ω ↦ fun s ↦ decide ((ω s).1 = m₀)`
has law `bernoulliBoolMeasure M N` under `P.freshHistLaw N`. -/
theorem map_freshHistLaw_fst_eq_bernoulliBoolMeasure {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hP : InProblemClassAt P H B σ xStar) (m₀ : Fin M) (N : ℕ) :
    (P.freshHistLaw N).map (fun ω : FreshHist M 𝒵 N ↦ fun s : Fin N ↦ decide ((ω s).1 = m₀)) =
      bernoulliBoolMeasure M N :=
  map_freshHistLaw_eq_bernoulliBoolMeasure hP
    ((measurable_from_top (f := fun m : Fin M ↦ decide (m = m₀))).comp measurable_fst)
    (map_freshStepLaw_fst_eq_bernoulliStepMeasure hP m₀) N

/-- For `ProblemInstance.ofDeterministic F gradF`, the sample indicator history
`ω ↦ fun s ↦ decide ((ω s).2 = m₀)` has law `bernoulliBoolMeasure M N` under `freshHistLaw N`. -/
theorem map_freshHistLaw_ofDeterministic_snd_eq_bernoulliBoolMeasure {M d : ℕ}
    {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hP : InProblemClassAt (ProblemInstance.ofDeterministic F gradF) H B σ xStar)
    (m₀ : Fin M) (N : ℕ) :
    ((ProblemInstance.ofDeterministic F gradF).freshHistLaw N).map
        (fun ω : FreshHist M (Fin M) N ↦ fun s : Fin N ↦ decide ((ω s).2 = m₀)) =
      bernoulliBoolMeasure M N := by
  have hmeas : Measurable (fun p : FreshStepSample M (Fin M) ↦ decide (p.2 = m₀)) :=
    (measurable_from_top (f := fun m : Fin M ↦ decide (m = m₀))).comp measurable_snd
  have hstep : IsProbabilityMeasure (ProblemInstance.ofDeterministic F gradF).freshStepLaw :=
    hP.isProbabilityMeasure_freshStepLaw
  have : IsProbabilityMeasure
      ((ProblemInstance.ofDeterministic F gradF).freshStepLaw.map
        fun p ↦ decide (p.2 = m₀)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hstep
  refine map_freshHistLaw_eq_bernoulliBoolMeasure hP hmeas ?_ N
  refine eq_bernoulliStepMeasure_of_true hP.M_pos ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton true), ProblemInstance.freshStepLaw_def,
    finset_sum_smul_measure_apply]
  have hpre : (fun p : FreshStepSample M (Fin M) ↦ decide (p.2 = m₀)) ⁻¹' ({true} : Set Bool) =
      Set.univ ×ˢ ({m₀} : Set (Fin M)) := by ext p; simp [Set.mem_prod]
  rw [hpre]
  have hterm : ∀ m : Fin M,
      ((Measure.dirac m).prod ((ProblemInstance.ofDeterministic F gradF).dist m))
        (Set.univ ×ˢ ({m₀} : Set (Fin M))) = if m = m₀ then 1 else 0 := fun m ↦ by
    rw [Measure.prod_prod, ProblemInstance.ofDeterministic_dist, measure_univ, one_mul,
      Measure.dirac_apply' m (measurableSet_singleton m₀)]
    by_cases hm : m = m₀
    · subst hm; simp
    · simp [hm, Set.mem_singleton_iff]
  simp_rw [hterm, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ m₀]
  simp

/-- Any finite tuple of mutually independent `Bernoulli(1 / M)` random variables has joint law
`bernoulliBoolMeasure M N`. -/
theorem map_iIndepFun_eq_bernoulliBoolMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N : ℕ} (hM : 1 ≤ M) {B : Fin N → Ω → Bool}
    (hB_meas : ∀ s, Measurable (B s)) (hB_indep : ProbabilityTheory.iIndepFun B μ)
    (hB_prob : ∀ s, μ (B s ⁻¹' {true}) = (M : ENNReal)⁻¹) :
    μ.map (fun ω s ↦ B s ω) = bernoulliBoolMeasure M N := by
  rw [hB_indep.map_fun_eq_pi_map (fun s ↦ (hB_meas s).aemeasurable), bernoulliBoolMeasure_def]
  congr 1
  funext s
  have : IsProbabilityMeasure (μ.map (B s)) :=
    (Measure.isProbabilityMeasure_map_iff (hB_meas s).aemeasurable).mpr inferInstance
  refine eq_bernoulliStepMeasure_of_true hM ?_
  rw [Measure.map_apply (hB_meas s) (measurableSet_singleton true)]
  exact hB_prob s

end BernoulliMeasure

/-! ### 2. Partial Counts, Averaged Multiplier, and Explicit Doob Martingale -/

section MultiplierAndMartingale

/-- Partial hit count `S_t = ∑_{r < t} B_r` for a finite tuple of `Bool` random variables. -/
def bernoulliCount {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ r : Fin N, if r.1 < t then (if B r ω then 1 else 0) else 0

/-- Definitional formula for `bernoulliCount`. -/
theorem bernoulliCount_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (t : ℕ) (ω : Ω) :
    bernoulliCount B t ω = ∑ r : Fin N, if r.1 < t then (if B r ω then 1 else 0) else 0 := by
  rfl

/-- At `t = 0`, `bernoulliCount B 0 ω = 0`. -/
@[simp]
theorem bernoulliCount_zero {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (ω : Ω) :
    bernoulliCount B 0 ω = 0 := by
  simp [bernoulliCount_def]

/-- One-step recursion for `bernoulliCount` when `t < N`. -/
theorem bernoulliCount_succ {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) {t : ℕ} (ht : t < N)
    (ω : Ω) :
    bernoulliCount B (t + 1) ω = bernoulliCount B t ω + (if B ⟨t, ht⟩ ω then 1 else 0) := by
  rw [bernoulliCount_def, bernoulliCount_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨t, ht⟩ : Fin N)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨t, ht⟩ : Fin N))]
  have hlt : (⟨t, ht⟩ : Fin N).1 < t + 1 := Nat.lt_succ_self t
  have hnlt : ¬ ((⟨t, ht⟩ : Fin N).1 < t) := Nat.lt_irrefl t
  simp only [hlt, ↓reduceIte, hnlt]
  have hrest : ∑ r ∈ Finset.univ.erase (⟨t, ht⟩ : Fin N),
      (if r.1 < t + 1 then (if B r ω then 1 else 0) else 0) =
      ∑ r ∈ Finset.univ.erase (⟨t, ht⟩ : Fin N),
        (if r.1 < t then (if B r ω then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : r.1 ≠ t := fun heq ↦ (Finset.ne_of_mem_erase hr) (Fin.ext heq)
    have hiff : r.1 < t + 1 ↔ r.1 < t := by omega
    simp only [hiff]
  rw [hrest]
  ring

/-- Canonical coordinate projections on `Fin N → Bool`. -/
def canonicalBernoulli (N : ℕ) (s : Fin N) (b : Fin N → Bool) : Bool := b s

/-- Definitional formula for `canonicalBernoulli`. -/
theorem canonicalBernoulli_def (N : ℕ) (s : Fin N) (b : Fin N → Bool) :
    canonicalBernoulli N s b = b s := by rfl

/-- Pointwise evaluation of `canonicalBernoulli`. -/
@[simp]
theorem canonicalBernoulli_apply (N : ℕ) (s : Fin N) (b : Fin N → Bool) :
    canonicalBernoulli N s b = b s := by rfl

/-- Averaged multiplier `Z_N(q) = \frac{1}{N} \sum_{t=0}^{N-1} q^{S_t}`. -/
def avgMultiplier {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (q : ℝ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t : Fin N, q ^ (bernoulliCount B t.1 ω)

/-- Definitional formula for `avgMultiplier`. -/
theorem avgMultiplier_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (q : ℝ) (ω : Ω) :
    avgMultiplier B q ω = (N : ℝ)⁻¹ * ∑ t : Fin N, q ^ (bernoulliCount B t.1 ω) := by rfl

/-- Naturality of `bernoulliCount` under composition. -/
theorem bernoulliCount_comp {N : ℕ} {Ω Ω' : Type*} (B : Fin N → Ω' → Bool) (g : Ω → Ω')
    (t : ℕ) (ω : Ω) :
    bernoulliCount (fun s x ↦ B s (g x)) t ω = bernoulliCount B t (g ω) := by
  rfl

/-- Naturality of `avgMultiplier` under composition. -/
theorem avgMultiplier_comp {N : ℕ} {Ω Ω' : Type*} (B : Fin N → Ω' → Bool) (g : Ω → Ω')
    (q : ℝ) (ω : Ω) :
    avgMultiplier (fun s x ↦ B s (g x)) q ω = avgMultiplier B q (g ω) := by
  rfl

private lemma measurable_nat_sum {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (f : ι → Ω → ℕ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a t ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Measurability of `avgMultiplier B q`. -/
theorem measurable_avgMultiplier {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : Fin N → Ω → Bool} (hB : ∀ s, Measurable (B s)) (q : ℝ) :
    Measurable (avgMultiplier B q) := by
  have hc : ∀ t : ℕ, Measurable (fun ω ↦ q ^ (bernoulliCount B t ω)) := fun t ↦ by
    have hnat : Measurable (fun ω ↦ bernoulliCount B t ω) := by
      simp_rw [bernoulliCount_def]
      refine measurable_nat_sum Finset.univ _ fun r _ ↦ ?_
      exact (measurable_from_top
        (f := fun u : Bool ↦ if r.1 < t then (if u then 1 else 0) else 0)).comp (hB r)
    exact measurable_const.pow hnat
  have havg : avgMultiplier B q = fun ω ↦ (N : ℝ)⁻¹ * ∑ t : Fin N, q ^ (bernoulliCount B t.1 ω) :=
    funext (avgMultiplier_def B q)
  rw [havg]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦ hc t.1)

private def stepFactor {N : ℕ} (q : ℝ) (r : Fin N) (b : Fin N → Bool) : ℝ :=
  if b r then q else 1

private def prefixProd (N : ℕ) (q : ℝ) (t : ℕ) (b : Fin N → Bool) : ℝ :=
  ∏ r : Fin N, if r.1 < t then stepFactor q r b else 1

private lemma q_pow_bernoulliCount_eq_prefixProd {N : ℕ} (q : ℝ) (t : ℕ) (b : Fin N → Bool) :
    q ^ (bernoulliCount (canonicalBernoulli N) t b) = prefixProd N q t b := by
  rw [bernoulliCount_def, ← Finset.prod_pow_eq_pow_sum, prefixProd]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases hr : r.1 < t <;> by_cases hb : b r <;> simp [hr, hb, canonicalBernoulli, stepFactor]

private lemma prefixProd_zero {N : ℕ} (q : ℝ) (b : Fin N → Bool) :
    prefixProd N q 0 b = 1 := by
  simp [prefixProd]

private lemma prefixProd_succ {N : ℕ} (q : ℝ) {s : ℕ} (hs : s < N) (b : Fin N → Bool) :
    prefixProd N q (s + 1) b = prefixProd N q s b * stepFactor q ⟨s, hs⟩ b := by
  rw [prefixProd, prefixProd,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin N)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin N))]
  have hlt : (⟨s, hs⟩ : Fin N).1 < s + 1 := Nat.lt_succ_self s
  have hnlt : ¬ ((⟨s, hs⟩ : Fin N).1 < s) := Nat.lt_irrefl s
  simp only [hlt, ↓reduceIte, hnlt, one_mul]
  have hrest : ∏ r ∈ Finset.univ.erase (⟨s, hs⟩ : Fin N),
      (if r.1 < s + 1 then stepFactor q r b else 1) =
      ∏ r ∈ Finset.univ.erase (⟨s, hs⟩ : Fin N),
        (if r.1 < s then stepFactor q r b else 1) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : r.1 ≠ s := fun heq ↦ (Finset.ne_of_mem_erase hr) (Fin.ext heq)
    have hiff : r.1 < s + 1 ↔ r.1 < s := by omega
    simp only [hiff]
  rw [hrest, mul_comm]

/-- Conditional step mean `\beta = 1 + (q - 1) / M`. -/
def doobBeta (M : ℕ) (q : ℝ) : ℝ :=
  1 + (q - 1) / (M : ℝ)

/-- Definitional formula for `doobBeta`. -/
theorem doobBeta_def (M : ℕ) (q : ℝ) : doobBeta M q = 1 + (q - 1) / (M : ℝ) := by rfl

/-- Conditional second moment `\alpha = 1 + (q^2 - 1) / M`. -/
def doobAlpha (M : ℕ) (q : ℝ) : ℝ :=
  1 + (q ^ 2 - 1) / (M : ℝ)

/-- Definitional formula for `doobAlpha`. -/
theorem doobAlpha_def (M : ℕ) (q : ℝ) : doobAlpha M q = 1 + (q ^ 2 - 1) / (M : ℝ) := by rfl

/-- Step variance `v = \frac{1}{M} (1 - \frac{1}{M}) (q - 1)^2`. -/
def doobVar (M : ℕ) (q : ℝ) : ℝ :=
  (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) * (q - 1) ^ 2

/-- Definitional formula for `doobVar`. -/
theorem doobVar_def (M : ℕ) (q : ℝ) :
    doobVar M q = (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) * (q - 1) ^ 2 := by rfl

/-- Explicit Doob martingale `M_s = \mathbb{E}[Z_N(q) \mid \mathcal{F}_s]` at level `s ≤ N`. -/
def doobMartingale (M N : ℕ) (q : ℝ) (s : ℕ) (b : Fin N → Bool) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t : Fin N,
    if t.1 ≤ s then q ^ (bernoulliCount (canonicalBernoulli N) t.1 b)
    else q ^ (bernoulliCount (canonicalBernoulli N) s b) * (doobBeta M q) ^ (t.1 - s)

/-- Definitional formula for `doobMartingale`. -/
theorem doobMartingale_def (M N : ℕ) (q : ℝ) (s : ℕ) (b : Fin N → Bool) :
    doobMartingale M N q s b = (N : ℝ)⁻¹ * ∑ t : Fin N,
      if t.1 ≤ s then q ^ (bernoulliCount (canonicalBernoulli N) t.1 b)
      else q ^ (bernoulliCount (canonicalBernoulli N) s b) * (doobBeta M q) ^ (t.1 - s) := by rfl

/-- Explicit Doob martingale increment `D_s = M_{s+1} - M_s`. -/
def doobIncrement (M N : ℕ) (q : ℝ) (s : ℕ) (b : Fin N → Bool) : ℝ :=
  doobMartingale M N q (s + 1) b - doobMartingale M N q s b

/-- Definitional formula for `doobIncrement`. -/
theorem doobIncrement_def (M N : ℕ) (q : ℝ) (s : ℕ) (b : Fin N → Bool) :
    doobIncrement M N q s b = doobMartingale M N q (s + 1) b - doobMartingale M N q s b := by rfl

/-- At `s = 0`, `doobMartingale M N q 0 b` is constant and equals `(N : ℝ)⁻¹ * ∑ t : Fin N, β^t`.
-/
theorem doobMartingale_zero (M N : ℕ) (q : ℝ) (b : Fin N → Bool) :
    doobMartingale M N q 0 b = (N : ℝ)⁻¹ * ∑ t : Fin N, (doobBeta M q) ^ t.1 := by
  rw [doobMartingale_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t.1 = 0
  · simp [ht]
  · have hnot : ¬ (t.1 ≤ 0) := Nat.not_le_of_gt (Nat.pos_of_ne_zero ht)
    simp [hnot]

/-- At `s = N`, `doobMartingale M N q N b` equals `avgMultiplier (canonicalBernoulli N) q b`. -/
theorem doobMartingale_self (M N : ℕ) (q : ℝ) (b : Fin N → Bool) :
    doobMartingale M N q N b = avgMultiplier (canonicalBernoulli N) q b := by
  rw [doobMartingale_def, avgMultiplier_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd t.2.le h

/-- Explicit product form of the martingale increment `D_s` for `s < N`. -/
private lemma doobIncrement_eq_prefixProd {M N : ℕ} (q : ℝ) {s : ℕ} (hs : s < N)
    (b : Fin N → Bool) :
    doobIncrement M N q s b =
      (N : ℝ)⁻¹ * (∑ r ∈ Finset.range (N - (s + 1)), (doobBeta M q) ^ r) *
        (prefixProd N q s b * ((if b ⟨s, hs⟩ then q else 1) - doobBeta M q)) := by
  rw [doobIncrement_def, doobMartingale_def, doobMartingale_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [q_pow_bernoulliCount_eq_prefixProd]
  let d := prefixProd N q s b * ((if b ⟨s, hs⟩ then q else 1) - doobBeta M q)
  have hsucc := prefixProd_succ q hs b
  have hterm : ∀ t : ℕ, (if t ≤ s + 1 then prefixProd N q t b else
      prefixProd N q (s + 1) b * (doobBeta M q) ^ (t - (s + 1))) -
      (if t ≤ s then prefixProd N q t b else prefixProd N q s b * (doobBeta M q) ^ (t - s)) =
      if s + 1 ≤ t then d * (doobBeta M q) ^ (t - (s + 1)) else 0 := fun t ↦ by
    by_cases ht1 : t ≤ s
    · have ht2 : t ≤ s + 1 := Nat.le_succ_of_le ht1
      have hns1 : ¬ (s + 1 ≤ t) := by omega
      simp only [ht1, ht2, hns1, ↓reduceIte, sub_self]
    · have hs1 : s + 1 ≤ t := by omega
      by_cases heq : t = s + 1
      · subst heq
        have hsub1 : s + 1 - s = 1 := by omega
        have hsub0 : s + 1 - (s + 1) = 0 := by omega
        simp only [ht1, le_refl, ↓reduceIte, hsucc, stepFactor, hsub1, pow_one, hsub0, pow_zero,
          mul_one, d]
        ring
      · have hnt2 : ¬ (t ≤ s + 1) := by omega
        have hsub : t - s = (t - (s + 1)) + 1 := by omega
        simp only [ht1, hnt2, hs1, ↓reduceIte, hsucc, stepFactor, hsub, pow_succ, d]
        ring
  rw [Finset.sum_congr rfl (fun t _ ↦ hterm t.1),
    Fin.sum_univ_eq_sum_range
      (fun t : ℕ ↦ if s + 1 ≤ t then d * (doobBeta M q) ^ (t - (s + 1)) else 0) N,
    congrArg Finset.range (by omega : N = (s + 1) + (N - (s + 1))), Finset.sum_range_add,
    Finset.sum_eq_zero (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Nat.not_le_of_gt (Finset.mem_range.mp ht))),
    zero_add]
  have htail : ∑ r ∈ Finset.range (N - (s + 1)),
      (if s + 1 ≤ s + 1 + r then d * (doobBeta M q) ^ (s + 1 + r - (s + 1)) else 0) =
      d * ∑ r ∈ Finset.range (N - (s + 1)), (doobBeta M q) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [htail]; ring

/-- At `s = N - 1` (`1 ≤ N`), `doobIncrement M N q (N - 1) b = 0`. -/
theorem doobIncrement_last {M N : ℕ} (hN : 1 ≤ N) (q : ℝ) (b : Fin N → Bool) :
    doobIncrement M N q (N - 1) b = 0 := by
  rw [doobIncrement_eq_prefixProd q (Nat.sub_lt hN zero_lt_one) b]
  simp [show N - (N - 1 + 1) = 0 by omega]

private lemma step_integrals {M : ℕ} (hM : 1 ≤ M) (q : ℝ) :
    (∫ u : Bool, (if u then q else 1) ∂(bernoulliStepMeasure M) = doobBeta M q) ∧
    (∫ u : Bool, (if u then q else 1) ^ 2 ∂(bernoulliStepMeasure M) = doobAlpha M q) ∧
    (∫ u : Bool, ((if u then q else 1) - doobBeta M q) ∂(bernoulliStepMeasure M) = 0) ∧
    (∫ u : Bool, ((if u then q else 1) - doobBeta M q) ^ 2 ∂(bernoulliStepMeasure M) =
      doobVar M q) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [integral_bernoulliStepMeasure hM]; simp [doobBeta_def, doobAlpha_def, doobVar_def]
    field_simp [hM0]; ring

private def incFactor (M N : ℕ) (q : ℝ) (s : ℕ) (i : Fin N) (u : Bool) : ℝ :=
  if i.1 < s then (if u then q else 1)
  else if i.1 = s then (if u then q else 1) - doobBeta M q else 1

private lemma doobIncrement_eq_const_mul_prod {M N : ℕ} (q : ℝ) {s : ℕ} (hs : s < N)
    (b : Fin N → Bool) :
    doobIncrement M N q s b =
      ((N : ℝ)⁻¹ * ∑ r ∈ Finset.range (N - (s + 1)), (doobBeta M q) ^ r) *
        ∏ i : Fin N, incFactor M N q s i (b i) := by
  rw [doobIncrement_eq_prefixProd q hs b]; congr 1
  rw [prefixProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin N)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin N))]
  have hhead : incFactor M N q s ⟨s, hs⟩ (b ⟨s, hs⟩) =
      (if b ⟨s, hs⟩ then q else 1) - doobBeta M q := by simp [incFactor]
  have htail : ∏ i ∈ Finset.univ.erase (⟨s, hs⟩ : Fin N), incFactor M N q s i (b i) =
      ∏ i ∈ Finset.univ.erase (⟨s, hs⟩ : Fin N),
        (if i.1 < s then stepFactor q i b else 1) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ s := fun heq ↦ (Finset.ne_of_mem_erase hi) (Fin.ext heq)
    by_cases hlt : i.1 < s <;> simp only [incFactor, stepFactor, hlt, hne, ↓reduceIte]
  rw [hhead, show (if (⟨s, hs⟩ : Fin N).1 < s then stepFactor q ⟨s, hs⟩ b else 1) = 1 by simp,
    one_mul, htail]; ring

/-- Each martingale increment `D_s` has zero expectation (`1 ≤ M`, `s < N`). -/
theorem integral_doobIncrement_eq_zero {M N : ℕ} (hM : 1 ≤ M) (q : ℝ) {s : ℕ} (hs : s < N) :
    ∫ b, doobIncrement M N q s b ∂(bernoulliBoolMeasure M N) = 0 := by
  have := isProbabilityMeasure_bernoulliStepMeasure hM
  simp_rw [doobIncrement_eq_const_mul_prod q hs]
  rw [integral_const_mul, bernoulliBoolMeasure_def,
    integral_fintype_prod_eq_prod (incFactor M N q s)]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (⟨s, hs⟩ : Fin N)) ?_)
  rw [show incFactor M N q s ⟨s, hs⟩ = fun u : Bool ↦ (if u then q else 1) - doobBeta M q from
    funext fun u ↦ by simp [incFactor]]
  exact (step_integrals hM q).2.2.1

/-- Distinct martingale increments `D_r`, `D_s` (`r < s < N`) are orthogonal under
`bernoulliBoolMeasure M N`. -/
theorem integral_doobIncrement_mul_eq_zero {M N : ℕ} (hM : 1 ≤ M) (q : ℝ) {r s : ℕ}
    (hrs : r < s) (hs : s < N) :
    ∫ b, doobIncrement M N q r b * doobIncrement M N q s b ∂(bernoulliBoolMeasure M N) = 0 := by
  have := isProbabilityMeasure_bernoulliStepMeasure hM
  let c := ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - (r + 1)), (doobBeta M q) ^ j) *
    ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - (s + 1)), (doobBeta M q) ^ j)
  have hrew : (fun b ↦ doobIncrement M N q r b * doobIncrement M N q s b) =
      fun b ↦ c * ∏ i : Fin N, (incFactor M N q r i (b i) * incFactor M N q s i (b i)) := by
    ext b; rw [doobIncrement_eq_const_mul_prod q (hrs.trans hs) b,
      doobIncrement_eq_const_mul_prod q hs b, Finset.prod_mul_distrib]; dsimp only [c]; ring
  rw [hrew, integral_const_mul, bernoulliBoolMeasure_def,
    integral_fintype_prod_eq_prod (fun i u ↦ incFactor M N q r i u * incFactor M N q s i u)]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (⟨s, hs⟩ : Fin N)) ?_)
  have hnsr : ¬ (s < r) := Nat.not_lt.mpr hrs.le
  have hne : s ≠ r := hrs.ne'
  rw [show (fun u : Bool ↦ incFactor M N q r ⟨s, hs⟩ u * incFactor M N q s ⟨s, hs⟩ u) =
      fun u : Bool ↦ (if u then q else 1) - doobBeta M q from funext fun u ↦ by
    simp only [incFactor, hnsr, hne, lt_irrefl, ↓reduceIte, one_mul]]
  exact (step_integrals hM q).2.2.1

/-- Exact second moment of each martingale increment `D_s` (`s < N`). -/
theorem integral_doobIncrement_sq {M N : ℕ} (hM : 1 ≤ M) (q : ℝ) {s : ℕ} (hs : s < N) :
    ∫ b, (doobIncrement M N q s b) ^ 2 ∂(bernoulliBoolMeasure M N) =
      ((doobAlpha M q) ^ s * doobVar M q / (N : ℝ) ^ 2) *
        (∑ r ∈ Finset.range (N - (s + 1)), (doobBeta M q) ^ r) ^ 2 := by
  have := isProbabilityMeasure_bernoulliStepMeasure hM
  let c := (N : ℝ)⁻¹ * ∑ r ∈ Finset.range (N - (s + 1)), (doobBeta M q) ^ r
  have hrew : (fun b ↦ (doobIncrement M N q s b) ^ 2) =
      fun b ↦ c ^ 2 * ∏ i : Fin N, (incFactor M N q s i (b i)) ^ 2 := by
    ext b; rw [doobIncrement_eq_const_mul_prod q hs b, mul_pow, Finset.prod_pow]
  rw [hrew, integral_const_mul, bernoulliBoolMeasure_def,
    integral_fintype_prod_eq_prod (fun i u ↦ (incFactor M N q s i u) ^ 2),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin N))]
  have hmid : ∫ u : Bool, (incFactor M N q s ⟨s, hs⟩ u) ^ 2 ∂(bernoulliStepMeasure M) =
      doobVar M q := by
    rw [show (fun u : Bool ↦ (incFactor M N q s ⟨s, hs⟩ u) ^ 2) =
      fun u ↦ ((if u then q else 1) - doobBeta M q) ^ 2 from funext fun u ↦ by simp [incFactor]]
    exact (step_integrals hM q).2.2.2
  have hrest : ∏ i ∈ Finset.univ.erase (⟨s, hs⟩ : Fin N),
      ∫ u : Bool, (incFactor M N q s i u) ^ 2 ∂(bernoulliStepMeasure M) =
      ∏ i : Fin N, (if i.1 < s then doobAlpha M q else 1) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin N ↦ if i.1 < s then doobAlpha M q else 1)
      (Finset.mem_univ (⟨s, hs⟩ : Fin N)),
      show (if (⟨s, hs⟩ : Fin N).1 < s then doobAlpha M q else 1) = 1 by simp, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ s := fun heq ↦ (Finset.ne_of_mem_erase hi) (Fin.ext heq)
    by_cases hlt : i.1 < s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        show (fun u : Bool ↦ (incFactor M N q s i u) ^ 2) = fun u ↦ (if u then q else 1) ^ 2 from
          funext fun u ↦ by simp [incFactor, hlt]]
      exact (step_integrals hM q).2.1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
        show (fun u : Bool ↦ (incFactor M N q s i u) ^ 2) = fun _ ↦ 1 from
          funext fun u ↦ by simp [incFactor, hlt, hne],
        integral_const, probReal_univ, one_smul]
  have halpha : ∏ i : Fin N, (if i.1 < s then doobAlpha M q else 1) = (doobAlpha M q) ^ s := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have him : Finset.univ.filter (fun i : Fin N ↦ i.1 < s) = (Finset.range s).attach.map
        ⟨fun k ↦ ⟨k.1, (Finset.mem_range.mp k.2).trans hs⟩,
          fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext ⟨i, hi⟩
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · intro hlt
        exact ⟨⟨i, Finset.mem_range.mpr hlt.2⟩, Finset.mem_attach _ _, rfl⟩
      · rintro ⟨⟨k, hk⟩, _, hEq⟩
        have hki : k = i := Fin.mk.inj hEq
        have hk_lt : k < s := Finset.mem_range.mp hk
        exact ⟨Finset.mem_univ _, by change i < s; omega⟩
    rw [him, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [hmid, hrest, halpha]; dsimp only [c]; ring

/-- Orthogonal variance expansion of `∫ Z_N(q)^2`:
`∫ Z_N(q)^2 = M_0^2 + ∑_{s=0}^{N-2} ∫ D_s^2`. -/
theorem integral_avgMultiplier_sq_eq_doobMartingale_sum {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (q : ℝ) :
    ∫ b, (avgMultiplier (canonicalBernoulli N) q b) ^ 2 ∂(bernoulliBoolMeasure M N) =
      ((N : ℝ)⁻¹ * ∑ t : Fin N, (doobBeta M q) ^ t.1) ^ 2 +
        ∑ s ∈ Finset.range (N - 1),
          ∫ b, (doobIncrement M N q s b) ^ 2 ∂(bernoulliBoolMeasure M N) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure M N) :=
    isProbabilityMeasure_bernoulliBoolMeasure hM N
  let m0 : ℝ := (N : ℝ)⁻¹ * ∑ t : Fin N, (doobBeta M q) ^ t.1
  have hdecomp : ∀ b : Fin N → Bool, avgMultiplier (canonicalBernoulli N) q b =
      m0 + ∑ s ∈ Finset.range (N - 1), doobIncrement M N q s b := fun b ↦ by
    have htel : ∑ s ∈ Finset.range N, doobIncrement M N q s b =
        doobMartingale M N q N b - doobMartingale M N q 0 b := by
      simpa only [doobIncrement_def] using Finset.sum_range_sub (fun s ↦ doobMartingale M N q s b) N
    have hsplit := Finset.sum_range_succ (fun s ↦ doobIncrement M N q s b) (N - 1)
    rw [Nat.sub_add_cancel hN, doobIncrement_last hN q b, add_zero] at hsplit
    rw [doobMartingale_self, doobMartingale_zero, hsplit] at htel
    rw [htel]; dsimp only [m0]; ring
  have hsq_exp : (fun b ↦ (avgMultiplier (canonicalBernoulli N) q b) ^ 2) =
      fun b ↦ (m0 ^ 2 + 2 * m0 * ∑ s ∈ Finset.range (N - 1), doobIncrement M N q s b) +
        ∑ r ∈ Finset.range (N - 1), ∑ s ∈ Finset.range (N - 1),
          doobIncrement M N q r b * doobIncrement M N q s b := by
    ext b; rw [hdecomp b, add_sq]; congr 1
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [hsq_exp, integral_add Integrable.of_finite Integrable.of_finite,
    integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    Finset.sum_eq_zero (fun s hs ↦ integral_doobIncrement_eq_zero hM q
      (lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.sub_le N 1))),
    mul_zero, add_zero, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrN : r < N := lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.sub_le N 1)
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), ← Finset.add_sum_erase _ _ hr,
    Finset.sum_eq_zero (fun s hs ↦ by
      have hsN : s < N := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_of_mem_erase hs))
        (Nat.sub_le N 1)
      rcases lt_trichotomy r s with hrs | heq | hsr
      · exact integral_doobIncrement_mul_eq_zero hM q hrs hsN
      · exact absurd heq (Finset.ne_of_mem_erase hs).symm
      · simp_rw [mul_comm (doobIncrement M N q r _) (doobIncrement M N q s _)]
        exact integral_doobIncrement_mul_eq_zero hM q hsr hrN),
    add_zero]
  congr 1; ext b; exact (sq (doobIncrement M N q r b)).symm

end MultiplierAndMartingale

/-! ### 3. Lemma 19 -/

section Lemma19

/-- **Lemma 19, Case 1** (`bernoulliBoolMeasure` form): for `2 ≤ M`, `1 ≤ T`, `N = M * T`, and
`q ∈ [1 - 1 / (4 T), 1]`, `\mathbb{E}[Z_N(q)^2] ≥ 9 / 16`. -/
theorem avgMultiplier_sq_integral_ge_of_near_one {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T) {q : ℝ}
    (hq_lo : 1 - 1 / (4 * (T : ℝ)) ≤ q) (hq_hi : q ≤ 1) :
    (9 / 16 : ℝ) ≤
      ∫ b, (avgMultiplier (canonicalBernoulli (M * T)) q b) ^ 2
        ∂(bernoulliBoolMeasure M (M * T)) := by
  let N := M * T
  have hM1 : 1 ≤ M := by omega
  have hN : 1 ≤ N := Nat.mul_pos (by omega) hT
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have : IsProbabilityMeasure (bernoulliBoolMeasure M N) :=
    isProbabilityMeasure_bernoulliBoolMeasure hM1 N
  have : IsProbabilityMeasure (bernoulliStepMeasure M) :=
    isProbabilityMeasure_bernoulliStepMeasure hM1
  have hmean_t : ∀ t : Fin N,
      (3 / 4 : ℝ) ≤
        ∫ b, q ^ (bernoulliCount (canonicalBernoulli N) t.1 b) ∂(bernoulliBoolMeasure M N) :=
    fun t ↦ by
      have hprod : (fun b : Fin N → Bool ↦ q ^ (bernoulliCount (canonicalBernoulli N) t.1 b)) =
          fun b ↦ ∏ r : Fin N, if r.1 < t.1 then (if b r then q else 1) else 1 := by
        ext b; rw [q_pow_bernoulliCount_eq_prefixProd, prefixProd]; rfl
      rw [hprod, bernoulliBoolMeasure_def, integral_fintype_prod_eq_prod (𝕜 := ℝ)
        (fun (r : Fin N) (u : Bool) ↦ if r.1 < t.1 then (if u then q else 1) else 1)]
      have hstep : ∀ r : Fin N,
          ∫ u : Bool, (if r.1 < t.1 then (if u then q else 1) else 1) ∂(bernoulliStepMeasure M) =
          if r.1 < t.1 then (1 - (1 - q) / (M : ℝ)) else 1 := fun r ↦ by
        by_cases hr : r.1 < t.1
        · simp only [hr, ↓reduceIte, integral_bernoulliStepMeasure hM1, Bool.false_eq_true]
          field_simp [hM_pos.ne']; ring
        · simp only [hr, ↓reduceIte, integral_const, probReal_univ, one_smul]
      have hfac : ∏ r : Fin N, ∫ u : Bool,
          (if r.1 < t.1 then (if u then q else 1) else 1) ∂(bernoulliStepMeasure M) =
          (1 - (1 - q) / (M : ℝ)) ^ t.1 := by
        simp_rw [hstep, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have him : Finset.univ.filter (fun r : Fin N ↦ r.1 < t.1) = (Finset.range t.1).attach.map
            ⟨fun k ↦ ⟨k.1, (Finset.mem_range.mp k.2).trans t.2⟩,
              fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext ⟨r, hr⟩
          rw [Finset.mem_filter, Finset.mem_map]
          constructor
          · intro hlt
            exact ⟨⟨r, Finset.mem_range.mpr hlt.2⟩, Finset.mem_attach _ _, rfl⟩
          · rintro ⟨⟨k, hk⟩, _, hEq⟩
            have hkr : k = r := Fin.mk.inj hEq
            have hk_lt : k < t.1 := Finset.mem_range.mp hk
            exact ⟨Finset.mem_univ _, by change r < t.1; omega⟩
        rw [him, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [hfac]
      have hdiv : (1 - q) / (M : ℝ) ≤ 1 / (4 * (N : ℝ)) := by
        have h1 : 1 - q ≤ 1 / (4 * (T : ℝ)) := by linarith [hq_lo]
        rw [show (N : ℝ) = (M : ℝ) * (T : ℝ) by push_cast [N]; ring]
        exact (div_le_div_of_nonneg_right h1 hM_pos.le).trans_eq (by ring)
      have hbase_ge : 1 - 1 / (4 * (N : ℝ)) ≤ 1 - (1 - q) / (M : ℝ) := by linarith
      have hbase0 : 0 ≤ 1 - 1 / (4 * (N : ℝ)) := by
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        have hdiv1 : 1 / (4 * (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith [hdiv1]
      have hbase1 : 1 - (1 - q) / (M : ℝ) ≤ 1 := by
        linarith [div_nonneg (sub_nonneg.mpr hq_hi) hM_pos.le]
      have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - 1 / (4 * (N : ℝ))) N
      rw [show 1 + (N : ℝ) * ((1 - 1 / (4 * (N : ℝ))) - 1) = 3 / 4 by
        field_simp [hN_pos.ne']; ring] at hbern
      exact hbern.trans ((pow_le_pow_left₀ hbase0 hbase_ge N).trans
        (pow_le_pow_of_le_one (hbase0.trans hbase_ge) hbase1 t.2.le))
  have hmean : (3 / 4 : ℝ) ≤
      ∫ b, avgMultiplier (canonicalBernoulli N) q b ∂(bernoulliBoolMeasure M N) := by
    simp only [avgMultiplier_def]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hconst : (3 / 4 : ℝ) = (N : ℝ)⁻¹ * ∑ _t : Fin N, (3 / 4 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    exact hconst.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hmean_t t)
      (inv_nonneg.mpr hN_pos.le))
  have hjensen : (∫ b, avgMultiplier (canonicalBernoulli N) q b ∂(bernoulliBoolMeasure M N)) ^ 2 ≤
      ∫ b, (avgMultiplier (canonicalBernoulli N) q b) ^ 2 ∂(bernoulliBoolMeasure M N) :=
    (Even.convexOn_pow (by decide)).map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ mem_univ _) Integrable.of_finite Integrable.of_finite
  nlinarith

private lemma sum_geom_sq_lower_bound {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T) {q : ℝ} (hq : q ≤ -2) :
    let N := M * T
    let β := doobBeta M q
    let δ := 1 - β
    (N : ℝ) / 12 ≤ δ ^ 2 * ∑ ℓ ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (ℓ + 1), β ^ r) ^ 2 := by
  intro N β δ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hN2 : 2 ≤ N := by simpa [N] using Nat.mul_le_mul hM hT
  have hδ_ge : 3 / (M : ℝ) ≤ δ := by
    rw [show δ = (1 - q) / (M : ℝ) by
      dsimp only [δ, β]; rw [doobBeta_def]; field_simp [hM_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hNδ_ge : 3 ≤ (N : ℝ) * δ := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hMδ : 3 ≤ (M : ℝ) * δ := by
      simpa [mul_div_cancel₀ _ hM_pos.ne'] using mul_le_mul_of_nonneg_left hδ_ge hM_pos.le
    rw [show (N : ℝ) = (M : ℝ) * (T : ℝ) by push_cast [N]; ring]
    nlinarith
  rw [Finset.mul_sum, Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [← mul_pow, show δ * ∑ r ∈ Finset.range (ℓ + 1), β ^ r = 1 - β ^ (ℓ + 1) by
      dsimp only [δ]; rw [mul_comm, geom_sum_mul_neg]]]
  by_cases hβ0 : 0 ≤ β
  · have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
    have hN3 : 3 ≤ N := by exact_mod_cast (by nlinarith : (3 : ℝ) ≤ N)
    let S := Finset.Ico ((N - 1) / 3) (N - 1)
    have hS_sub : S ⊆ Finset.range (N - 1) :=
      fun _ hℓ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2
    have hterm : ∀ ℓ ∈ S, (1 / 4 : ℝ) ≤ (1 - β ^ (ℓ + 1)) ^ 2 := fun ℓ hℓ ↦ by
      have hℓ_ge : (N - 1) / 3 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have h3ℓ : (N : ℝ) ≤ 3 * ((ℓ : ℝ) + 1) := by exact_mod_cast (by omega : N ≤ 3 * (ℓ + 1))
      have hδℓ : 1 ≤ δ * ((ℓ : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : (N : ℝ) / 3 ≤ (ℓ : ℝ) + 1) hδ_pos.le]
      have hβ_exp : β ≤ Real.exp (-δ) := by
        have he := Real.add_one_le_exp (-δ)
        rwa [show (-δ) + 1 = β by dsimp only [δ]; ring] at he
      have hpow_exp : β ^ (ℓ + 1) ≤ Real.exp (-1) :=
        (pow_le_pow_left₀ hβ0 hβ_exp (ℓ + 1)).trans_eq (Real.exp_nat_mul (-δ) (ℓ + 1)).symm |>.trans
          (Real.exp_le_exp.mpr (by push_cast; nlinarith))
      have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
      nlinarith [hpow_exp.trans hexp_half]
    have hsum_ge : (S.card : ℝ) * (1 / 4 : ℝ) ≤
        ∑ ℓ ∈ Finset.range (N - 1), (1 - β ^ (ℓ + 1)) ^ 2 :=
      (by rw [Finset.sum_const, nsmul_eq_mul] : (S.card : ℝ) * (1 / 4 : ℝ) = ∑ _ℓ ∈ S, (1 / 4 : ℝ))
        |>.trans_le ((Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _))
    have hcard_r : (N : ℝ) / 3 ≤ (S.card : ℝ) := by
      have : (N : ℝ) ≤ 3 * (S.card : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Ico]; omega : N ≤ 3 * S.card)
      linarith
    linarith
  · push Not at hβ0
    let S := (Finset.range (N / 2)).image (fun k ↦ 2 * k)
    have hS_sub : S ⊆ Finset.range (N - 1) := fun ℓ hℓ ↦ by
      rcases Finset.mem_image.mp hℓ with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    have hterm : ∀ ℓ ∈ S, (1 : ℝ) ≤ (1 - β ^ (ℓ + 1)) ^ 2 := fun ℓ hℓ ↦ by
      rcases Finset.mem_image.mp hℓ with ⟨k, _, rfl⟩
      have hodd : β ^ (2 * k + 1) ≤ 0 :=
        (pow_succ β (2 * k)).symm ▸ (pow_mul β 2 k).symm ▸
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg β) k) hβ0.le
      nlinarith
    have hsum_ge : (S.card : ℝ) ≤ ∑ ℓ ∈ Finset.range (N - 1), (1 - β ^ (ℓ + 1)) ^ 2 :=
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one] : (S.card : ℝ) = ∑ _ℓ ∈ S, (1 : ℝ)).trans_le
        ((Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _))
    have hSc : S.card = N / 2 := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
    have hcard_r : (N : ℝ) / 3 ≤ (S.card : ℝ) := by
      have : (N : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast (by rw [hSc]; omega : N ≤ 3 * S.card)
      linarith
    linarith

/-- **Lemma 19, Case 2** (`bernoulliBoolMeasure` form): for `2 ≤ M`, `1 ≤ T`, `N = M * T`, and
`q ≤ -2`, `\mathbb{E}[Z_N(q)^2] ≥ 1 / (24 T)`. -/
theorem avgMultiplier_sq_integral_ge_of_le_neg_two {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    {q : ℝ} (hq : q ≤ -2) :
    (1 / (24 * (T : ℝ))) ≤
      ∫ b, (avgMultiplier (canonicalBernoulli (M * T)) q b) ^ 2
        ∂(bernoulliBoolMeasure M (M * T)) := by
  let N := M * T
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := Nat.mul_pos (by omega) hT
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let β := doobBeta M q
  let δ := 1 - β
  have hδ_eq : δ = (1 - q) / (M : ℝ) := by
    dsimp only [δ, β]; rw [doobBeta_def]; field_simp [hM_pos.ne']; ring
  have hα_ge : 1 ≤ doobAlpha M q := by
    rw [doobAlpha_def]; linarith [div_nonneg (by nlinarith : 0 ≤ q ^ 2 - 1) hM_pos.le]
  have hv_ge : ((M : ℝ) / 2) * δ ^ 2 ≤ doobVar M q := by
    have hv_eq : doobVar M q = ((M : ℝ) - 1) * δ ^ 2 := by
      rw [doobVar_def, hδ_eq]; field_simp [hM_pos.ne']; ring
    have hM2_r : (2 : ℝ) ≤ M := by exact_mod_cast hM
    rw [hv_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
  have hv_nonneg : 0 ≤ doobVar M q := (mul_nonneg (by positivity) (sq_nonneg δ)).trans hv_ge
  rw [integral_avgMultiplier_sq_eq_doobMartingale_sum hM1 hN1 q]
  have hinc_ge : (doobVar M q / (N : ℝ) ^ 2) *
        ∑ s ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (N - (s + 1)), β ^ r) ^ 2 ≤
      ∑ s ∈ Finset.range (N - 1),
        ∫ b, (doobIncrement M N q s b) ^ 2 ∂(bernoulliBoolMeasure M N) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [integral_doobIncrement_sq hM1 q (lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.sub_le N 1))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hv_nonneg (one_le_pow₀ hα_ge)) (sq_nonneg _)) (sq_nonneg _)
  have hreflect : ∑ s ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (N - (s + 1)), β ^ r) ^ 2 =
      ∑ ℓ ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (ℓ + 1), β ^ r) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun ℓ ↦ (∑ r ∈ Finset.range (ℓ + 1), β ^ r) ^ 2) (N - 1)]
    exact Finset.sum_congr rfl fun s hs ↦ by
      have hs_lt := Finset.mem_range.mp hs; rw [show N - 1 - 1 - s + 1 = N - (s + 1) by omega]
  have hgeom := sum_geom_sq_lower_bound hM hT hq
  have h2 : (1 / (24 * (T : ℝ))) = ((M : ℝ) / (2 * (N : ℝ) ^ 2)) * ((N : ℝ) / 12) := by
    rw [show (N : ℝ) = (M : ℝ) * (T : ℝ) by push_cast [N]; ring]
    field_simp [hM_pos.ne', hT_pos.ne']; ring
  have hchain : (1 / (24 * (T : ℝ))) ≤ (doobVar M q / (N : ℝ) ^ 2) *
      ∑ s ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (N - (s + 1)), β ^ r) ^ 2 := by
    rw [hreflect]
    calc (1 / (24 * (T : ℝ))) = ((M : ℝ) / (2 * (N : ℝ) ^ 2)) * ((N : ℝ) / 12) := h2
      _ ≤ ((M : ℝ) / (2 * (N : ℝ) ^ 2)) *
            (δ ^ 2 * ∑ ℓ ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (ℓ + 1), β ^ r) ^ 2) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (((M : ℝ) / 2 * δ ^ 2) / (N : ℝ) ^ 2) *
            ∑ ℓ ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (ℓ + 1), β ^ r) ^ 2 := by ring
      _ ≤ (doobVar M q / (N : ℝ) ^ 2) *
            ∑ ℓ ∈ Finset.range (N - 1), (∑ r ∈ Finset.range (ℓ + 1), β ^ r) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv_ge (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [sq_nonneg ((N : ℝ)⁻¹ * ∑ t : Fin N, β ^ t.1), hinc_ge, hchain]

private lemma integral_avgMultiplier_sq_eq_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N : ℕ} {B : Fin N → Ω → Bool} (hB_meas : ∀ s, Measurable (B s))
    (hmap : μ.map (fun ω s ↦ B s ω) = bernoulliBoolMeasure M N) (q : ℝ) :
    ∫ ω, (avgMultiplier B q ω) ^ 2 ∂μ =
      ∫ b, (avgMultiplier (canonicalBernoulli N) q b) ^ 2 ∂(bernoulliBoolMeasure M N) := by
  have hpi_meas : Measurable (fun ω (s : Fin N) ↦ B s ω) := measurable_pi_iff.mpr hB_meas
  have hg_meas : Measurable (fun b : Fin N → Bool ↦
      (avgMultiplier (canonicalBernoulli N) q b) ^ 2) :=
    (measurable_avgMultiplier (fun s ↦ measurable_pi_apply s) q).pow_const 2
  have hcomp : (fun ω ↦ (avgMultiplier B q ω) ^ 2) =
      fun ω ↦ (avgMultiplier (canonicalBernoulli N) q (fun s ↦ B s ω)) ^ 2 := rfl
  rw [hcomp, ← hmap, integral_map hpi_meas.aemeasurable hg_meas.aestronglyMeasurable]

/-- **Lemma 19, Case 1** (`\label{lem:fresh_replacement_multiplier_lb}`, general `iIndepFun`
form): for any mutually independent `Bernoulli(1 / M)` tuple `B : Fin (M * T) → Ω → Bool` on a
probability space `(Ω, μ)` (`2 ≤ M`, `1 ≤ T`) and `q ∈ [1 - 1 / (4 T), 1]`,
`\mathbb{E}[Z_{MT}(q)^2] ≥ 9 / 16`. -/
theorem fresh_replacement_multiplier_lb_case1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    {B : Fin (M * T) → Ω → Bool} (hB_meas : ∀ s, Measurable (B s))
    (hB_indep : ProbabilityTheory.iIndepFun B μ)
    (hB_prob : ∀ s, μ (B s ⁻¹' {true}) = (M : ENNReal)⁻¹)
    {q : ℝ} (hq_lo : 1 - 1 / (4 * (T : ℝ)) ≤ q) (hq_hi : q ≤ 1) :
    (9 / 16 : ℝ) ≤ ∫ ω, (avgMultiplier B q ω) ^ 2 ∂μ := by
  have hmap := map_iIndepFun_eq_bernoulliBoolMeasure (by omega : 1 ≤ M) hB_meas hB_indep hB_prob
  rw [integral_avgMultiplier_sq_eq_map hB_meas hmap q]
  exact avgMultiplier_sq_integral_ge_of_near_one hM hT hq_lo hq_hi

/-- **Lemma 19, Case 2** (`\label{lem:fresh_replacement_multiplier_lb}`, general `iIndepFun`
form): for any mutually independent `Bernoulli(1 / M)` tuple `B : Fin (M * T) → Ω → Bool` on a
probability space `(Ω, μ)` (`2 ≤ M`, `1 ≤ T`) and `q ≤ -2`,
`\mathbb{E}[Z_{MT}(q)^2] ≥ 1 / (24 T)`. -/
theorem fresh_replacement_multiplier_lb_case2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    {B : Fin (M * T) → Ω → Bool} (hB_meas : ∀ s, Measurable (B s))
    (hB_indep : ProbabilityTheory.iIndepFun B μ)
    (hB_prob : ∀ s, μ (B s ⁻¹' {true}) = (M : ENNReal)⁻¹)
    {q : ℝ} (hq : q ≤ -2) :
    (1 / (24 * (T : ℝ))) ≤ ∫ ω, (avgMultiplier B q ω) ^ 2 ∂μ := by
  have hmap := map_iIndepFun_eq_bernoulliBoolMeasure (by omega : 1 ≤ M) hB_meas hB_indep hB_prob
  rw [integral_avgMultiplier_sq_eq_map hB_meas hmap q]
  exact avgMultiplier_sq_integral_ge_of_le_neg_two hM hT hq

/-- **Lemma 19 bridged to `P.freshHistLaw`**: for any single-step indicator `φ : FreshStepSample M
𝒵 → Bool` pushed forward by `P.freshStepLaw` to `bernoulliStepMeasure M`, both cases of Lemma 19
hold under `P.freshHistLaw (M * T)`. -/
theorem fresh_replacement_multiplier_lb_freshHist {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hP : InProblemClassAt P H B σ xStar) (hM : 2 ≤ M) {T : ℕ} (hT : 1 ≤ T)
    {φ : FreshStepSample M 𝒵 → Bool} (hφ_meas : Measurable φ)
    (hφ_step : P.freshStepLaw.map φ = bernoulliStepMeasure M) :
    (∀ q : ℝ, 1 - 1 / (4 * (T : ℝ)) ≤ q → q ≤ 1 →
      (9 / 16 : ℝ) ≤ ∫ ω, (avgMultiplier (fun s ω ↦ φ (ω s)) q ω) ^ 2 ∂(P.freshHistLaw (M * T))) ∧
    (∀ q : ℝ, q ≤ -2 →
      (1 / (24 * (T : ℝ))) ≤
        ∫ ω, (avgMultiplier (fun s ω ↦ φ (ω s)) q ω) ^ 2 ∂(P.freshHistLaw (M * T))) := by
  have hmap := map_freshHistLaw_eq_bernoulliBoolMeasure hP hφ_meas hφ_step (M * T)
  have hB_meas : ∀ s : Fin (M * T), Measurable (fun ω : FreshHist M 𝒵 (M * T) ↦ φ (ω s)) :=
    fun s ↦ hφ_meas.comp (measurable_pi_apply s)
  refine ⟨fun q hlo hhi ↦ ?_, fun q hq ↦ ?_⟩
  · rw [integral_avgMultiplier_sq_eq_map hB_meas hmap q]
    exact avgMultiplier_sq_integral_ge_of_near_one hM hT hlo hhi
  · rw [integral_avgMultiplier_sq_eq_map hB_meas hmap q]
    exact avgMultiplier_sq_integral_ge_of_le_neg_two hM hT hq

end Lemma19

/-! ### 4. Orthogonal Direct Sums on `EuclideanSpace` and `ProblemInstance` -/

section DirectSum

/-- Left coordinate projection `EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₁)`.
-/
def splitProjLeft (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin d₁ ↦ x (Fin.castAdd d₂ i))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- Right coordinate projection `EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₂)`.
-/
def splitProjRight (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin d₂ ↦ x (Fin.natAdd d₁ j))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- Left isometric embedding `EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂))`.
-/
def splitInl (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x₁ ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ x₁ i) (fun _ ↦ 0))
      map_add' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
      map_smul' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k }

/-- Right isometric embedding `EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂))`.
-/
def splitInr (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x₂ ↦ WithLp.toLp 2 (Fin.addCases (fun _ ↦ 0) (fun j ↦ x₂ j))
      map_add' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
      map_smul' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k }

/-- Orthogonal concatenation `splitVec x₁ x₂ := splitInl d₁ d₂ x₁ + splitInr d₁ d₂ x₂`. -/
def splitVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  splitInl d₁ d₂ x₁ + splitInr d₁ d₂ x₂

/-- Definitional formula for `splitVec`. -/
theorem splitVec_def {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    splitVec x₁ x₂ = splitInl d₁ d₂ x₁ + splitInr d₁ d₂ x₂ := by rfl

@[simp]
private lemma splitProjLeft_apply {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (i : Fin d₁) :
    splitProjLeft d₁ d₂ x i = x (Fin.castAdd d₂ i) := rfl

@[simp]
private lemma splitProjRight_apply {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (j : Fin d₂) : splitProjRight d₁ d₂ x j = x (Fin.natAdd d₁ j) := rfl

@[simp]
private lemma splitVec_castAdd {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    splitVec x₁ x₂ (Fin.castAdd d₂ i) = x₁ i := by simp [splitVec_def, splitInl, splitInr]

@[simp]
private lemma splitVec_natAdd {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    splitVec x₁ x₂ (Fin.natAdd d₁ j) = x₂ j := by simp [splitVec_def, splitInl, splitInr]

@[simp]
private lemma splitProjLeft_splitVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) : splitProjLeft d₁ d₂ (splitVec x₁ x₂) = x₁ := by ext i; simp

@[simp]
private lemma splitProjRight_splitVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) : splitProjRight d₁ d₂ (splitVec x₁ x₂) = x₂ := by ext j; simp

@[simp]
private lemma splitVec_splitProj {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    splitVec (splitProjLeft d₁ d₂ x) (splitProjRight d₁ d₂ x) = x := by
  ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

private lemma splitVec_sub {d₁ d₂ : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    splitVec (x₁ - y₁) (x₂ - y₂) = splitVec x₁ x₂ - splitVec y₁ y₂ := by
  simp only [splitVec_def, map_sub]; abel

private lemma splitVec_smul {d₁ d₂ : ℕ} (c : ℝ) (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    splitVec (c • x₁) (c • x₂) = c • splitVec x₁ x₂ := by
  simp only [splitVec_def, map_smul, smul_add]

private lemma finAvgVec_splitVec {α : Type*} [Fintype α] {d₁ d₂ : ℕ}
    (u : α → EuclideanSpace ℝ (Fin d₁)) (v : α → EuclideanSpace ℝ (Fin d₂)) :
    finAvgVec (fun a ↦ splitVec (u a) (v a)) = splitVec (finAvgVec u) (finAvgVec v) := by
  simp only [finAvgVec_def, splitVec_def, Finset.sum_add_distrib, ← map_sum, ← map_smul, smul_add]

private lemma inner_splitVec {d₁ d₂ : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    ⟪splitVec x₁ x₂, splitVec y₁ y₂⟫ = ⟪x₁, y₁⟫ + ⟪x₂, y₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_add,
    splitVec_castAdd, splitVec_natAdd]

private lemma norm_splitVec_sq {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) : ‖splitVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, inner_splitVec]

private lemma norm_splitProj_sq_add {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ‖splitProjLeft d₁ d₂ x‖ ^ 2 + ‖splitProjRight d₁ d₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← norm_splitVec_sq, splitVec_splitProj]

private lemma hasFDerivAt_directSum {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} {f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    {g₁ : EuclideanSpace ℝ (Fin d₁)} {g₂ : EuclideanSpace ℝ (Fin d₂)}
    {x : EuclideanSpace ℝ (Fin (d₁ + d₂))}
    (hf₁ : HasFDerivAt f₁ (innerSL ℝ g₁) (splitProjLeft d₁ d₂ x))
    (hf₂ : HasFDerivAt f₂ (innerSL ℝ g₂) (splitProjRight d₁ d₂ x)) :
    HasFDerivAt (fun z ↦ f₁ (splitProjLeft d₁ d₂ z) + f₂ (splitProjRight d₁ d₂ z))
      (innerSL ℝ (splitVec g₁ g₂)) x := by
  refine ((hf₁.comp x (splitProjLeft d₁ d₂).hasFDerivAt).add
    (hf₂.comp x (splitProjRight d₁ d₂).hasFDerivAt)).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  conv_rhs => rw [← splitVec_splitProj v]
  rw [inner_splitVec]

/-- Direct-sum smoothness: `F = f₁ ∘ proj₁ + f₂ ∘ proj₂` has `(max L₁ L₂)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_directSum {d₁ d₂ : ℕ} {L₁ L₂ : ℝ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ}
    {g₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    {g₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (max L₁ L₂)
      (fun x ↦ f₁ (splitProjLeft d₁ d₂ x) + f₂ (splitProjRight d₁ d₂ x))
      (fun x ↦ splitVec (g₁ (splitProjLeft d₁ d₂ x)) (g₂ (splitProjRight d₁ d₂ x))) := by
  have hmax0 : 0 ≤ max L₁ L₂ := le_max_of_le_left h₁.nonneg
  refine ⟨hmax0, fun x ↦ hasFDerivAt_directSum (h₁.hasFDerivAt _) (h₂.hasFDerivAt _), fun x y ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hmax0 (norm_nonneg _))
  rw [← splitVec_sub, norm_splitVec_sq, mul_pow, ← norm_splitProj_sq_add (x - y), map_sub, map_sub]
  have hl1 := (pow_le_pow_left₀ (norm_nonneg _)
    (h₁.lipschitz (splitProjLeft d₁ d₂ x) (splitProjLeft d₁ d₂ y)) 2).trans_eq (mul_pow _ _ _)
  have hl2 := (pow_le_pow_left₀ (norm_nonneg _)
    (h₂.lipschitz (splitProjRight d₁ d₂ x) (splitProjRight d₁ d₂ y)) 2).trans_eq (mul_pow _ _ _)
  have hm1 : L₁ ^ 2 ≤ (max L₁ L₂) ^ 2 := pow_le_pow_left₀ h₁.nonneg (le_max_left L₁ L₂) 2
  have hm2 : L₂ ^ 2 ≤ (max L₁ L₂) ^ 2 := pow_le_pow_left₀ h₂.nonneg (le_max_right L₁ L₂) 2
  nlinarith [sq_nonneg ‖splitProjLeft d₁ d₂ x - splitProjLeft d₁ d₂ y‖,
    sq_nonneg ‖splitProjRight d₁ d₂ x - splitProjRight d₁ d₂ y‖]

/-- Direct-sum convexity: `f₁ ∘ proj₁ + f₂ ∘ proj₂` is convex on `univ`. -/
theorem convexOn_directSum {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} {f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    (h₁ : ConvexOn ℝ univ f₁) (h₂ : ConvexOn ℝ univ f₂) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦
      f₁ (splitProjLeft d₁ d₂ x) + f₂ (splitProjRight d₁ d₂ x)) :=
  (h₁.comp_linearMap (splitProjLeft d₁ d₂).toLinearMap).add
    (h₂.comp_linearMap (splitProjRight d₁ d₂).toLinearMap)

/-- Orthogonal direct sum of two `M`-client problem instances on independent sample spaces. -/
def directSumProblem {M d₁ d₂ : ℕ} {𝒵₁ 𝒵₂ : Type*} [MeasurableSpace 𝒵₁] [MeasurableSpace 𝒵₂]
    (P₁ : ProblemInstance M d₁ 𝒵₁) (P₂ : ProblemInstance M d₂ 𝒵₂) :
    ProblemInstance M (d₁ + d₂) (𝒵₁ × 𝒵₂) where
  dist m := (P₁.dist m).prod (P₂.dist m)
  loss x z := P₁.loss (splitProjLeft d₁ d₂ x) z.1 + P₂.loss (splitProjRight d₁ d₂ x) z.2
  gradLoss x z :=
    splitVec (P₁.gradLoss (splitProjLeft d₁ d₂ x) z.1) (P₂.gradLoss (splitProjRight d₁ d₂ x) z.2)
  F m x := P₁.F m (splitProjLeft d₁ d₂ x) + P₂.F m (splitProjRight d₁ d₂ x)
  gradF m x :=
    splitVec (P₁.gradF m (splitProjLeft d₁ d₂ x)) (P₂.gradF m (splitProjRight d₁ d₂ x))

/-- Global objective formula for `directSumProblem`. -/
theorem directSumProblem_globalObj {M d₁ d₂ : ℕ} {𝒵₁ 𝒵₂ : Type*} [MeasurableSpace 𝒵₁]
    [MeasurableSpace 𝒵₂] (P₁ : ProblemInstance M d₁ 𝒵₁) (P₂ : ProblemInstance M d₂ 𝒵₂)
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (directSumProblem P₁ P₂).globalObj x =
      P₁.globalObj (splitProjLeft d₁ d₂ x) + P₂.globalObj (splitProjRight d₁ d₂ x) := by
  simp only [ProblemInstance.globalObj_def, directSumProblem, finAvg_add]

/-- Global gradient formula for `directSumProblem`. -/
theorem directSumProblem_globalGrad {M d₁ d₂ : ℕ} {𝒵₁ 𝒵₂ : Type*} [MeasurableSpace 𝒵₁]
    [MeasurableSpace 𝒵₂] (P₁ : ProblemInstance M d₁ 𝒵₁) (P₂ : ProblemInstance M d₂ 𝒵₂)
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (directSumProblem P₁ P₂).globalGrad x =
      splitVec (P₁.globalGrad (splitProjLeft d₁ d₂ x))
        (P₂.globalGrad (splitProjRight d₁ d₂ x)) := by
  simp only [ProblemInstance.globalGrad_def, directSumProblem, finAvgVec_splitVec]

private lemma prod_fst_integral {𝒵₁ 𝒵₂ E : Type*} [MeasurableSpace 𝒵₁] [MeasurableSpace 𝒵₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ₁ : Measure 𝒵₁}
    {μ₂ : Measure 𝒵₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {g : 𝒵₁ → E}
    (hg : Integrable g μ₁) :
    Integrable (fun z : 𝒵₁ × 𝒵₂ ↦ g z.1) (μ₁.prod μ₂) ∧
      ∫ z : 𝒵₁ × 𝒵₂, g z.1 ∂(μ₁.prod μ₂) = ∫ z₁, g z₁ ∂μ₁ := by
  have hi : Integrable (fun z : 𝒵₁ × 𝒵₂ ↦ g z.1) (μ₁.prod μ₂) :=
    (measurePreserving_fst (μ := μ₁) (ν := μ₂)).integrable_comp_of_integrable hg
  exact ⟨hi, by
    rw [integral_prod (fun z : 𝒵₁ × 𝒵₂ ↦ g z.1) hi]
    simp only [integral_const, probReal_univ, one_smul]⟩

private lemma prod_snd_integral {𝒵₁ 𝒵₂ E : Type*} [MeasurableSpace 𝒵₁] [MeasurableSpace 𝒵₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ₁ : Measure 𝒵₁}
    {μ₂ : Measure 𝒵₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {g : 𝒵₂ → E}
    (hg : Integrable g μ₂) :
    Integrable (fun z : 𝒵₁ × 𝒵₂ ↦ g z.2) (μ₁.prod μ₂) ∧
      ∫ z : 𝒵₁ × 𝒵₂, g z.2 ∂(μ₁.prod μ₂) = ∫ z₂, g z₂ ∂μ₂ := by
  have hi : Integrable (fun z : 𝒵₁ × 𝒵₂ ↦ g z.2) (μ₁.prod μ₂) :=
    (measurePreserving_snd (μ := μ₁) (ν := μ₂)).integrable_comp_of_integrable hg
  exact ⟨hi, by
    rw [integral_prod_symm (fun z : 𝒵₁ × 𝒵₂ ↦ g z.2) hi]
    simp only [integral_const, probReal_univ, one_smul]⟩

/-- Direct-sum membership in `\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}`. -/
theorem inHeteroSmoothClassAt_directSum {M d₁ d₂ : ℕ} {𝒵₁ 𝒵₂ : Type*} [MeasurableSpace 𝒵₁]
    [MeasurableSpace 𝒵₂] {P₁ : ProblemInstance M d₁ 𝒵₁} {P₂ : ProblemInstance M d₂ 𝒵₂}
    {H₁ Hhat₁ B₁ σ₁ ζ₁ τ₁ H₂ Hhat₂ B₂ σ₂ ζ₂ τ₂ H Hhat B σ ζStar τ : ℝ}
    {xStar₁ : EuclideanSpace ℝ (Fin d₁)} {xStar₂ : EuclideanSpace ℝ (Fin d₂)}
    (h₁ : InHeteroSmoothClassAt P₁ H₁ Hhat₁ B₁ σ₁ ζ₁ τ₁ xStar₁)
    (h₂ : InHeteroSmoothClassAt P₂ H₂ Hhat₂ B₂ σ₂ ζ₂ τ₂ xStar₂)
    (hH : max H₁ H₂ ≤ H) (hHhat : max Hhat₁ Hhat₂ ≤ Hhat)
    (hB0 : 0 ≤ B) (hB : B₁ ^ 2 + B₂ ^ 2 ≤ B ^ 2)
    (hσ0 : 0 ≤ σ) (hσ : σ₁ ^ 2 + σ₂ ^ 2 ≤ σ ^ 2)
    (hζ0 : 0 ≤ ζStar) (hζ : ζ₁ ^ 2 + ζ₂ ^ 2 ≤ ζStar ^ 2)
    (hτ0 : 0 ≤ τ) (hτ : τ₁ ^ 2 + τ₂ ^ 2 ≤ τ ^ 2) :
    InHeteroSmoothClassAt (directSumProblem P₁ P₂) H Hhat B σ ζStar τ
      (splitVec xStar₁ xStar₂) := by
  have hP₁ := h₁.inProblemClassAt
  have hP₂ := h₂.inProblemClassAt
  have hHhat0 : 0 ≤ Hhat := (le_max_of_le_left hP₁.H_nonneg).trans hHhat
  have hprob : ∀ m : Fin M, IsProbabilityMeasure ((directSumProblem P₁ P₂).dist m) := fun m ↦ by
    have := hP₁.isProbabilityMeasure m; have := hP₂.isProbabilityMeasure m
    dsimp [directSumProblem]; infer_instance
  let p₁ : EuclideanSpace ℝ (Fin (d₁ + d₂)) × (𝒵₁ × 𝒵₂) → EuclideanSpace ℝ (Fin d₁) × 𝒵₁ :=
    fun p ↦ (splitProjLeft d₁ d₂ p.1, p.2.1)
  let p₂ : EuclideanSpace ℝ (Fin (d₁ + d₂)) × (𝒵₁ × 𝒵₂) → EuclideanSpace ℝ (Fin d₂) × 𝒵₂ :=
    fun p ↦ (splitProjRight d₁ d₂ p.1, p.2.2)
  have hp₁ : Measurable p₁ := ((splitProjLeft d₁ d₂).continuous.measurable.comp
    measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hp₂ : Measurable p₂ := ((splitProjRight d₁ d₂).continuous.measurable.comp
    measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hbase : InProblemClassAt (directSumProblem P₁ P₂) Hhat B σ (splitVec xStar₁ xStar₂) := by
    refine InProblemClassAt.mk hP₁.M_pos hHhat0 hB0 hσ0 hprob
      ((hP₁.measurable_loss.comp hp₁).add (hP₂.measurable_loss.comp hp₂))
      (((splitInl d₁ d₂).continuous.measurable.comp (hP₁.measurable_gradLoss.comp hp₁)).add
        ((splitInr d₁ d₂).continuous.measurable.comp (hP₂.measurable_gradLoss.comp hp₂)))
      (fun x z ↦ hasFDerivAt_directSum (hP₁.hasFDerivAt_loss _ z.1) (hP₂.hasFDerivAt_loss _ z.2))
      (fun m x ↦ ?_) (fun m ↦ convexOn_directSum (hP₁.convexOn m) (hP₂.convexOn m))
      (fun m ↦ (hasLipschitzGrad_directSum (hP₁.hasLipschitzGrad m)
        (hP₂.hasLipschitzGrad m)).mono hHhat)
      (fun m x ↦ ?_) (fun m x ↦ ?_) (fun x _ ↦ ?_) ?_
    · have := hP₁.isProbabilityMeasure m; have := hP₂.isProbabilityMeasure m
      have hi1 := prod_fst_integral (μ₂ := P₂.dist m)
        (hP₁.integrable_loss m (splitProjLeft d₁ d₂ x))
      have hi2 := prod_snd_integral (μ₁ := P₁.dist m)
        (hP₂.integrable_loss m (splitProjRight d₁ d₂ x))
      refine ⟨hi1.1.add hi2.1, ?_⟩; dsimp [directSumProblem]
      rw [integral_add hi1.1 hi2.1, hi1.2, hi2.2, hP₁.integral_loss, hP₂.integral_loss]
    · have := hP₁.isProbabilityMeasure m; have := hP₂.isProbabilityMeasure m
      have hi1 := prod_fst_integral (μ₂ := P₂.dist m)
        (hP₁.integrable_gradLoss m (splitProjLeft d₁ d₂ x))
      have hi2 := prod_snd_integral (μ₁ := P₁.dist m)
        (hP₂.integrable_gradLoss m (splitProjRight d₁ d₂ x))
      have hc1 := (splitInl d₁ d₂).integrable_comp hi1.1
      have hc2 := (splitInr d₁ d₂).integrable_comp hi2.1
      refine ⟨hc1.add hc2, ?_⟩; dsimp [directSumProblem, splitVec]
      rw [integral_add hc1 hc2, (splitInl d₁ d₂).integral_comp_comm hi1.1,
        (splitInr d₁ d₂).integral_comp_comm hi2.1, hi1.2, hi2.2, hP₁.unbiased, hP₂.unbiased]
    · have := hP₁.isProbabilityMeasure m; have := hP₂.isProbabilityMeasure m
      have hi1 := prod_fst_integral (μ₂ := P₂.dist m)
        (hP₁.integrable_noise_sq m (splitProjLeft d₁ d₂ x))
      have hi2 := prod_snd_integral (μ₁ := P₁.dist m)
        (hP₂.integrable_noise_sq m (splitProjRight d₁ d₂ x))
      have hrew : (fun z : 𝒵₁ × 𝒵₂ ↦ ‖(directSumProblem P₁ P₂).gradLoss x z -
          (directSumProblem P₁ P₂).gradF m x‖ ^ 2) = fun z ↦
          ‖P₁.gradLoss (splitProjLeft d₁ d₂ x) z.1 - P₁.gradF m (splitProjLeft d₁ d₂ x)‖ ^ 2 +
            ‖P₂.gradLoss (splitProjRight d₁ d₂ x) z.2 -
              P₂.gradF m (splitProjRight d₁ d₂ x)‖ ^ 2 := by
        ext z; dsimp [directSumProblem]; rw [← splitVec_sub, norm_splitVec_sq]
      refine ⟨hrew ▸ hi1.1.add hi2.1, ?_⟩
      have hdist : (directSumProblem P₁ P₂).dist m = (P₁.dist m).prod (P₂.dist m) := rfl
      rw [hdist, hrew, integral_add hi1.1 hi2.1, hi1.2, hi2.2]
      exact (add_le_add (hP₁.variance_le m _) (hP₂.variance_le m _)).trans hσ
    · change (directSumProblem P₁ P₂).globalObj (splitVec xStar₁ xStar₂) ≤
        (directSumProblem P₁ P₂).globalObj x
      rw [directSumProblem_globalObj, directSumProblem_globalObj, splitProjLeft_splitVec,
        splitProjRight_splitVec]
      exact add_le_add (hP₁.globalObj_xStar_le _) (hP₂.globalObj_xStar_le _)
    · refine le_of_sq_le_sq ?_ hB0; rw [norm_splitVec_sq]
      exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hP₁.norm_xStar_le 2)
        (pow_le_pow_left₀ (norm_nonneg _) hP₂.norm_xStar_le 2)).trans hB
  refine inHeteroSmoothClassAt_iff_inZetaStarTauClassAt.mpr ⟨inZetaStarTauClassAt_iff.mpr
    ⟨hbase, hasOptHeterogeneity_iff.mpr ⟨hζ0, ?_⟩,
      hasSecondOrderHeterogeneity_iff.mpr ⟨hτ0, ?_⟩⟩, ?_⟩
  · have hrew : (fun m : Fin M ↦ ‖(directSumProblem P₁ P₂).gradF m (splitVec xStar₁ xStar₂)‖ ^ 2) =
        fun m ↦ ‖P₁.gradF m xStar₁‖ ^ 2 + ‖P₂.gradF m xStar₂‖ ^ 2 := by
      ext m; dsimp [directSumProblem]
      rw [splitProjLeft_splitVec, splitProjRight_splitVec, norm_splitVec_sq]
    rw [hrew, finAvg_add]
    exact (add_le_add (hasOptHeterogeneity_iff.mp h₁.hasOptHeterogeneity).2
      (hasOptHeterogeneity_iff.mp h₂.hasOptHeterogeneity).2).trans hζ
  · intro x y
    have hrew : (fun m : Fin M ↦
        ‖((directSumProblem P₁ P₂).gradF m x - (directSumProblem P₁ P₂).gradF m y) -
          ((directSumProblem P₁ P₂).globalGrad x - (directSumProblem P₁ P₂).globalGrad y)‖ ^ 2) =
        fun m ↦
          ‖(P₁.gradF m (splitProjLeft d₁ d₂ x) - P₁.gradF m (splitProjLeft d₁ d₂ y)) -
            (P₁.globalGrad (splitProjLeft d₁ d₂ x) - P₁.globalGrad (splitProjLeft d₁ d₂ y))‖ ^ 2 +
          ‖(P₂.gradF m (splitProjRight d₁ d₂ x) - P₂.gradF m (splitProjRight d₁ d₂ y)) -
            (P₂.globalGrad (splitProjRight d₁ d₂ x) -
              P₂.globalGrad (splitProjRight d₁ d₂ y))‖ ^ 2 := by
      ext m; rw [directSumProblem_globalGrad, directSumProblem_globalGrad]
      dsimp only [directSumProblem]; rw [← splitVec_sub, ← splitVec_sub, ← splitVec_sub,
        norm_splitVec_sq]
    rw [hrew, finAvg_add]
    have ht1 := (hasSecondOrderHeterogeneity_iff.mp h₁.hasSecondOrderHeterogeneity).2
      (splitProjLeft d₁ d₂ x) (splitProjLeft d₁ d₂ y)
    have ht2 := (hasSecondOrderHeterogeneity_iff.mp h₂.hasSecondOrderHeterogeneity).2
      (splitProjRight d₁ d₂ x) (splitProjRight d₁ d₂ y)
    rw [← norm_splitProj_sq_add (x - y), map_sub, map_sub]
    nlinarith [sq_nonneg ‖splitProjLeft d₁ d₂ x - splitProjLeft d₁ d₂ y‖,
      sq_nonneg ‖splitProjRight d₁ d₂ x - splitProjRight d₁ d₂ y‖]
  · rw [show (directSumProblem P₁ P₂).globalObj = fun x ↦
        P₁.globalObj (splitProjLeft d₁ d₂ x) + P₂.globalObj (splitProjRight d₁ d₂ x) from
      funext (directSumProblem_globalObj P₁ P₂),
      show (directSumProblem P₁ P₂).globalGrad = fun x ↦
        splitVec (P₁.globalGrad (splitProjLeft d₁ d₂ x))
          (P₂.globalGrad (splitProjRight d₁ d₂ x)) from
      funext (directSumProblem_globalGrad P₁ P₂)]
    exact (hasLipschitzGrad_directSum h₁.hasLipschitzGrad_globalObj_H
      h₂.hasLipschitzGrad_globalObj_H).mono hH

private def freshHistFst {M t : ℕ} {𝒵₁ 𝒵₂ : Type*} (ω : FreshHist M (𝒵₁ × 𝒵₂) t) :
    FreshHist M 𝒵₁ t := fun s ↦ ((ω s).1, (ω s).2.1)

private def freshHistSnd {M t : ℕ} {𝒵₁ 𝒵₂ : Type*} (ω : FreshHist M (𝒵₁ × 𝒵₂) t) :
    FreshHist M 𝒵₂ t := fun s ↦ ((ω s).1, (ω s).2.2)

private lemma freshSGD_directSum {M d₁ d₂ : ℕ} {𝒵₁ 𝒵₂ : Type*} [MeasurableSpace 𝒵₁]
    [MeasurableSpace 𝒵₂] (P₁ : ProblemInstance M d₁ 𝒵₁) (P₂ : ProblemInstance M d₂ 𝒵₂)
    (η : ℝ) :
    ∀ (t : ℕ) (ω : FreshHist M (𝒵₁ × 𝒵₂) t),
      freshSGD (directSumProblem P₁ P₂) η t ω =
        splitVec (freshSGD P₁ η t (freshHistFst ω)) (freshSGD P₂ η t (freshHistSnd ω))
  | 0, _ => by simp [freshSGD_zero, splitVec_def]
  | t + 1, ω' => by
    rw [freshSGD_succ, freshSGD_directSum P₁ P₂ η t (Fin.init ω'), freshSGD_succ, freshSGD_succ]
    dsimp only [directSumProblem]
    rw [splitProjLeft_splitVec, splitProjRight_splitVec, ← splitVec_smul, ← splitVec_sub]; rfl

private lemma freshSGDOutput_directSum {M d₁ d₂ : ℕ} {𝒵₁ 𝒵₂ : Type*} [MeasurableSpace 𝒵₁]
    [MeasurableSpace 𝒵₂] (P₁ : ProblemInstance M d₁ 𝒵₁) (P₂ : ProblemInstance M d₂ 𝒵₂)
    (N : ℕ) (η : ℝ) (ω : FreshHist M (𝒵₁ × 𝒵₂) N) :
    freshSGDOutput (directSumProblem P₁ P₂) N η ω =
      splitVec (freshSGDOutput P₁ N η (freshHistFst ω))
        (freshSGDOutput P₂ N η (freshHistSnd ω)) := by
  simp only [freshSGDOutput_def, ← finAvgVec_splitVec]
  congr 1; funext s
  have hf : freshHistFst (freshHistPrefix s.2.le ω) = freshHistPrefix s.2.le (freshHistFst ω) :=
    funext fun j ↦ by simp only [freshHistFst, freshHistPrefix_apply]
  have hs : freshHistSnd (freshHistPrefix s.2.le ω) = freshHistPrefix s.2.le (freshHistSnd ω) :=
    funext fun j ↦ by simp only [freshHistSnd, freshHistPrefix_apply]
  rw [freshSGD_directSum P₁ P₂ η s.1 (freshHistPrefix s.2.le ω), hf, hs]

private lemma map_freshHist_proj {M d₁ d₂ d₀ : ℕ} {𝒵₁ 𝒵₂ 𝒵₀ : Type*} [MeasurableSpace 𝒵₁]
    [MeasurableSpace 𝒵₂] [MeasurableSpace 𝒵₀] (P₁ : ProblemInstance M d₁ 𝒵₁)
    (P₂ : ProblemInstance M d₂ 𝒵₂) (P₀ : ProblemInstance M d₀ 𝒵₀) (hM : 0 < M)
    (hprob₁ : ∀ m, IsProbabilityMeasure (P₁.dist m))
    (hprob₂ : ∀ m, IsProbabilityMeasure (P₂.dist m))
    (hprob₀ : IsProbabilityMeasure P₀.freshStepLaw) (f : 𝒵₁ × 𝒵₂ → 𝒵₀) (hf : Measurable f)
    (hf_eq : ∀ m, ((P₁.dist m).prod (P₂.dist m)).map f = P₀.dist m) (N : ℕ) :
    ((directSumProblem P₁ P₂).freshHistLaw N).map
        (fun (ω : FreshHist M (𝒵₁ × 𝒵₂) N) (s : Fin N) ↦ ((ω s).1, f (ω s).2)) =
      P₀.freshHistLaw N := by
  let stepProj : FreshStepSample M (𝒵₁ × 𝒵₂) → FreshStepSample M 𝒵₀ := fun p ↦ (p.1, f p.2)
  have hm_step : Measurable stepProj := measurable_fst.prodMk (hf.comp measurable_snd)
  have hprob_sum : IsProbabilityMeasure (directSumProblem P₁ P₂).freshStepLaw := by
    refine ⟨?_⟩
    rw [ProblemInstance.freshStepLaw_def, finset_sum_smul_measure_apply]
    have h1 : ∀ m : Fin M, ((Measure.dirac m).prod ((directSumProblem P₁ P₂).dist m)) univ = 1 :=
      fun m ↦ by
        have := hprob₁ m; have := hprob₂ m; dsimp [directSumProblem]; exact measure_univ
    simp_rw [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)
  have hstep_eq : (directSumProblem P₁ P₂).freshStepLaw.map stepProj = P₀.freshStepLaw := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hm_step hA, ProblemInstance.freshStepLaw_def,
      ProblemInstance.freshStepLaw_def, finset_sum_smul_measure_apply,
      finset_sum_smul_measure_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have := hprob₁ m; have := hprob₂ m
    have hmp_m := (MeasurePreserving.id (Measure.dirac m)).prod ⟨hf, hf_eq m⟩
    have hsp : stepProj = Prod.map id f := rfl
    have hdm : (directSumProblem P₁ P₂).dist m = (P₁.dist m).prod (P₂.dist m) := rfl
    rw [← Measure.map_apply hm_step hA, hsp, hdm, hmp_m.map_eq]
  have hpi := measurePreserving_pi (fun _ : Fin N ↦ (directSumProblem P₁ P₂).freshStepLaw)
    (fun _ : Fin N ↦ P₀.freshStepLaw) (fun _ ↦ ⟨hm_step, hstep_eq⟩)
  rw [ProblemInstance.freshHistLaw_def, ProblemInstance.freshHistLaw_def]
  exact hpi.map_eq

/-- Additive decomposition of expected suboptimality for `freshSGDOutput` under
`directSumProblem`. -/
theorem integral_globalObj_freshSGDOutput_directSum {M d₁ d₂ : ℕ} {𝒵₁ 𝒵₂ : Type*}
    [MeasurableSpace 𝒵₁] [MeasurableSpace 𝒵₂]
    {P₁ : ProblemInstance M d₁ 𝒵₁} {P₂ : ProblemInstance M d₂ 𝒵₂}
    {H₁ B₁ σ₁ H₂ B₂ σ₂ : ℝ} {xStar₁ : EuclideanSpace ℝ (Fin d₁)}
    {xStar₂ : EuclideanSpace ℝ (Fin d₂)}
    (h₁ : InProblemClassAt P₁ H₁ B₁ σ₁ xStar₁)
    (h₂ : InProblemClassAt P₂ H₂ B₂ σ₂ xStar₂)
    (N : ℕ) (η : ℝ) :
    ∫ ω, ((directSumProblem P₁ P₂).globalObj
        (freshSGDOutput (directSumProblem P₁ P₂) N η ω) -
        (directSumProblem P₁ P₂).globalObj (splitVec xStar₁ xStar₂))
      ∂((directSumProblem P₁ P₂).freshHistLaw N) =
      (∫ ω₁, (P₁.globalObj (freshSGDOutput P₁ N η ω₁) - P₁.globalObj xStar₁)
        ∂(P₁.freshHistLaw N)) +
      (∫ ω₂, (P₂.globalObj (freshSGDOutput P₂ N η ω₂) - P₂.globalObj xStar₂)
        ∂(P₂.freshHistLaw N)) := by
  have hm_fst : Measurable (freshHistFst (M := M) (𝒵₁ := 𝒵₁) (𝒵₂ := 𝒵₂) (t := N)) :=
    measurable_pi_iff.mpr fun s ↦
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp (measurable_pi_apply s)
  have hm_snd : Measurable (freshHistSnd (M := M) (𝒵₁ := 𝒵₁) (𝒵₂ := 𝒵₂) (t := N)) :=
    measurable_pi_iff.mpr fun s ↦
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply s)
  have hmap₁ := map_freshHist_proj P₁ P₂ P₁ h₁.M_pos h₁.isProbabilityMeasure h₂.isProbabilityMeasure
    h₁.isProbabilityMeasure_freshStepLaw Prod.fst measurable_fst (fun m ↦ by
      have := h₁.isProbabilityMeasure m; have := h₂.isProbabilityMeasure m
      exact (measurePreserving_fst (μ := P₁.dist m) (ν := P₂.dist m)).map_eq) N
  have hmap₂ := map_freshHist_proj P₁ P₂ P₂ h₁.M_pos h₁.isProbabilityMeasure h₂.isProbabilityMeasure
    h₂.isProbabilityMeasure_freshStepLaw Prod.snd measurable_snd (fun m ↦ by
      have := h₁.isProbabilityMeasure m; have := h₂.isProbabilityMeasure m
      exact (measurePreserving_snd (μ := P₁.dist m) (ν := P₂.dist m)).map_eq) N
  have hmp₁ : MeasurePreserving (freshHistFst (M := M) (𝒵₁ := 𝒵₁) (𝒵₂ := 𝒵₂) (t := N))
      ((directSumProblem P₁ P₂).freshHistLaw N) (P₁.freshHistLaw N) := ⟨hm_fst, hmap₁⟩
  have hmp₂ : MeasurePreserving (freshHistSnd (M := M) (𝒵₁ := 𝒵₁) (𝒵₂ := 𝒵₂) (t := N))
      ((directSumProblem P₁ P₂).freshHistLaw N) (P₂.freshHistLaw N) := ⟨hm_snd, hmap₂⟩
  let g₁ : FreshHist M 𝒵₁ N → ℝ := fun ω₁ ↦
    P₁.globalObj (freshSGDOutput P₁ N η ω₁) - P₁.globalObj xStar₁
  let g₂ : FreshHist M 𝒵₂ N → ℝ := fun ω₂ ↦
    P₂.globalObj (freshSGDOutput P₂ N η ω₂) - P₂.globalObj xStar₂
  have hg₁_meas : Measurable g₁ :=
    (h₁.hasLipschitzGrad_globalObj.continuous.measurable.comp
      (h₁.measurable_freshSGDOutput N η)).sub measurable_const
  have hg₂_meas : Measurable g₂ :=
    (h₂.hasLipschitzGrad_globalObj.continuous.measurable.comp
      (h₂.measurable_freshSGDOutput N η)).sub measurable_const
  have hi₁ : Integrable (fun ω ↦ g₁ (freshHistFst ω))
      ((directSumProblem P₁ P₂).freshHistLaw N) :=
    hmp₁.integrable_comp_of_integrable (h₁.integrable_globalObj_freshSGDOutput_sub N η)
  have hi₂ : Integrable (fun ω ↦ g₂ (freshHistSnd ω))
      ((directSumProblem P₁ P₂).freshHistLaw N) :=
    hmp₂.integrable_comp_of_integrable (h₂.integrable_globalObj_freshSGDOutput_sub N η)
  have hpt : (fun ω ↦ (directSumProblem P₁ P₂).globalObj
      (freshSGDOutput (directSumProblem P₁ P₂) N η ω) -
      (directSumProblem P₁ P₂).globalObj (splitVec xStar₁ xStar₂)) =
      fun ω ↦ g₁ (freshHistFst ω) + g₂ (freshHistSnd ω) := by
    ext ω; simp only [directSumProblem_globalObj, freshSGDOutput_directSum,
      splitProjLeft_splitVec, splitProjRight_splitVec, g₁, g₂]; ring
  have hmap₁' : ((directSumProblem P₁ P₂).freshHistLaw N).map freshHistFst = P₁.freshHistLaw N :=
    hmap₁
  have hmap₂' : ((directSumProblem P₁ P₂).freshHistLaw N).map freshHistSnd = P₂.freshHistLaw N :=
    hmap₂
  rw [hpt, integral_add hi₁ hi₂]
  have hL₁ : ∫ ω, g₁ (freshHistFst ω) ∂((directSumProblem P₁ P₂).freshHistLaw N) =
      ∫ ω₁, g₁ ω₁ ∂(P₁.freshHistLaw N) := by
    rw [← hmap₁', integral_map hm_fst.aemeasurable hg₁_meas.aestronglyMeasurable]
  have hL₂ : ∫ ω, g₂ (freshHistSnd ω) ∂((directSumProblem P₁ P₂).freshHistLaw N) =
      ∫ ω₂, g₂ ω₂ ∂(P₂.freshHistLaw N) := by
    rw [← hmap₂', integral_map hm_snd.aemeasurable hg₂_meas.aestronglyMeasurable]
  rw [hL₁, hL₂]

end DirectSum

end Papers.arxiv_2607_14731

end
