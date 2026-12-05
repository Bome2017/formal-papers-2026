module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The Nonparametric Kiefer–Weiss Problem: Likelihood-Ratio Decision Reduction

This module formalizes i.i.d. trajectory product measures, Radon–Nikodym likelihood ratios,
sequential error probabilities, Theorem 3.2 (`\label{th:reduction}`, `\label{eq:delta_opt}`,
`\label{eq:cost_delta_opt}`, Appendix B `\label{apx:reduction}`), and the reduced optimal
stopping cost `\eqref{eq:nonpa_kiwei_stopping}` from Fauss, Poor, and Zoubir
(`arXiv:2605.31465v1`), verified under standard Lean axioms.

## Source correspondence

* Section 2 (`\label{sec:notation}`): `iidSeqMeasure`, `stepLR`, `prefixLR`, `seqLR`,
  `typeIError`, `typeIIError`.
* Section 3.2 (`\label{sec:problem}`) and Appendix B (`\label{apx:reduction}`):
  `weightedError`, `stoppingCost`, `IsOptimalLRDecisionPolicy`, `optLRDecisionPolicy`,
  `stoppingCost_le_weightedError`, `weightedError_eq_stoppingCost_of_isOptimalLRDecisionPolicy`,
  `isMinOn_weightedError_optLRDecisionPolicy`, `weightedError_eq_stoppingCost_iff`,
  `minimalStoppingCost`.
* Sections 4–5 support: `stoppingCost_mixStoppingPolicy`, `stoppingCost_eq_one_step`,
  `stoppingCost_truncateStoppingPolicy_sub_le`, `abs_stoppingCost_sub_stoppingCost_le`,
  `convexOn_minimalStoppingCost_c`, `concaveOn_minimalStoppingCost_z`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Trajectory and Prefix Product Measures -/

section TrajectoryMeasures

variable {X : Type*} [MeasurableSpace X]

/-- Infinite i.i.d. product measure `P^∞` on trajectory space `ℕ → X`. -/
noncomputable def iidSeqMeasure (P : Measure X) : Measure (ℕ → X) :=
  Measure.infinitePi (fun _ : ℕ ↦ P)

/-- Definitional unfolding of `iidSeqMeasure`. -/
theorem iidSeqMeasure_def (P : Measure X) :
    iidSeqMeasure P = Measure.infinitePi (fun _ : ℕ ↦ P) := by rfl

/-- `iidSeqMeasure P` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasureIidSeqMeasure (P : Measure X) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (iidSeqMeasure P) := by
  rw [iidSeqMeasure_def]; infer_instance

/-- Pushing forward `iidSeqMeasure P` along `seqPrefix t` yields the product measure `P^t`. -/
theorem iidSeqMeasure_map_seqPrefix (P : Measure X) [IsProbabilityMeasure P] (t : ℕ) :
    (iidSeqMeasure P).map (seqPrefix t) = Measure.pi fun _ : Fin t ↦ P := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_seqPrefix t) (.univ_pi hs), iidSeqMeasure_def]
  let u : ℕ → Set X := fun n ↦ if h : n < t then s ⟨n, h⟩ else Set.univ
  have hpre : seqPrefix (X := X) t ⁻¹' Set.univ.pi s = Set.pi (Finset.range t : Set ℕ) u := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range, seqPrefix_apply, u]
    exact ⟨fun hx n hn ↦ by simpa [hn] using hx ⟨n, hn⟩,
      fun hx i ↦ by simpa [i.2] using hx i.1 i.2⟩
  have hu : ∀ n ∈ Finset.range t, MeasurableSet (u n) := fun n hn ↦ by
    have hlt : n < t := Finset.mem_range.mp hn
    simp [u, hlt, hs ⟨n, hlt⟩]
  rw [hpre, Measure.infinitePi_pi _ hu, ← Fin.prod_univ_eq_prod_range (fun n ↦ P (u n)) t]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [u, i.2]

/-- Prepending an independent `P`-distributed coordinate preserves `iidSeqMeasure P`. -/
theorem iidSeqMeasure_eq_map_consSeq (P : Measure X) [IsProbabilityMeasure P] :
    (P.prod (iidSeqMeasure P)).map (fun p : X × (ℕ → X) ↦ consSeq p.1 p.2) =
      iidSeqMeasure P := by
  rw [iidSeqMeasure_def]
  refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ P) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_consSeq_uncurry
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)]
  classical
  let A : Set X := if 0 ∈ s then t 0 else Set.univ
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have hpre : (fun p : X × (ℕ → X) ↦ consSeq p.1 p.2) ⁻¹' Set.pi (s : Set ℕ) t =
      A ×ˢ Set.pi (s' : Set ℕ) (fun m ↦ t (m + 1)) := by
    ext ⟨x₀, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, s',
      Finset.mem_preimage]
    refine ⟨fun h ↦ ⟨by split_ifs with h0 <;> [simpa using h 0 h0; trivial],
      fun m hm ↦ by simpa using h (m + 1) hm⟩, fun ⟨hx₀, hx⟩ n hn ↦ ?_⟩
    cases n with
    | zero => simpa [hn] using hx₀
    | succ m => simpa using hx m hn
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun m _ ↦ ht (m + 1)]
  by_cases h0 : 0 ∈ s
  · simp only [A, h0, ↓reduceIte]
    have hs_eq : s = insert 0 (s'.image Nat.succ) := by ext n; cases n <;> simp [h0, s']
    nth_rw 1 [hs_eq]
    rw [Finset.prod_insert (by simp), Finset.prod_image fun a _ b _ h ↦ Nat.succ.inj h]
  · simp only [A, h0, ↓reduceIte, measure_univ, one_mul]
    refine Finset.prod_bij (fun m _ ↦ m + 1) (fun m hm ↦ by simpa [s'] using hm)
      (fun a _ b _ h ↦ Nat.succ.inj h) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
    cases n with
    | zero => exact absurd hn h0
    | succ m => exact ⟨m, by simpa [s'] using hn, rfl⟩

/-- Tonelli disintegration of `iidSeqMeasure P` into initial coordinate `x₀` and tail `x`. -/
theorem lintegral_iidSeqMeasure_cons (P : Measure X) [IsProbabilityMeasure P]
    {f : (ℕ → X) → ℝ≥0∞} (hf : AEMeasurable f (iidSeqMeasure P)) :
    ∫⁻ x, f x ∂(iidSeqMeasure P) =
      ∫⁻ x₀, ∫⁻ x, f (consSeq x₀ x) ∂(iidSeqMeasure P) ∂P := by
  have hmap := iidSeqMeasure_eq_map_consSeq P
  have hf' : AEMeasurable f ((P.prod (iidSeqMeasure P)).map
      (fun p : X × (ℕ → X) ↦ consSeq p.1 p.2)) := hmap.symm ▸ hf
  nth_rw 1 [← hmap]
  rw [lintegral_map' hf' measurable_consSeq_uncurry.aemeasurable,
    lintegral_prod (fun p : X × (ℕ → X) ↦ f (consSeq p.1 p.2))
      (hf'.comp_measurable measurable_consSeq_uncurry)]

/-- Fubini disintegration of `iidSeqMeasure P` into initial coordinate `x₀` and tail `x`. -/
theorem integral_iidSeqMeasure_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure X) [IsProbabilityMeasure P] {f : (ℕ → X) → E}
    (hf : Integrable f (iidSeqMeasure P)) :
    ∫ x, f x ∂(iidSeqMeasure P) =
      ∫ x₀, ∫ x, f (consSeq x₀ x) ∂(iidSeqMeasure P) ∂P := by
  have hmap := iidSeqMeasure_eq_map_consSeq P
  have hf' : Integrable f ((P.prod (iidSeqMeasure P)).map
      (fun p : X × (ℕ → X) ↦ consSeq p.1 p.2)) := hmap.symm ▸ hf
  have hcomp : Integrable (fun p : X × (ℕ → X) ↦ f (consSeq p.1 p.2))
      (P.prod (iidSeqMeasure P)) :=
    (integrable_map_measure hf'.aestronglyMeasurable
      measurable_consSeq_uncurry.aemeasurable).mp hf'
  nth_rw 1 [← hmap]
  rw [integral_map measurable_consSeq_uncurry.aemeasurable hf'.aestronglyMeasurable,
    integral_prod _ hcomp]

/-- Integrating a finite-prefix function against `iidSeqMeasure P` reduces to `Measure.pi`. -/
theorem integral_seqPrefix_iidSeqMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure X) [IsProbabilityMeasure P] (t : ℕ) {f : (Fin t → X) → E}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : Fin t ↦ P)) :
    ∫ x, f (seqPrefix t x) ∂(iidSeqMeasure P) =
      ∫ u, f u ∂(Measure.pi fun _ : Fin t ↦ P) := by
  have hmap := iidSeqMeasure_map_seqPrefix P t
  have hf' : AEStronglyMeasurable f ((iidSeqMeasure P).map (seqPrefix t)) := hmap.symm ▸ hf
  rw [← hmap, integral_map (measurable_seqPrefix t).aemeasurable hf']

end TrajectoryMeasures

/-! ### 2. Radon–Nikodym Likelihood Ratios and Change of Measure -/

section LikelihoodRatios

variable {X : Type*} [MeasurableSpace X]

/-- Single-step Radon–Nikodym likelihood ratio `(P₁.rnDeriv P₀ x).toReal`. -/
noncomputable def stepLR (P₀ P₁ : Measure X) (x : X) : ℝ := (P₁.rnDeriv P₀ x).toReal

/-- Definitional unfolding of `stepLR`. -/
theorem stepLR_def (P₀ P₁ : Measure X) :
    stepLR P₀ P₁ = fun x ↦ (P₁.rnDeriv P₀ x).toReal := by rfl

@[simp, grind =]
theorem stepLR_apply (P₀ P₁ : Measure X) (x : X) :
    stepLR P₀ P₁ x = (P₁.rnDeriv P₀ x).toReal := by rfl

/-- Finite-prefix product likelihood ratio `\prod_{i=0}^{t-1} (dP₁/dP₀)(u_i)`. -/
noncomputable def prefixLR (P₀ P₁ : Measure X) (t : ℕ) (u : Fin t → X) : ℝ :=
  ∏ i : Fin t, stepLR P₀ P₁ (u i)

/-- Definitional unfolding of `prefixLR`. -/
theorem prefixLR_def (P₀ P₁ : Measure X) (t : ℕ) :
    prefixLR P₀ P₁ t = fun u ↦ ∏ i : Fin t, stepLR P₀ P₁ (u i) := by rfl

@[simp, grind =]
theorem prefixLR_apply (P₀ P₁ : Measure X) (t : ℕ) (u : Fin t → X) :
    prefixLR P₀ P₁ t u = ∏ i : Fin t, stepLR P₀ P₁ (u i) := by rfl

/-- Trajectory likelihood ratio up to time `t`: `prefixLR P₀ P₁ t (seqPrefix t x)`. -/
noncomputable def seqLR (P₀ P₁ : Measure X) (t : ℕ) (x : ℕ → X) : ℝ :=
  prefixLR P₀ P₁ t (seqPrefix t x)

/-- Definitional unfolding of `seqLR`. -/
theorem seqLR_def (P₀ P₁ : Measure X) (t : ℕ) :
    seqLR P₀ P₁ t = fun x ↦ prefixLR P₀ P₁ t (seqPrefix t x) := by rfl

@[simp, grind =]
theorem seqLR_apply (P₀ P₁ : Measure X) (t : ℕ) (x : ℕ → X) :
    seqLR P₀ P₁ t x = prefixLR P₀ P₁ t (seqPrefix t x) := by rfl

/-- Nonnegativity `0 ≤ stepLR P₀ P₁ x`. -/
theorem stepLR_nonneg (P₀ P₁ : Measure X) (x : X) : 0 ≤ stepLR P₀ P₁ x := ENNReal.toReal_nonneg

/-- Nonnegativity `0 ≤ prefixLR P₀ P₁ t u`. -/
theorem prefixLR_nonneg (P₀ P₁ : Measure X) (t : ℕ) (u : Fin t → X) : 0 ≤ prefixLR P₀ P₁ t u :=
  Finset.prod_nonneg fun i _ ↦ stepLR_nonneg P₀ P₁ (u i)

/-- Nonnegativity `0 ≤ seqLR P₀ P₁ t x`. -/
theorem seqLR_nonneg (P₀ P₁ : Measure X) (t : ℕ) (x : ℕ → X) : 0 ≤ seqLR P₀ P₁ t x :=
  prefixLR_nonneg P₀ P₁ t (seqPrefix t x)

/-- Empty-prefix likelihood ratio is `1`. -/
theorem prefixLR_zero (P₀ P₁ : Measure X) (u : Fin 0 → X) : prefixLR P₀ P₁ 0 u = 1 := by simp

/-- Likelihood ratio at time `0` is identically `1`. -/
theorem seqLR_zero (P₀ P₁ : Measure X) (x : ℕ → X) : seqLR P₀ P₁ 0 x = 1 := by simp

/-- Prepending `x₀` multiplies `prefixLR` by `stepLR P₀ P₁ x₀`. -/
theorem prefixLR_cons (P₀ P₁ : Measure X) (t : ℕ) (x₀ : X) (u : Fin t → X) :
    prefixLR P₀ P₁ (t + 1) (Fin.cons x₀ u) = stepLR P₀ P₁ x₀ * prefixLR P₀ P₁ t u := by
  rw [prefixLR_apply, Fin.prod_univ_succ]; simp [prefixLR_apply]

/-- One-step multiplicative update for `seqLR`. -/
theorem seqLR_succ (P₀ P₁ : Measure X) (t : ℕ) (x : ℕ → X) :
    seqLR P₀ P₁ (t + 1) x = seqLR P₀ P₁ t x * stepLR P₀ P₁ (x t) := by
  simp only [seqLR_apply, prefixLR_apply, Fin.prod_univ_castSucc, seqPrefix_apply]; rfl

/-- Shift identity peeling off the initial coordinate `x 0` in `seqLR`. -/
theorem seqLR_succ_eq_mul_shift (P₀ P₁ : Measure X) (t : ℕ) (x : ℕ → X) :
    seqLR P₀ P₁ (t + 1) x = stepLR P₀ P₁ (x 0) * seqLR P₀ P₁ t (tailSeq x) := by
  rw [seqLR_apply, seqPrefix_succ_eq_cons, prefixLR_cons, ← seqLR_apply]

/-- Evaluating `seqLR` on `consSeq x₀ x` pulls out `stepLR P₀ P₁ x₀`. -/
theorem seqLR_succ_consSeq (P₀ P₁ : Measure X) (t : ℕ) (x₀ : X) (x : ℕ → X) :
    seqLR P₀ P₁ (t + 1) (consSeq x₀ x) = stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t x := by
  rw [seqLR_succ_eq_mul_shift, consSeq_zero, tailSeq_consSeq]

/-- Measurability of `stepLR P₀ P₁`. -/
@[fun_prop]
theorem measurable_stepLR (P₀ P₁ : Measure X) : Measurable (stepLR P₀ P₁) := by
  rw [stepLR_def]; exact (Measure.measurable_rnDeriv P₁ P₀).ennreal_toReal

/-- Measurability of `prefixLR P₀ P₁ t`. -/
@[fun_prop]
theorem measurable_prefixLR (P₀ P₁ : Measure X) (t : ℕ) : Measurable (prefixLR P₀ P₁ t) := by
  rw [prefixLR_def]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_stepLR P₀ P₁).comp (measurable_pi_apply i)

/-- Measurability of `seqLR P₀ P₁ t`. -/
@[fun_prop]
theorem measurable_seqLR (P₀ P₁ : Measure X) (t : ℕ) : Measurable (seqLR P₀ P₁ t) := by
  rw [seqLR_def]; exact (measurable_prefixLR P₀ P₁ t).comp (measurable_seqPrefix t)

/-- `stepLR P₀ P₁` is `P₀`-integrable whenever `P₁` is finite. -/
theorem integrable_stepLR (P₀ P₁ : Measure X) [IsFiniteMeasure P₁] :
    Integrable (stepLR P₀ P₁) P₀ := by
  rw [stepLR_def]; exact Measure.integrable_toReal_rnDeriv

/-- Under `P₁ ≪ P₀`, the `P₀`-expectation of `stepLR P₀ P₁` is `1`. -/
theorem integral_stepLR_eq_one {P₀ P₁ : Measure X} [SigmaFinite P₀] [IsProbabilityMeasure P₁]
    (hP : P₁ ≪ P₀) : ∫ x, stepLR P₀ P₁ x ∂P₀ = 1 := by
  rw [stepLR_def, Measure.integral_toReal_rnDeriv hP, measureReal_def, measure_univ,
    ENNReal.toReal_one]

/-- `prefixLR P₀ P₁ t` is integrable under `P₀^t`. -/
theorem integrable_prefixLR (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (t : ℕ) : Integrable (prefixLR P₀ P₁ t) (Measure.pi fun _ : Fin t ↦ P₀) := by
  rw [prefixLR_def]; exact Integrable.fin_nat_prod fun _ ↦ integrable_stepLR P₀ P₁

/-- Under `P₁ ≪ P₀`, the expectation of `prefixLR P₀ P₁ t` under `P₀^t` is `1`. -/
theorem integral_prefixLR_eq_one {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (t : ℕ) :
    ∫ u, prefixLR P₀ P₁ t u ∂(Measure.pi fun _ : Fin t ↦ P₀) = 1 := by
  rw [prefixLR_def, integral_fin_nat_prod_eq_prod]
  simp [← stepLR_def, integral_stepLR_eq_one hP]

/-- `seqLR P₀ P₁ t` is integrable under `iidSeqMeasure P₀`. -/
theorem integrable_seqLR (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (t : ℕ) : Integrable (seqLR P₀ P₁ t) (iidSeqMeasure P₀) := by
  have hp : Integrable (prefixLR P₀ P₁ t) ((iidSeqMeasure P₀).map (seqPrefix t)) :=
    (iidSeqMeasure_map_seqPrefix P₀ t).symm ▸ integrable_prefixLR P₀ P₁ t
  exact (integrable_map_measure hp.aestronglyMeasurable
    (measurable_seqPrefix t).aemeasurable).mp hp

/-- Under `P₁ ≪ P₀`, the expectation of `seqLR P₀ P₁ t` under `iidSeqMeasure P₀` is `1`. -/
theorem integral_seqLR_eq_one {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (t : ℕ) :
    ∫ x, seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) = 1 := by
  rw [seqLR_def, integral_seqPrefix_iidSeqMeasure P₀ t
    (measurable_prefixLR P₀ P₁ t).aestronglyMeasurable, integral_prefixLR_eq_one hP t]

private lemma lintegral_pi_prod {t : ℕ} {μ : Measure X} [SigmaFinite μ]
    (g : Fin t → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ u : Fin t → X, ∏ i, g i (u i) ∂(Measure.pi fun _ ↦ μ) = ∏ i, ∫⁻ x, g i x ∂μ := by
  induction t with
  | zero => rw [Measure.pi_of_empty _ Fin.elim0]; simp
  | succ t ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ) 0).symm
    rw [← hmp.lintegral_comp (f := fun u : Fin (t + 1) → X ↦ ∏ i, g i (u i))
      (Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i))]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, Fin.zero_succAbove,
      cast_eq]
    have hprod : AEMeasurable (fun u : Fin t → X ↦ ∏ j, g j.succ (u j))
        (Measure.pi fun _ ↦ μ) :=
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (hg j.succ).comp (measurable_pi_apply j)).aemeasurable
    rw [lintegral_prod_mul (hg 0).aemeasurable hprod,
      ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ)]

/-- Product measure `P₁^t` equals `P₀^t` weighted by `prefixLR P₀ P₁ t` whenever `P₁ ≪ P₀`. -/
theorem measure_pi_eq_withDensity_prefixLR {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (t : ℕ) :
    (Measure.pi fun _ : Fin t ↦ P₁) =
      (Measure.pi fun _ : Fin t ↦ P₀).withDensity
        (fun u ↦ ENNReal.ofReal (prefixLR P₀ P₁ t u)) := by
  have hlt : ∀ᵐ u ∂(Measure.pi fun _ : Fin t ↦ P₀), ∀ i : Fin t, P₁.rnDeriv P₀ (u i) < ∞ := by
    rw [eventually_all]
    exact fun i ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin t ↦ P₀) (i := i)).eventually
      (Measure.rnDeriv_lt_top P₁ P₀)
  have hdensity_ae : (fun u ↦ ∏ i : Fin t, P₁.rnDeriv P₀ (u i)) =ᵐ[Measure.pi fun _ : Fin t ↦ P₀]
      fun u ↦ ENNReal.ofReal (prefixLR P₀ P₁ t u) := by
    filter_upwards [hlt] with u hu
    rw [prefixLR_apply, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ stepLR_nonneg P₀ P₁ (u i)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [stepLR_apply, ENNReal.ofReal_toReal (hu i).ne]
  rw [← withDensity_congr_ae hdensity_ae]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun u : Fin t → X ↦ ∏ i : Fin t, P₁.rnDeriv P₀ (u i)) =
      fun u ↦ ∏ i : Fin t, (s i).indicator (P₁.rnDeriv P₀) (u i) := by
    ext u
    by_cases hu : u ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hu]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hu i trivial) _).symm
    · rw [Set.indicator_of_notMem hu]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hu
      obtain ⟨i, hi⟩ := hu
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, lintegral_pi_prod _ fun i ↦ (Measure.measurable_rnDeriv P₁ P₀).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), Measure.setLIntegral_rnDeriv hP (s i)]

/-- Change-of-measure on `Fin t → X`: `∫ f dP₁^t = ∫ f * prefixLR dP₀^t` under `P₁ ≪ P₀`. -/
theorem integral_prefix_eq_integral_mul_prefixLR {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (t : ℕ) (f : (Fin t → X) → ℝ) :
    ∫ u, f u ∂(Measure.pi fun _ : Fin t ↦ P₁) =
      ∫ u, f u * prefixLR P₀ P₁ t u ∂(Measure.pi fun _ : Fin t ↦ P₀) := by
  rw [measure_pi_eq_withDensity_prefixLR hP t,
    integral_withDensity_eq_integral_toReal_smul (measurable_prefixLR P₀ P₁ t).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (prefixLR_nonneg P₀ P₁ t u), mul_comm])

/-- Change-of-measure formula for finite-prefix functionals on `ℕ → X` under `P₁ ≪ P₀`. -/
theorem integral_seqPrefix_eq_integral_mul_seqLR {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (t : ℕ) {f : (Fin t → X) → ℝ} (hf : Measurable f) :
    ∫ x, f (seqPrefix t x) ∂(iidSeqMeasure P₁) =
      ∫ x, f (seqPrefix t x) * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) := by
  rw [integral_seqPrefix_iidSeqMeasure P₁ t hf.aestronglyMeasurable,
    integral_prefix_eq_integral_mul_prefixLR hP t f,
    ← integral_seqPrefix_iidSeqMeasure P₀ t
      (hf.mul (measurable_prefixLR P₀ P₁ t)).aestronglyMeasurable
      (f := fun u ↦ f u * prefixLR P₀ P₁ t u)]
  rfl

end LikelihoodRatios

/-! ### 3. Error Probabilities and Stopping Cost -/

section ErrorAndStoppingCost

variable {X : Type*} [MeasurableSpace X]

/-- Type I error probability `\alpha(\psi, \delta) = \mathbb{E}_{0,\psi,\delta}[D]`. -/
noncomputable def typeIError (P₀ : Measure X) (ψ : StoppingPolicy X)
    (δ : DecisionPolicy X) : ℝ :=
  ∑' t : ℕ, ∫ x, δ.decide t (seqPrefix t x) * stopMass ψ t x ∂(iidSeqMeasure P₀)

/-- Definitional unfolding of `typeIError`. -/
theorem typeIError_def (P₀ : Measure X) (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    typeIError P₀ ψ δ =
      ∑' t : ℕ, ∫ x, δ.decide t (seqPrefix t x) * stopMass ψ t x ∂(iidSeqMeasure P₀) := by rfl

/-- Type II error probability `\beta(\psi, \delta) = \mathbb{E}_{1,\psi,\delta}[1 - D]`. -/
noncomputable def typeIIError (P₁ : Measure X) (ψ : StoppingPolicy X)
    (δ : DecisionPolicy X) : ℝ :=
  ∑' t : ℕ, ∫ x, (1 - δ.decide t (seqPrefix t x)) * stopMass ψ t x ∂(iidSeqMeasure P₁)

/-- Definitional unfolding of `typeIIError`. -/
theorem typeIIError_def (P₁ : Measure X) (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    typeIIError P₁ ψ δ =
      ∑' t : ℕ, ∫ x, (1 - δ.decide t (seqPrefix t x)) * stopMass ψ t x ∂(iidSeqMeasure P₁) := by rfl

/-- Weighted error objective `\alpha(\psi, \delta) + z \, \beta(\psi, \delta)`. -/
noncomputable def weightedError (P₀ P₁ : Measure X) (z : ℝ) (ψ : StoppingPolicy X)
    (δ : DecisionPolicy X) : ℝ :=
  typeIError P₀ ψ δ + z * typeIIError P₁ ψ δ

/-- Definitional unfolding of `weightedError`. -/
theorem weightedError_def (P₀ P₁ : Measure X) (z : ℝ) (ψ : StoppingPolicy X)
    (δ : DecisionPolicy X) :
    weightedError P₀ P₁ z ψ δ = typeIError P₀ ψ δ + z * typeIIError P₁ ψ δ := by rfl

private lemma integrable_of_le_stopMass {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    {ψ : StoppingPolicy X} {f : (ℕ → X) → ℝ} (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (t : ℕ) (hf_le : ∀ x, f x ≤ stopMass ψ t x) : Integrable f Q :=
  Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable
    (Eventually.of_forall fun x ↦ ⟨hf0 x, (hf_le x).trans (stopMass_le_one ψ t x)⟩)

private lemma sum_range_le_one_of_le_stopMass {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    {ψ : StoppingPolicy X} {f : ℕ → (ℕ → X) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    (hf0 : ∀ t x, 0 ≤ f t x) (hf_le : ∀ t x, f t x ≤ stopMass ψ t x) (N : ℕ) :
    ∑ t ∈ Finset.range N, ∫ x, f t x ∂Q ≤ 1 := by
  have hint : ∀ t ∈ Finset.range N, Integrable (f t) Q :=
    fun t _ ↦ integrable_of_le_stopMass (hf_meas t) (hf0 t) t (hf_le t)
  rw [← integral_finsetSum (Finset.range N) hint]
  refine (integral_mono (integrable_finsetSum _ hint) (integrable_const 1) fun x ↦ ?_).trans_eq
    (by simp)
  exact (Finset.sum_le_sum fun t _ ↦ hf_le t x).trans
    (by rw [sum_stopMass_range]; exact sub_le_self 1 (survivalProb_nonneg ψ N x))

private lemma summable_of_le_stopMass {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    {ψ : StoppingPolicy X} {f : ℕ → (ℕ → X) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    (hf0 : ∀ t x, 0 ≤ f t x) (hf_le : ∀ t x, f t x ≤ stopMass ψ t x) :
    Summable (fun t ↦ ∫ x, f t x ∂Q) :=
  summable_of_sum_range_le (c := 1) (fun t ↦ integral_nonneg (hf0 t))
    (sum_range_le_one_of_le_stopMass hf_meas hf0 hf_le)

private lemma tsum_le_one_of_le_stopMass {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    {ψ : StoppingPolicy X} {f : ℕ → (ℕ → X) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    (hf0 : ∀ t x, 0 ≤ f t x) (hf_le : ∀ t x, f t x ≤ stopMass ψ t x) :
    (∑' t, ∫ x, f t x ∂Q) ≤ 1 :=
  (summable_of_le_stopMass hf_meas hf0 hf_le).tsum_le_of_sum_range_le
    (sum_range_le_one_of_le_stopMass hf_meas hf0 hf_le)

private lemma tsum_integral_eq_integral_tsum_of_le_stopMass {Q : Measure (ℕ → X)}
    [IsProbabilityMeasure Q] {ψ : StoppingPolicy X} {f : ℕ → (ℕ → X) → ℝ}
    (hf_meas : ∀ t, Measurable (f t)) (hf0 : ∀ t x, 0 ≤ f t x)
    (hf_le : ∀ t x, f t x ≤ stopMass ψ t x) :
    (∑' t, ∫ x, f t x ∂Q) = ∫ x, ∑' t, f t x ∂Q :=
  integral_tsum_of_summable_integral_norm
    (fun t ↦ integrable_of_le_stopMass (hf_meas t) (hf0 t) t (hf_le t))
    ((summable_of_le_stopMass hf_meas hf0 hf_le).congr fun t ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hf0 t x)).symm))

private lemma summable_mul_stopMass {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    (ψ : StoppingPolicy X) {g : ℕ → (ℕ → X) → ℝ} (hg_meas : ∀ t, Measurable (g t))
    (hg_icc : ∀ t x, g t x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun t ↦ ∫ x, g t x * stopMass ψ t x ∂Q) :=
  summable_of_le_stopMass (fun t ↦ (hg_meas t).mul (measurable_stopMass ψ t))
    (fun t x ↦ mul_nonneg (hg_icc t x).1 (stopMass_nonneg ψ t x))
    (fun t x ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (hg_icc t x).2)

private lemma tsum_le_one_mul_stopMass {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    (ψ : StoppingPolicy X) {g : ℕ → (ℕ → X) → ℝ} (hg_meas : ∀ t, Measurable (g t))
    (hg_icc : ∀ t x, g t x ∈ Set.Icc (0 : ℝ) 1) :
    (∑' t, ∫ x, g t x * stopMass ψ t x ∂Q) ≤ 1 :=
  tsum_le_one_of_le_stopMass (fun t ↦ (hg_meas t).mul (measurable_stopMass ψ t))
    (fun t x ↦ mul_nonneg (hg_icc t x).1 (stopMass_nonneg ψ t x))
    (fun t x ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (hg_icc t x).2)

private lemma tsum_integral_mul_stopMass {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    (ψ : StoppingPolicy X) {g : ℕ → (ℕ → X) → ℝ} (hg_meas : ∀ t, Measurable (g t))
    (hg_icc : ∀ t x, g t x ∈ Set.Icc (0 : ℝ) 1) :
    (∑' t, ∫ x, g t x * stopMass ψ t x ∂Q) = ∫ x, ∑' t, g t x * stopMass ψ t x ∂Q :=
  tsum_integral_eq_integral_tsum_of_le_stopMass (fun t ↦ (hg_meas t).mul (measurable_stopMass ψ t))
    (fun t x ↦ mul_nonneg (hg_icc t x).1 (stopMass_nonneg ψ t x))
    (fun t x ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (hg_icc t x).2)

private lemma tsum_integral_mix {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q]
    (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {g : ℕ → (ℕ → X) → ℝ} (hg_meas : ∀ t, Measurable (g t))
    (hg_icc : ∀ t x, g t x ∈ Set.Icc (0 : ℝ) 1) :
    (∑' t : ℕ, ∫ x, g t x * stopMass (mixStoppingPolicy ψ₁ ψ₂ γ hγ) t x ∂Q) =
      γ * (∑' t : ℕ, ∫ x, g t x * stopMass ψ₁ t x ∂Q) +
        (1 - γ) * (∑' t : ℕ, ∫ x, g t x * stopMass ψ₂ t x ∂Q) := by
  have hint : ∀ ψ t, Integrable (fun x ↦ g t x * stopMass ψ t x) Q := fun ψ t ↦
    integrable_of_le_stopMass ((hg_meas t).mul (measurable_stopMass ψ t))
      (fun x ↦ mul_nonneg (hg_icc t x).1 (stopMass_nonneg ψ t x)) t
      (fun x ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (hg_icc t x).2)
  have hsumm := fun ψ ↦ summable_mul_stopMass (Q := Q) ψ hg_meas hg_icc
  have hterm : ∀ t, ∫ x, g t x * stopMass (mixStoppingPolicy ψ₁ ψ₂ γ hγ) t x ∂Q =
      γ * ∫ x, g t x * stopMass ψ₁ t x ∂Q + (1 - γ) * ∫ x, g t x * stopMass ψ₂ t x ∂Q := fun t ↦ by
    rw [show (fun x ↦ g t x * stopMass (mixStoppingPolicy ψ₁ ψ₂ γ hγ) t x) = fun x ↦
        γ * (g t x * stopMass ψ₁ t x) + (1 - γ) * (g t x * stopMass ψ₂ t x) by
        ext x; rw [stopMass_mixStoppingPolicy]; ring,
      integral_add ((hint ψ₁ t).const_mul γ) ((hint ψ₂ t).const_mul (1 - γ)),
      integral_const_mul, integral_const_mul]
  rw [tsum_congr hterm, ((hsumm ψ₁).mul_left γ).tsum_add ((hsumm ψ₂).mul_left (1 - γ)),
    tsum_mul_left, tsum_mul_left]

private lemma integrable_stopMass_mul_seqLR (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (ψ : StoppingPolicy X) (t : ℕ) {g : (ℕ → X) → ℝ}
    (hg_meas : Measurable g) (hg_icc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x ↦ g x * stopMass ψ t x * seqLR P₀ P₁ t x) (iidSeqMeasure P₀) :=
  (integrable_seqLR P₀ P₁ t).bdd_mul (c := 1)
    (hg_meas.mul (measurable_stopMass ψ t)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hg_icc x).1 (stopMass_nonneg ψ t x))]
      exact (mul_le_of_le_one_left (stopMass_nonneg ψ t x) (hg_icc x).2).trans
        (stopMass_le_one ψ t x))

private lemma integral_prefix_mul_stopMass_seqLR {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (ψ : StoppingPolicy X) (t : ℕ)
    {g : (Fin t → X) → ℝ} (hg : Measurable g) :
    ∫ x, g (seqPrefix t x) * stopMass ψ t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) =
      ∫ x, g (seqPrefix t x) * stopMass ψ t x ∂(iidSeqMeasure P₁) := by
  have h := integral_seqPrefix_eq_integral_mul_seqLR hP t
    (hg.mul (measurable_prefixStopMass ψ t)) (f := fun u ↦ g u * prefixStopMass ψ t u)
  simpa only [prefixStopMass_seqPrefix] using h.symm

/-- Stagewise summability of `typeIError`. -/
theorem summable_typeIError (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    Summable (fun t : ℕ ↦
      ∫ x, δ.decide t (seqPrefix t x) * stopMass ψ t x ∂(iidSeqMeasure P₀)) :=
  summable_mul_stopMass ψ (fun t ↦ δ.measurable_decide_seq t) (fun t _ ↦ δ.decide_mem_Icc t _)

/-- Nonnegativity `0 ≤ typeIError P₀ ψ δ`. -/
theorem typeIError_nonneg (P₀ : Measure X) (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    0 ≤ typeIError P₀ ψ δ :=
  tsum_nonneg fun t ↦ integral_nonneg fun x ↦
    mul_nonneg (δ.decide_nonneg t _) (stopMass_nonneg ψ t x)

/-- Upper bound `typeIError P₀ ψ δ ≤ 1`. -/
theorem typeIError_le_one (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (ψ : StoppingPolicy X) (δ : DecisionPolicy X) : typeIError P₀ ψ δ ≤ 1 :=
  tsum_le_one_mul_stopMass ψ (fun t ↦ δ.measurable_decide_seq t) (fun t _ ↦ δ.decide_mem_Icc t _)

/-- Tonelli form of `typeIError`. -/
theorem typeIError_eq_integral_tsum (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    typeIError P₀ ψ δ =
      ∫ x, ∑' t : ℕ, δ.decide t (seqPrefix t x) * stopMass ψ t x ∂(iidSeqMeasure P₀) :=
  tsum_integral_mul_stopMass ψ (fun t ↦ δ.measurable_decide_seq t) (fun t _ ↦ δ.decide_mem_Icc t _)

/-- Stagewise summability of `typeIIError`. -/
theorem summable_typeIIError (P₁ : Measure X) [IsProbabilityMeasure P₁]
    (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    Summable (fun t : ℕ ↦
      ∫ x, (1 - δ.decide t (seqPrefix t x)) * stopMass ψ t x ∂(iidSeqMeasure P₁)) :=
  summable_mul_stopMass ψ (fun t ↦ measurable_const.sub (δ.measurable_decide_seq t))
    (fun t _ ↦ ⟨δ.one_sub_decide_nonneg t _, δ.one_sub_decide_le_one t _⟩)

/-- Nonnegativity `0 ≤ typeIIError P₁ ψ δ`. -/
theorem typeIIError_nonneg (P₁ : Measure X) (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    0 ≤ typeIIError P₁ ψ δ :=
  tsum_nonneg fun t ↦ integral_nonneg fun x ↦
    mul_nonneg (δ.one_sub_decide_nonneg t _) (stopMass_nonneg ψ t x)

/-- Upper bound `typeIIError P₁ ψ δ ≤ 1`. -/
theorem typeIIError_le_one (P₁ : Measure X) [IsProbabilityMeasure P₁]
    (ψ : StoppingPolicy X) (δ : DecisionPolicy X) : typeIIError P₁ ψ δ ≤ 1 :=
  tsum_le_one_mul_stopMass ψ (fun t ↦ measurable_const.sub (δ.measurable_decide_seq t))
    (fun t _ ↦ ⟨δ.one_sub_decide_nonneg t _, δ.one_sub_decide_le_one t _⟩)

/-- Tonelli form of `typeIIError`. -/
theorem typeIIError_eq_integral_tsum (P₁ : Measure X) [IsProbabilityMeasure P₁]
    (ψ : StoppingPolicy X) (δ : DecisionPolicy X) :
    typeIIError P₁ ψ δ =
      ∫ x, ∑' t : ℕ, (1 - δ.decide t (seqPrefix t x)) * stopMass ψ t x ∂(iidSeqMeasure P₁) :=
  tsum_integral_mul_stopMass ψ (fun t ↦ measurable_const.sub (δ.measurable_decide_seq t))
    (fun t _ ↦ ⟨δ.one_sub_decide_nonneg t _, δ.one_sub_decide_le_one t _⟩)

/-- Nonnegativity `0 ≤ weightedError P₀ P₁ z ψ δ` for `0 ≤ z`. -/
theorem weightedError_nonneg (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z)
    (ψ : StoppingPolicy X) (δ : DecisionPolicy X) : 0 ≤ weightedError P₀ P₁ z ψ δ :=
  add_nonneg (typeIError_nonneg P₀ ψ δ) (mul_nonneg hz (typeIIError_nonneg P₁ ψ δ))

/-- Linearity of `typeIError` under `mixStoppingPolicy`. -/
theorem typeIError_mixStoppingPolicy (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (δ : DecisionPolicy X) :
    typeIError P₀ (mixStoppingPolicy ψ₁ ψ₂ γ hγ) δ =
      γ * typeIError P₀ ψ₁ δ + (1 - γ) * typeIError P₀ ψ₂ δ :=
  tsum_integral_mix ψ₁ ψ₂ γ hγ (fun t ↦ δ.measurable_decide_seq t)
    (fun t x ↦ δ.decide_mem_Icc t (seqPrefix t x))

/-- Linearity of `typeIIError` under `mixStoppingPolicy`. -/
theorem typeIIError_mixStoppingPolicy (P₁ : Measure X) [IsProbabilityMeasure P₁]
    (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (δ : DecisionPolicy X) :
    typeIIError P₁ (mixStoppingPolicy ψ₁ ψ₂ γ hγ) δ =
      γ * typeIIError P₁ ψ₁ δ + (1 - γ) * typeIIError P₁ ψ₂ δ :=
  tsum_integral_mix ψ₁ ψ₂ γ hγ (fun t ↦ measurable_const.sub (δ.measurable_decide_seq t))
    (fun t _ ↦ ⟨δ.one_sub_decide_nonneg t _, δ.one_sub_decide_le_one t _⟩)

/-- Linearity of `weightedError` under `mixStoppingPolicy`. -/
theorem weightedError_mixStoppingPolicy (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (z : ℝ) (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (δ : DecisionPolicy X) :
    weightedError P₀ P₁ z (mixStoppingPolicy ψ₁ ψ₂ γ hγ) δ =
      γ * weightedError P₀ P₁ z ψ₁ δ + (1 - γ) * weightedError P₀ P₁ z ψ₂ δ := by
  rw [weightedError_def, typeIError_mixStoppingPolicy, typeIIError_mixStoppingPolicy,
    weightedError_def, weightedError_def]; ring

/-- Reduced stopping-only Kiefer–Weiss cost
`\mathbb{E}_{0,\psi}[g(z \prod_{t=1}^T (dP₁/dP₀)(X_t))]`. -/
noncomputable def stoppingCost (P₀ P₁ : Measure X) (z : ℝ) (ψ : StoppingPolicy X) : ℝ :=
  ∫ x, ∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀)

/-- Definitional unfolding of `stoppingCost`. -/
theorem stoppingCost_def (P₀ P₁ : Measure X) (z : ℝ) (ψ : StoppingPolicy X) :
    stoppingCost P₀ P₁ z ψ =
      ∫ x, ∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀) := by rfl

private lemma measurable_stoppingCost_term (P₀ P₁ : Measure X) (z : ℝ)
    (ψ : StoppingPolicy X) (t : ℕ) :
    Measurable fun x ↦ kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x :=
  (measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t))).mul
    (measurable_stopMass ψ t)

private lemma integrable_stoppingCost_term (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) (t : ℕ) :
    Integrable (fun x ↦ kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x) (iidSeqMeasure P₀) :=
  integrable_of_le_stopMass (measurable_stoppingCost_term P₀ P₁ z ψ t)
    (fun x ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x)))
      (stopMass_nonneg ψ t x))
    t (fun x ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (kwCap_le_one _))

private lemma summable_stoppingCost_integrand (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z)
    (ψ : StoppingPolicy X) (x : ℕ → X) :
    Summable (fun t : ℕ ↦ kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x) :=
  Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x)))
      (stopMass_nonneg ψ t x))
    (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (kwCap_le_one _))
    (summable_stopMass ψ x)

private lemma integrable_stoppingCost_sum (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) :
    Integrable (fun x ↦ ∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x)
      (iidSeqMeasure P₀) :=
  Integrable.of_mem_Icc 0 1
    (Measurable.tsum (measurable_stoppingCost_term P₀ P₁ z ψ) |>.aemeasurable)
    (Eventually.of_forall fun x ↦ ⟨tsum_nonneg fun t ↦
      mul_nonneg (kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg ψ t x),
      ((summable_stoppingCost_integrand P₀ P₁ hz ψ x).tsum_le_tsum
        (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (kwCap_le_one _))
        (summable_stopMass ψ x)).trans (tsum_stopMass_le_one ψ x)⟩)

private lemma summable_stoppingCost_integral (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) :
    Summable (fun t : ℕ ↦
      ∫ x, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀)) :=
  summable_mul_stopMass ψ
    (fun t ↦ measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t)))
    (fun t x ↦ ⟨kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x)), kwCap_le_one _⟩)

/-- Series representation of `stoppingCost` for `0 ≤ z`. -/
theorem stoppingCost_eq_tsum_integral (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) :
    stoppingCost P₀ P₁ z ψ =
      ∑' t : ℕ, ∫ x, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀) :=
  (tsum_integral_mul_stopMass ψ
    (fun t ↦ measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t)))
    (fun t x ↦ ⟨kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x)), kwCap_le_one _⟩)).symm

/-- Nonnegativity `0 ≤ stoppingCost P₀ P₁ z ψ` for `0 ≤ z`. -/
theorem stoppingCost_nonneg (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) :
    0 ≤ stoppingCost P₀ P₁ z ψ :=
  integral_nonneg fun x ↦ tsum_nonneg fun t ↦
    mul_nonneg (kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg ψ t x)

/-- Upper bound `stoppingCost P₀ P₁ z ψ ≤ 1` for `0 ≤ z`. -/
theorem stoppingCost_le_one (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) : stoppingCost P₀ P₁ z ψ ≤ 1 := by
  rw [stoppingCost_eq_tsum_integral P₀ P₁ hz ψ]
  exact tsum_le_one_mul_stopMass ψ
    (fun t ↦ measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t)))
    (fun t x ↦ ⟨kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x)), kwCap_le_one _⟩)

/-- Under `P₁ ≪ P₀` and `0 ≤ z`, `stoppingCost P₀ P₁ z ψ ≤ kwCap z`. -/
theorem stoppingCost_le_kwCap {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) :
    stoppingCost P₀ P₁ z ψ ≤ kwCap z := by
  rw [kwCap_def]
  refine le_min (stoppingCost_le_one P₀ P₁ hz ψ) ?_
  rw [stoppingCost_eq_tsum_integral P₀ P₁ hz ψ]
  have hterm : ∀ t : ℕ,
      ∫ x, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀) ≤
        z * ∫ x, stopMass ψ t x ∂(iidSeqMeasure P₁) := fun t ↦ by
    have hint := (integrable_stopMass_mul_seqLR P₀ P₁ ψ t (g := fun _ ↦ 1) measurable_const
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).const_mul z
    refine (integral_mono (integrable_stoppingCost_term P₀ P₁ hz ψ t) hint fun x ↦ ?_).trans_eq
      (by rw [integral_const_mul, integral_prefix_mul_stopMass_seqLR hP ψ t measurable_const]; simp)
    calc kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x
        ≤ (z * seqLR P₀ P₁ t x) * stopMass ψ t x :=
          mul_le_mul_of_nonneg_right (kwCap_le_self _) (stopMass_nonneg ψ t x)
      _ = z * (1 * stopMass ψ t x * seqLR P₀ P₁ t x) := by ring
  have hsum := summable_of_le_stopMass (Q := iidSeqMeasure P₁) (ψ := ψ)
    (measurable_stopMass ψ) (stopMass_nonneg ψ) (fun _ _ ↦ le_rfl)
  have htsum := tsum_le_one_of_le_stopMass (Q := iidSeqMeasure P₁) (ψ := ψ)
    (measurable_stopMass ψ) (stopMass_nonneg ψ) (fun _ _ ↦ le_rfl)
  calc ∑' t : ℕ, ∫ x, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀)
      ≤ ∑' t : ℕ, z * ∫ x, stopMass ψ t x ∂(iidSeqMeasure P₁) :=
        (summable_stoppingCost_integral P₀ P₁ hz ψ).tsum_le_tsum hterm (hsum.mul_left z)
    _ = z * ∑' t : ℕ, ∫ x, stopMass ψ t x ∂(iidSeqMeasure P₁) := tsum_mul_left
    _ ≤ z * 1 := mul_le_mul_of_nonneg_left htsum hz
    _ = z := mul_one z

/-- Monotonicity of `stoppingCost P₀ P₁ · ψ` on `[0, ∞)`. -/
theorem monotoneOn_stoppingCost (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (ψ : StoppingPolicy X) :
    MonotoneOn (fun z ↦ stoppingCost P₀ P₁ z ψ) (Set.Ici 0) := by
  intro z₁ hz₁ z₂ hz₂ hle
  refine integral_mono (integrable_stoppingCost_sum P₀ P₁ hz₁ ψ)
    (integrable_stoppingCost_sum P₀ P₁ hz₂ ψ) fun x ↦ ?_
  exact (summable_stoppingCost_integrand P₀ P₁ hz₁ ψ x).tsum_le_tsum (fun t ↦
    mul_le_mul_of_nonneg_right (monotone_kwCap (mul_le_mul_of_nonneg_right hle
      (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg ψ t x))
    (summable_stoppingCost_integrand P₀ P₁ hz₂ ψ x)

/-- Monotonicity of `stoppingCost P₀ P₁ · ψ` on all of `ℝ`. -/
theorem monotone_stoppingCost (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (ψ : StoppingPolicy X) : Monotone (fun z ↦ stoppingCost P₀ P₁ z ψ) := by
  intro z₁ z₂ hle
  dsimp only
  have hneg : ∀ {z : ℝ}, z < 0 → stoppingCost P₀ P₁ z ψ =
      z * ∫ x, ∑' t : ℕ, seqLR P₀ P₁ t x * stopMass ψ t x ∂(iidSeqMeasure P₀) := fun {z} hz ↦ by
    rw [stoppingCost_def, ← integral_const_mul]
    congr 1; ext x; rw [← tsum_mul_left]
    exact tsum_congr fun t ↦ by
      rw [kwCap_of_le_one ((mul_nonpos_of_nonpos_of_nonneg hz.le
        (seqLR_nonneg P₀ P₁ t x)).trans zero_le_one)]; ring
  have hC : 0 ≤ ∫ x, ∑' t : ℕ, seqLR P₀ P₁ t x * stopMass ψ t x ∂(iidSeqMeasure P₀) :=
    integral_nonneg fun x ↦ tsum_nonneg fun t ↦
      mul_nonneg (seqLR_nonneg P₀ P₁ t x) (stopMass_nonneg ψ t x)
  by_cases hz₁ : 0 ≤ z₁
  · exact monotoneOn_stoppingCost P₀ P₁ ψ hz₁ (hz₁.trans hle) hle
  · have hz₁lt : z₁ < 0 := lt_of_not_ge hz₁
    by_cases hz₂ : 0 ≤ z₂
    · exact (hneg hz₁lt ▸ mul_nonpos_of_nonpos_of_nonneg hz₁lt.le hC).trans
        (stoppingCost_nonneg P₀ P₁ hz₂ ψ)
    · rw [hneg hz₁lt, hneg (lt_of_not_ge hz₂)]
      exact mul_le_mul_of_nonneg_right hle hC

/-- Concavity of `stoppingCost P₀ P₁ · ψ` on `[0, ∞)`. -/
theorem concaveOn_stoppingCost (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (ψ : StoppingPolicy X) :
    ConcaveOn ℝ (Set.Ici 0) (fun z ↦ stoppingCost P₀ P₁ z ψ) := by
  refine ⟨convex_Ici 0, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hz : 0 ≤ a * z₁ + b * z₂ := add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, stoppingCost_def, stoppingCost_def, stoppingCost_def,
    ← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((integrable_stoppingCost_sum P₀ P₁ hz₁ ψ).const_mul a)
      ((integrable_stoppingCost_sum P₀ P₁ hz₂ ψ).const_mul b)]
  refine integral_mono (((integrable_stoppingCost_sum P₀ P₁ hz₁ ψ).const_mul a).add
    ((integrable_stoppingCost_sum P₀ P₁ hz₂ ψ).const_mul b))
    (integrable_stoppingCost_sum P₀ P₁ hz ψ) fun x ↦ ?_
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_stoppingCost_integrand P₀ P₁ hz₁ ψ x).mul_left a).tsum_add
      ((summable_stoppingCost_integrand P₀ P₁ hz₂ ψ x).mul_left b)]
  refine (((summable_stoppingCost_integrand P₀ P₁ hz₁ ψ x).mul_left a).add
    ((summable_stoppingCost_integrand P₀ P₁ hz₂ ψ x).mul_left b)).tsum_le_tsum (fun t ↦ ?_)
    (summable_stoppingCost_integrand P₀ P₁ hz ψ x)
  have hconc := concaveOn_kwCap.2
    (mul_nonneg hz₁ (seqLR_nonneg P₀ P₁ t x)) (mul_nonneg hz₂ (seqLR_nonneg P₀ P₁ t x)) ha hb hab
  simp only [smul_eq_mul] at hconc
  rw [show a * (z₁ * seqLR P₀ P₁ t x) + b * (z₂ * seqLR P₀ P₁ t x) =
      (a * z₁ + b * z₂) * seqLR P₀ P₁ t x by ring] at hconc
  calc a * (kwCap (z₁ * seqLR P₀ P₁ t x) * stopMass ψ t x) +
        b * (kwCap (z₂ * seqLR P₀ P₁ t x) * stopMass ψ t x)
      = (a * kwCap (z₁ * seqLR P₀ P₁ t x) + b * kwCap (z₂ * seqLR P₀ P₁ t x)) *
          stopMass ψ t x := by ring
    _ ≤ kwCap ((a * z₁ + b * z₂) * seqLR P₀ P₁ t x) * stopMass ψ t x :=
        mul_le_mul_of_nonneg_right hconc (stopMass_nonneg ψ t x)

/-- `1`-Lipschitz continuity of `stoppingCost P₀ P₁ · ψ` on `[0, ∞)` when `P₁ ≪ P₀`. -/
theorem abs_stoppingCost_sub_stoppingCost_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (ψ : StoppingPolicy X) :
    |stoppingCost P₀ P₁ z₁ ψ - stoppingCost P₀ P₁ z₂ ψ| ≤ |z₁ - z₂| := by
  let term : ℝ → ℕ → ℝ := fun w t ↦
    ∫ x, kwCap (w * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀)
  have hs₁ : Summable (term z₁) := summable_stoppingCost_integral P₀ P₁ hz₁ ψ
  have hs₂ : Summable (term z₂) := summable_stoppingCost_integral P₀ P₁ hz₂ ψ
  have ht₁ := integrable_stoppingCost_term P₀ P₁ hz₁ ψ
  have ht₂ := integrable_stoppingCost_term P₀ P₁ hz₂ ψ
  have hsm : ∀ t, ∫ x, stopMass ψ t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) =
      ∫ x, stopMass ψ t x ∂(iidSeqMeasure P₁) := fun t ↦ by
    simpa only [one_mul] using integral_prefix_mul_stopMass_seqLR hP ψ t (g := fun _ ↦ 1)
      measurable_const
  have hterm : ∀ t : ℕ,
      |term z₁ t - term z₂ t| ≤ |z₁ - z₂| * ∫ x, stopMass ψ t x ∂(iidSeqMeasure P₁) := fun t ↦ by
    have hint_rhs := (integrable_stopMass_mul_seqLR P₀ P₁ ψ t (g := fun _ ↦ 1) measurable_const
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).const_mul |z₁ - z₂|
    dsimp only [term]
    rw [← integral_sub (ht₁ t) (ht₂ t)]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono ((ht₁ t).sub (ht₂ t)).abs hint_rhs fun x ↦ ?_).trans_eq ?_)
    · calc |kwCap (z₁ * seqLR P₀ P₁ t x) * stopMass ψ t x -
              kwCap (z₂ * seqLR P₀ P₁ t x) * stopMass ψ t x|
          = |kwCap (z₁ * seqLR P₀ P₁ t x) - kwCap (z₂ * seqLR P₀ P₁ t x)| * stopMass ψ t x := by
            rw [← sub_mul, abs_mul, abs_of_nonneg (stopMass_nonneg ψ t x)]
        _ ≤ |z₁ * seqLR P₀ P₁ t x - z₂ * seqLR P₀ P₁ t x| * stopMass ψ t x :=
            mul_le_mul_of_nonneg_right (abs_kwCap_sub_kwCap_le _ _) (stopMass_nonneg ψ t x)
        _ = |z₁ - z₂| * (1 * stopMass ψ t x * seqLR P₀ P₁ t x) := by
            rw [← sub_mul, abs_mul, abs_of_nonneg (seqLR_nonneg P₀ P₁ t x)]; ring
    · simp_rw [one_mul, integral_const_mul, hsm t]
  have hsum := summable_of_le_stopMass (Q := iidSeqMeasure P₁) (ψ := ψ)
    (measurable_stopMass ψ) (stopMass_nonneg ψ) (fun _ _ ↦ le_rfl)
  have htsum := tsum_le_one_of_le_stopMass (Q := iidSeqMeasure P₁) (ψ := ψ)
    (measurable_stopMass ψ) (stopMass_nonneg ψ) (fun _ _ ↦ le_rfl)
  have habs_summ : Summable (fun t : ℕ ↦ |term z₁ t - term z₂ t|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm (hsum.mul_left |z₁ - z₂|)
  rw [stoppingCost_eq_tsum_integral P₀ P₁ hz₁ ψ, stoppingCost_eq_tsum_integral P₀ P₁ hz₂ ψ,
    ← hs₁.tsum_sub hs₂]
  calc |∑' t : ℕ, (term z₁ t - term z₂ t)|
      ≤ ∑' t : ℕ, |term z₁ t - term z₂ t| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun t ↦ term z₁ t - term z₂ t)
            (by simpa only [Real.norm_eq_abs] using habs_summ)
    _ ≤ ∑' t : ℕ, |z₁ - z₂| * ∫ x, stopMass ψ t x ∂(iidSeqMeasure P₁) :=
        habs_summ.tsum_le_tsum hterm (hsum.mul_left |z₁ - z₂|)
    _ = |z₁ - z₂| * ∑' t : ℕ, ∫ x, stopMass ψ t x ∂(iidSeqMeasure P₁) := tsum_mul_left
    _ ≤ |z₁ - z₂| * 1 := mul_le_mul_of_nonneg_left htsum (abs_nonneg _)
    _ = |z₁ - z₂| := mul_one _

/-- Convexity-in-policy identity: `stoppingCost` is affine under `mixStoppingPolicy`. -/
theorem stoppingCost_mixStoppingPolicy (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    stoppingCost P₀ P₁ z (mixStoppingPolicy ψ₁ ψ₂ γ hγ) =
      γ * stoppingCost P₀ P₁ z ψ₁ + (1 - γ) * stoppingCost P₀ P₁ z ψ₂ := by
  rw [stoppingCost_eq_tsum_integral P₀ P₁ hz, stoppingCost_eq_tsum_integral P₀ P₁ hz,
    stoppingCost_eq_tsum_integral P₀ P₁ hz]
  exact tsum_integral_mix ψ₁ ψ₂ γ hγ
    (fun t ↦ measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t)))
    (fun t x ↦ ⟨kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t x)), kwCap_le_one _⟩)

/-- One-step disintegration of `stoppingCost` into immediate stopping `kwCap z` and expected
shifted continuation cost. -/
theorem stoppingCost_eq_one_step (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) :
    stoppingCost P₀ P₁ z ψ =
      ψ.prob 0 Fin.elim0 * kwCap z +
        (1 - ψ.prob 0 Fin.elim0) *
          ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀) ∂P₀ := by
  let F : StoppingPolicy X → ℝ → (ℕ → X) → ℝ := fun φ w x ↦
    ∑' t : ℕ, kwCap (w * seqLR P₀ P₁ t x) * stopMass φ t x
  have hcons : ∀ x₀ x, F ψ z (consSeq x₀ x) = ψ.prob 0 Fin.elim0 * kwCap z +
      (1 - ψ.prob 0 Fin.elim0) * F (shiftStoppingPolicy ψ x₀) (z * stepLR P₀ P₁ x₀) x := by
    intro x₀ x; dsimp only [F]
    rw [(summable_stoppingCost_integrand P₀ P₁ hz ψ (consSeq x₀ x)).tsum_eq_zero_add]
    have h0 : kwCap (z * seqLR P₀ P₁ 0 (consSeq x₀ x)) * stopMass ψ 0 (consSeq x₀ x) =
        ψ.prob 0 Fin.elim0 * kwCap z := by
      rw [seqLR_zero, mul_one, stopMass_zero, seqPrefix_zero_eq, mul_comm]
    have hsucc : (∑' t : ℕ, kwCap (z * seqLR P₀ P₁ (t + 1) (consSeq x₀ x)) *
          stopMass ψ (t + 1) (consSeq x₀ x)) = (1 - ψ.prob 0 Fin.elim0) *
        ∑' t : ℕ, kwCap (z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t x) *
          stopMass (shiftStoppingPolicy ψ x₀) t x := by
      rw [← tsum_mul_left]; refine tsum_congr fun t ↦ ?_
      rw [seqLR_succ_consSeq, stopMass_succ_eq_mul_shift, seqPrefix_zero_eq, consSeq_zero,
        tailSeq_consSeq]; simp_rw [mul_assoc]; ring
    rw [h0, hsucc]
  have hinner : ∀ x₀ : X, ∫ x, F ψ z (consSeq x₀ x) ∂(iidSeqMeasure P₀) =
      ψ.prob 0 Fin.elim0 * kwCap z + (1 - ψ.prob 0 Fin.elim0) *
        stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀) := fun x₀ ↦ by
    have hshift := integrable_stoppingCost_sum P₀ P₁
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (shiftStoppingPolicy ψ x₀)
    rw [show (fun x ↦ F ψ z (consSeq x₀ x)) = fun x ↦ ψ.prob 0 Fin.elim0 * kwCap z +
        (1 - ψ.prob 0 Fin.elim0) * F (shiftStoppingPolicy ψ x₀) (z * stepLR P₀ P₁ x₀) x from
        funext (hcons x₀),
      integral_add (integrable_const _) (hshift.const_mul _), integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul, ← stoppingCost_def]
  rw [stoppingCost_def, integral_iidSeqMeasure_cons P₀ (integrable_stoppingCost_sum P₀ P₁ hz ψ),
    show (fun x₀ ↦ ∫ x, F ψ z (consSeq x₀ x) ∂(iidSeqMeasure P₀)) = fun x₀ ↦
      ψ.prob 0 Fin.elim0 * kwCap z + (1 - ψ.prob 0 Fin.elim0) *
        stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀) from funext hinner]
  by_cases h1 : ψ.prob 0 Fin.elim0 = 1
  · simp [h1]
  · have hpos : 1 - ψ.prob 0 Fin.elim0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hG_int : Integrable (fun p : X × (ℕ → X) ↦ F ψ z (consSeq p.1 p.2))
        (P₀.prod (iidSeqMeasure P₀)) :=
      Integrable.of_mem_Icc 0 1 ((Measurable.tsum (measurable_stoppingCost_term P₀ P₁ z ψ)).comp
        measurable_consSeq_uncurry).aemeasurable (Eventually.of_forall fun p ↦
        ⟨tsum_nonneg fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ t _)))
          (stopMass_nonneg ψ t _),
        ((summable_stoppingCost_integrand P₀ P₁ hz ψ _).tsum_le_tsum
          (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t _) (kwCap_le_one _))
          (summable_stopMass ψ _)).trans (tsum_stopMass_le_one ψ _)⟩)
    have hH_int : Integrable (fun x₀ : X ↦
        stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀)) P₀ := by
      rw [show (fun x₀ : X ↦ stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀)) =
          fun x₀ ↦ ((∫ x, F ψ z (consSeq x₀ x) ∂(iidSeqMeasure P₀)) -
            ψ.prob 0 Fin.elim0 * kwCap z) / (1 - ψ.prob 0 Fin.elim0) by
        ext x₀; rw [hinner x₀]; field_simp [hpos]; ring]
      exact (hG_int.integral_prod_left.sub (integrable_const _)).div_const _
    rw [integral_add (integrable_const _) (hH_int.const_mul _),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul]

/-- Horizon-truncation error bound for `stoppingCost` on `feasibleStoppingPolicies X c`. -/
theorem stoppingCost_truncateStoppingPolicy_sub_le (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) {ψ : StoppingPolicy X}
    (hψ : ψ ∈ feasibleStoppingPolicies X c) {K : ℕ} (hK : 1 ≤ K) :
    |stoppingCost P₀ P₁ z (truncateStoppingPolicy ψ K) - stoppingCost P₀ P₁ z ψ| ≤
      c / (K : ℝ) := by
  let ψK := truncateStoppingPolicy ψ K
  have hdiff := (integrable_stoppingCost_sum P₀ P₁ hz ψK).sub
    (integrable_stoppingCost_sum P₀ P₁ hz ψ)
  have hpt : ∀ x : ℕ → X,
      |∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψK t x -
          ∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x| ≤ c / (K : ℝ) := fun x ↦ by
    let fK : ℕ → ℝ := fun t ↦ kwCap (z * seqLR P₀ P₁ t x) * stopMass ψK t x
    let f : ℕ → ℝ := fun t ↦ kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x
    have hfK_sum := summable_stoppingCost_integrand P₀ P₁ hz ψK x
    have hf_sum := summable_stoppingCost_integrand P₀ P₁ hz ψ x
    rw [← hfK_sum.sum_add_tsum_nat_add K, ← hf_sum.sum_add_tsum_nat_add K]
    have hhead : ∑ t ∈ Finset.range K, fK t = ∑ t ∈ Finset.range K, f t :=
      Finset.sum_congr rfl fun t ht ↦ by
        simp [fK, f, ψK, stopMass_truncateStoppingPolicy, Finset.mem_range.mp ht]
    have htailK_eq : ∑' m : ℕ, fK (m + K) =
        kwCap (z * seqLR P₀ P₁ K x) * survivalProb ψ K x := by
      rw [tsum_eq_single 0]
      · simp [fK, ψK, stopMass_truncateStoppingPolicy]
      · intro m hm
        have hlt : ¬ m + K < K := by omega
        simp [fK, ψK, stopMass_truncateStoppingPolicy, hlt, hm]
    have htailK_nonneg : 0 ≤ ∑' m : ℕ, fK (m + K) := htailK_eq ▸
      mul_nonneg (kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ K x)))
        (survivalProb_nonneg ψ K x)
    have htailK_le : ∑' m : ℕ, fK (m + K) ≤ survivalProb ψ K x := htailK_eq ▸
      mul_le_of_le_one_left (survivalProb_nonneg ψ K x) (kwCap_le_one _)
    have htail_nonneg : 0 ≤ ∑' m : ℕ, f (m + K) :=
      tsum_nonneg fun m ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ _ x)))
        (stopMass_nonneg ψ _ x)
    have htail_sum_sm : ∑' m : ℕ, stopMass ψ (m + K) x = survivalProb ψ K x := by
      have h1 := tsum_stopMass_eq_one_of_mem_feasibleStoppingPolicies hψ x
      rw [← (summable_stopMass ψ x).sum_add_tsum_nat_add K, sum_stopMass_range] at h1; linarith
    have htail_le : ∑' m : ℕ, f (m + K) ≤ survivalProb ψ K x :=
      (((summable_nat_add_iff K).mpr hf_sum).tsum_le_tsum
        (fun m ↦ mul_le_of_le_one_left (stopMass_nonneg ψ _ x) (kwCap_le_one _))
        ((summable_nat_add_iff K).mpr (summable_stopMass ψ x))).trans_eq htail_sum_sm
    have hS_le : survivalProb ψ K x ≤ c / (K : ℝ) :=
      survivalProb_le_div_of_condExpectedSampleSize_le hc hK
        (mem_feasibleStoppingPolicies_iff.mp hψ x)
    rw [hhead, add_sub_add_left_eq_sub, abs_le]; constructor <;> linarith
  rw [stoppingCost_def, stoppingCost_def, ← integral_sub (integrable_stoppingCost_sum P₀ P₁ hz ψK)
    (integrable_stoppingCost_sum P₀ P₁ hz ψ)]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hdiff.abs (integrable_const _) hpt).trans_eq (by simp))

/-- Every policy in `feasibleStoppingPolicies X 0` stops immediately at `t = 0` and has cost
`kwCap z`. -/
theorem stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] (z : ℝ) {ψ : StoppingPolicy X}
    (hψ : ψ ∈ feasibleStoppingPolicies X 0) : stoppingCost P₀ P₁ z ψ = kwCap z := by
  have hS : ∀ (x : ℕ → X) (t : ℕ), survivalProb ψ (t + 1) x = 0 := fun x t ↦ by
    have hle := mem_feasibleStoppingPolicies_iff.mp hψ x
    rw [ENNReal.ofReal_zero, le_zero_iff, condExpectedSampleSize_def, tsum_eq_zero_iff] at hle
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hle t)) (survivalProb_nonneg ψ (t + 1) x)
  rw [stoppingCost_def]
  have hpt : ∀ x : ℕ → X,
      ∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x = kwCap z := fun x ↦ by
    have h1 : survivalProb ψ 1 x = 0 := hS x 0
    rw [survivalProb_succ, survivalProb_zero, one_mul, sub_eq_zero] at h1
    rw [tsum_eq_single 0]
    · rw [seqLR_zero, mul_one, stopMass_zero, ← h1, mul_one]
    · intro t ht
      cases t with
      | zero => exact absurd rfl ht
      | succ n => simp [stopMass_def, hS x n]
  simp_rw [hpt, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

end ErrorAndStoppingCost

/-! ### 4. Inner Likelihood-Ratio Decision Reduction (Theorem 3.2) and Minimal Cost -/

section Theorem32AndMinimalCost

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise likelihood-ratio optimality condition `\eqref{eq:delta_opt}` for a decision policy
`δ` at cost weight `z`. -/
def IsOptimalLRDecisionPolicy (P₀ P₁ : Measure X) (z : ℝ) (δ : DecisionPolicy X) : Prop :=
  ∀ (t : ℕ) (u : Fin t → X),
    (z * prefixLR P₀ P₁ t u < 1 → δ.decide t u = 0) ∧
      (1 < z * prefixLR P₀ P₁ t u → δ.decide t u = 1)

/-- Definitional unfolding of `IsOptimalLRDecisionPolicy`. -/
theorem isOptimalLRDecisionPolicy_def (P₀ P₁ : Measure X) (z : ℝ) (δ : DecisionPolicy X) :
    IsOptimalLRDecisionPolicy P₀ P₁ z δ ↔
      ∀ (t : ℕ) (u : Fin t → X),
        (z * prefixLR P₀ P₁ t u < 1 → δ.decide t u = 0) ∧
          (1 < z * prefixLR P₀ P₁ t u → δ.decide t u = 1) := Iff.rfl

@[simp, grind =]
theorem isOptimalLRDecisionPolicy_iff (P₀ P₁ : Measure X) (z : ℝ) (δ : DecisionPolicy X) :
    IsOptimalLRDecisionPolicy P₀ P₁ z δ ↔
      ∀ (t : ℕ) (u : Fin t → X),
        (z * prefixLR P₀ P₁ t u < 1 → δ.decide t u = 0) ∧
          (1 < z * prefixLR P₀ P₁ t u → δ.decide t u = 1) := Iff.rfl

/-- Canonical likelihood-ratio decision policy `\delta^*` from `\eqref{eq:delta_opt}`. -/
noncomputable def optLRDecisionPolicy (P₀ P₁ : Measure X) (z : ℝ) : DecisionPolicy X where
  decide t u := if 1 ≤ z * prefixLR P₀ P₁ t u then 1 else 0
  measurable_decide t :=
    Measurable.ite (measurableSet_le measurable_const (measurable_const.mul
      (measurable_prefixLR P₀ P₁ t))) measurable_const measurable_const
  decide_mem_Icc t u := by split_ifs <;> simp

@[simp, grind =]
theorem optLRDecisionPolicy_decide (P₀ P₁ : Measure X) (z : ℝ) (t : ℕ) (u : Fin t → X) :
    (optLRDecisionPolicy P₀ P₁ z).decide t u =
      if 1 ≤ z * prefixLR P₀ P₁ t u then 1 else 0 := by rfl

/-- `optLRDecisionPolicy P₀ P₁ z` satisfies `IsOptimalLRDecisionPolicy P₀ P₁ z`. -/
theorem optLRDecisionPolicy_isOptimalLRDecisionPolicy (P₀ P₁ : Measure X) (z : ℝ) :
    IsOptimalLRDecisionPolicy P₀ P₁ z (optLRDecisionPolicy P₀ P₁ z) := fun t u ↦ by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [optLRDecisionPolicy_decide, ite_eq_right_iff]; exact fun h' ↦ absurd h' (not_le.mpr h)
  · rw [optLRDecisionPolicy_decide, ite_eq_left_iff]; exact fun h' ↦ absurd h.le h'

private lemma kwCap_le_decide_add (d a : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    kwCap a ≤ d + (1 - d) * a := by
  calc kwCap a = d * kwCap a + (1 - d) * kwCap a := by ring
    _ ≤ d * 1 + (1 - d) * a :=
        add_le_add (mul_le_mul_of_nonneg_left (kwCap_le_one a) hd.1)
          (mul_le_mul_of_nonneg_left (kwCap_le_self a) (sub_nonneg.mpr hd.2))
    _ = d + (1 - d) * a := by ring

private lemma decide_add_eq_kwCap_iff (d a : ℝ) :
    d + (1 - d) * a = kwCap a ↔ (a < 1 → d = 0) ∧ (1 < a → d = 1) := by
  constructor
  · intro heq; refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · rw [kwCap_of_le_one ha.le] at heq
      exact (mul_eq_zero.mp (by linarith : d * (1 - a) = 0)).resolve_right (sub_ne_zero.mpr ha.ne')
    · rw [kwCap_of_one_le ha.le] at heq
      linarith [(mul_eq_zero.mp (by linarith : (1 - d) * (a - 1) = 0)).resolve_right
        (sub_ne_zero.mpr ha.ne')]
  · rintro ⟨hlt, hgt⟩; rcases lt_trichotomy a 1 with ha | rfl | ha
    · rw [hlt ha, kwCap_of_le_one ha.le]; ring
    · rw [kwCap_one]; ring
    · rw [hgt ha, kwCap_of_one_le ha.le]; ring

private lemma weightedError_eq_tsum_integral {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z : ℝ) (ψ : StoppingPolicy X)
    (δ : DecisionPolicy X) :
    (∀ t : ℕ, Integrable (fun x ↦
        (δ.decide t (seqPrefix t x) + (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) *
          stopMass ψ t x) (iidSeqMeasure P₀)) ∧
      Summable (fun t : ℕ ↦ ∫ x,
        (δ.decide t (seqPrefix t x) + (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) *
          stopMass ψ t x ∂(iidSeqMeasure P₀)) ∧
      weightedError P₀ P₁ z ψ δ = ∑' t : ℕ, ∫ x,
        (δ.decide t (seqPrefix t x) + (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) *
          stopMass ψ t x ∂(iidSeqMeasure P₀) := by
  have hint₁ : ∀ t : ℕ,
      Integrable (fun x ↦ δ.decide t (seqPrefix t x) * stopMass ψ t x) (iidSeqMeasure P₀) :=
    fun t ↦ integrable_of_le_stopMass ((δ.measurable_decide_seq t).mul (measurable_stopMass ψ t))
      (fun x ↦ mul_nonneg (δ.decide_nonneg t _) (stopMass_nonneg ψ t x)) t
      (fun x ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (δ.decide_le_one t _))
  have hint₂ : ∀ t : ℕ, Integrable (fun x ↦
      z * ((1 - δ.decide t (seqPrefix t x)) * stopMass ψ t x * seqLR P₀ P₁ t x))
      (iidSeqMeasure P₀) := fun t ↦
    (integrable_stopMass_mul_seqLR P₀ P₁ ψ t (g := fun x ↦ 1 - δ.decide t (seqPrefix t x))
      (measurable_const.sub (δ.measurable_decide_seq t))
      (fun _ ↦ ⟨δ.one_sub_decide_nonneg t _, δ.one_sub_decide_le_one t _⟩)).const_mul z
  have hint : ∀ t : ℕ, Integrable (fun x ↦
      (δ.decide t (seqPrefix t x) + (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) *
        stopMass ψ t x) (iidSeqMeasure P₀) := fun t ↦ by
    rw [show (fun x ↦ (δ.decide t (seqPrefix t x) +
          (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) * stopMass ψ t x) =
        fun x ↦ δ.decide t (seqPrefix t x) * stopMass ψ t x +
          z * ((1 - δ.decide t (seqPrefix t x)) * stopMass ψ t x * seqLR P₀ P₁ t x) by ext x; ring]
    exact (hint₁ t).add (hint₂ t)
  have hterm : ∀ t : ℕ,
      ∫ x, δ.decide t (seqPrefix t x) * stopMass ψ t x ∂(iidSeqMeasure P₀) +
          z * ∫ x, (1 - δ.decide t (seqPrefix t x)) * stopMass ψ t x ∂(iidSeqMeasure P₁) =
        ∫ x, (δ.decide t (seqPrefix t x) +
            (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) *
          stopMass ψ t x ∂(iidSeqMeasure P₀) := fun t ↦ by
    rw [← integral_prefix_mul_stopMass_seqLR hP ψ t (g := fun u ↦ 1 - δ.decide t u)
        (measurable_const.sub (δ.measurable_decide t)),
      ← integral_const_mul z, ← integral_add (hint₁ t) (hint₂ t)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  refine ⟨hint, ?_, ?_⟩
  · simpa only [← hterm] using
      (summable_typeIError P₀ ψ δ).add ((summable_typeIIError P₁ ψ δ).mul_left z)
  · rw [weightedError_def, typeIError_def, typeIIError_def, ← tsum_mul_left,
      ← (summable_typeIError P₀ ψ δ).tsum_add ((summable_typeIIError P₁ ψ δ).mul_left z)]
    exact tsum_congr hterm

/-- Theorem 3.2 lower bound: `stoppingCost P₀ P₁ z ψ ≤ weightedError P₀ P₁ z ψ δ` for every `δ`. -/
theorem stoppingCost_le_weightedError {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X)
    (δ : DecisionPolicy X) : stoppingCost P₀ P₁ z ψ ≤ weightedError P₀ P₁ z ψ δ := by
  obtain ⟨hint, hsumm, hwe⟩ := weightedError_eq_tsum_integral hP z ψ δ
  rw [stoppingCost_eq_tsum_integral P₀ P₁ hz ψ, hwe]
  refine (summable_stoppingCost_integral P₀ P₁ hz ψ).tsum_le_tsum (fun t ↦
    integral_mono (integrable_stoppingCost_term P₀ P₁ hz ψ t) (hint t) fun x ↦
      mul_le_mul_of_nonneg_right (kwCap_le_decide_add _ _ (δ.decide_mem_Icc t (seqPrefix t x)))
        (stopMass_nonneg ψ t x)) hsumm

/-- Any decision policy satisfying `IsOptimalLRDecisionPolicy P₀ P₁ z` attains `stoppingCost`. -/
theorem weightedError_eq_stoppingCost_of_isOptimalLRDecisionPolicy {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (ψ : StoppingPolicy X) {δ : DecisionPolicy X} (hδ : IsOptimalLRDecisionPolicy P₀ P₁ z δ) :
    weightedError P₀ P₁ z ψ δ = stoppingCost P₀ P₁ z ψ := by
  obtain ⟨_, _, hwe⟩ := weightedError_eq_tsum_integral hP z ψ δ
  rw [hwe, stoppingCost_eq_tsum_integral P₀ P₁ hz ψ]
  refine tsum_congr fun t ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [(decide_add_eq_kwCap_iff (δ.decide t (seqPrefix t x)) (z * seqLR P₀ P₁ t x)).mpr
    (by simpa only [seqLR_apply] using hδ t (seqPrefix t x))]

/-- Theorem 3.2 optimality: `optLRDecisionPolicy P₀ P₁ z` minimizes `weightedError`. -/
theorem isMinOn_weightedError_optLRDecisionPolicy {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X) :
    IsMinOn (fun δ : DecisionPolicy X ↦ weightedError P₀ P₁ z ψ δ) Set.univ
      (optLRDecisionPolicy P₀ P₁ z) := fun δ _ ↦ by
  dsimp only
  rw [weightedError_eq_stoppingCost_of_isOptimalLRDecisionPolicy hP hz ψ
    (optLRDecisionPolicy_isOptimalLRDecisionPolicy P₀ P₁ z)]
  exact stoppingCost_le_weightedError hP hz ψ δ

/-- Theorem 3.2 characterization: `weightedError P₀ P₁ z ψ δ = stoppingCost P₀ P₁ z ψ` iff
`δ` satisfies `\eqref{eq:delta_opt}` almost surely wherever `0 < stopMass ψ t x`. -/
theorem weightedError_eq_stoppingCost_iff {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (ψ : StoppingPolicy X)
    (δ : DecisionPolicy X) :
    weightedError P₀ P₁ z ψ δ = stoppingCost P₀ P₁ z ψ ↔
      ∀ t : ℕ, ∀ᵐ x ∂(iidSeqMeasure P₀), 0 < stopMass ψ t x →
        (z * seqLR P₀ P₁ t x < 1 → δ.decide t (seqPrefix t x) = 0) ∧
          (1 < z * seqLR P₀ P₁ t x → δ.decide t (seqPrefix t x) = 1) := by
  obtain ⟨hint, hsumm, hwe⟩ := weightedError_eq_tsum_integral hP z ψ δ
  have hs := summable_stoppingCost_integral P₀ P₁ hz ψ
  have ht := integrable_stoppingCost_term P₀ P₁ hz ψ
  let diff : ℕ → (ℕ → X) → ℝ := fun t x ↦
    ((δ.decide t (seqPrefix t x) + (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) -
      kwCap (z * seqLR P₀ P₁ t x)) * stopMass ψ t x
  have hdiff_eq : ∀ t, diff t = fun x ↦
      (δ.decide t (seqPrefix t x) + (1 - δ.decide t (seqPrefix t x)) * (z * seqLR P₀ P₁ t x)) *
        stopMass ψ t x - kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x := fun t ↦ by
    ext x; dsimp only [diff]; ring
  have hdiff_nonneg : ∀ t x, 0 ≤ diff t x := fun t x ↦
    mul_nonneg (sub_nonneg.mpr (kwCap_le_decide_add _ _ (δ.decide_mem_Icc t (seqPrefix t x))))
      (stopMass_nonneg ψ t x)
  have hdiff_int : ∀ t, Integrable (diff t) (iidSeqMeasure P₀) :=
    fun t ↦ by rw [hdiff_eq t]; exact (hint t).sub (ht t)
  have hdiff_summ : Summable (fun t : ℕ ↦ ∫ x, diff t x ∂(iidSeqMeasure P₀)) := by
    simp_rw [hdiff_eq, fun t ↦ integral_sub (hint t) (ht t)]; exact hsumm.sub hs
  have hsub_eq : weightedError P₀ P₁ z ψ δ - stoppingCost P₀ P₁ z ψ =
      ∑' t : ℕ, ∫ x, diff t x ∂(iidSeqMeasure P₀) := by
    rw [hwe, stoppingCost_eq_tsum_integral P₀ P₁ hz ψ, ← hsumm.tsum_sub hs]
    exact tsum_congr fun t ↦ by rw [hdiff_eq t, integral_sub (hint t) (ht t)]
  have hzero : (∑' t : ℕ, ∫ x, diff t x ∂(iidSeqMeasure P₀)) = 0 ↔
      ∀ t : ℕ, ∫ x, diff t x ∂(iidSeqMeasure P₀) = 0 :=
    ⟨fun h t ↦ le_antisymm (h ▸ hdiff_summ.le_tsum t fun s _ ↦ integral_nonneg (hdiff_nonneg s))
      (integral_nonneg (hdiff_nonneg t)), fun h ↦ by simp [h]⟩
  rw [← sub_eq_zero, hsub_eq, hzero]
  refine forall_congr' fun t ↦ ?_
  rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (hdiff_nonneg t)) (hdiff_int t)]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [diff]
  simp only [Pi.zero_apply]
  rw [mul_eq_zero, sub_eq_zero, decide_add_eq_kwCap_iff]
  exact ⟨by rintro (h | h) hpos; exacts [h, by linarith],
    fun h ↦ if hpos : 0 < stopMass ψ t x then Or.inl (h hpos)
      else Or.inr (le_antisymm (not_lt.mp hpos) (stopMass_nonneg ψ t x))⟩

/-- Optimal nonparametric Kiefer–Weiss cost
`\rho(z, c) = \inf_{\psi \in \mathcal{I}_c^\infty} (\alpha(\psi) + z \beta(\psi))`. -/
noncomputable def minimalStoppingCost (P₀ P₁ : Measure X) (z c : ℝ) : ℝ :=
  sInf ((fun ψ ↦ stoppingCost P₀ P₁ z ψ) '' feasibleStoppingPolicies X c)

/-- Definitional unfolding of `minimalStoppingCost`. -/
theorem minimalStoppingCost_def (P₀ P₁ : Measure X) (z c : ℝ) :
    minimalStoppingCost P₀ P₁ z c =
      sInf ((fun ψ ↦ stoppingCost P₀ P₁ z ψ) '' feasibleStoppingPolicies X c) := by rfl

private lemma feasibleStoppingPolicies_nonempty_all (c : ℝ) :
    (feasibleStoppingPolicies X c).Nonempty :=
  ⟨fixedSampleStoppingPolicy X 0, by rw [mem_feasibleStoppingPolicies_iff]; intro x; simp⟩

private lemma bddBelow_stoppingCost_image (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    BddBelow ((fun ψ ↦ stoppingCost P₀ P₁ z ψ) '' feasibleStoppingPolicies X c) :=
  ⟨0, fun _ ⟨ψ, _, hψ⟩ ↦ hψ ▸ stoppingCost_nonneg P₀ P₁ hz ψ⟩

/-- Nonnegativity `0 ≤ minimalStoppingCost P₀ P₁ z c` for `0 ≤ z`. -/
theorem minimalStoppingCost_nonneg (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    0 ≤ minimalStoppingCost P₀ P₁ z c :=
  Real.sInf_nonneg fun _ ⟨ψ, _, hψ⟩ ↦ hψ ▸ stoppingCost_nonneg P₀ P₁ hz ψ

/-- `minimalStoppingCost` is bounded above by `stoppingCost` of any feasible stopping policy. -/
theorem minimalStoppingCost_le_stoppingCost (P₀ P₁ : Measure X) {z c : ℝ} (hz : 0 ≤ z)
    {ψ : StoppingPolicy X} (hψ : ψ ∈ feasibleStoppingPolicies X c) :
    minimalStoppingCost P₀ P₁ z c ≤ stoppingCost P₀ P₁ z ψ :=
  csInf_le (bddBelow_stoppingCost_image P₀ P₁ hz c) ⟨ψ, hψ, rfl⟩

/-- Upper bound `minimalStoppingCost P₀ P₁ z c ≤ 1` for `0 ≤ z`. -/
theorem minimalStoppingCost_le_one (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (c : ℝ) : minimalStoppingCost P₀ P₁ z c ≤ 1 :=
  let ⟨_, hψ⟩ := feasibleStoppingPolicies_nonempty_all (X := X) c
  (minimalStoppingCost_le_stoppingCost P₀ P₁ hz hψ).trans (stoppingCost_le_one P₀ P₁ hz _)

/-- Under `P₁ ≪ P₀` and `0 ≤ z`, `minimalStoppingCost P₀ P₁ z c ≤ kwCap z`. -/
theorem minimalStoppingCost_le_kwCap {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    minimalStoppingCost P₀ P₁ z c ≤ kwCap z :=
  let ⟨_, hψ⟩ := feasibleStoppingPolicies_nonempty_all (X := X) c
  (minimalStoppingCost_le_stoppingCost P₀ P₁ hz hψ).trans (stoppingCost_le_kwCap hP hz _)

/-- Boundary condition `\rho(z, 0) = g(z)` for `z : ℝ`. -/
theorem minimalStoppingCost_zero_right (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (z : ℝ) : minimalStoppingCost P₀ P₁ z 0 = kwCap z := by
  rw [minimalStoppingCost_def]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ((feasibleStoppingPolicies_nonempty_all (X := X) 0).image _)
    (fun _ ⟨ψ, hψ, h⟩ ↦ h ▸ (stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero
      P₀ P₁ z hψ).ge) fun w hw ↦ ?_
  obtain ⟨ψ, hψ⟩ := feasibleStoppingPolicies_nonempty_all (X := X) 0
  exact ⟨stoppingCost P₀ P₁ z ψ, ⟨ψ, hψ, rfl⟩,
    (stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ z hψ).symm ▸ hw⟩

/-- Monotonicity of `minimalStoppingCost P₀ P₁ · c` on `[0, ∞)`. -/
theorem monotoneOn_minimalStoppingCost_z (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] (c : ℝ) :
    MonotoneOn (fun z ↦ minimalStoppingCost P₀ P₁ z c) (Set.Ici 0) := by
  intro z₁ hz₁ z₂ hz₂ hle
  dsimp only; nth_rw 2 [minimalStoppingCost_def]
  refine le_csInf ((feasibleStoppingPolicies_nonempty_all (X := X) c).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact (minimalStoppingCost_le_stoppingCost P₀ P₁ hz₁ hψ).trans
    (monotoneOn_stoppingCost P₀ P₁ ψ hz₁ hz₂ hle)

/-- Antitonicity of `minimalStoppingCost P₀ P₁ z ·` in the budget `c`. -/
theorem antitone_minimalStoppingCost_c (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z) :
    Antitone (fun c ↦ minimalStoppingCost P₀ P₁ z c) := fun c₁ c₂ hc ↦ by
  dsimp only; rw [minimalStoppingCost_def, minimalStoppingCost_def]
  exact csInf_le_csInf (bddBelow_stoppingCost_image P₀ P₁ hz c₂)
    ((feasibleStoppingPolicies_nonempty_all (X := X) c₁).image _)
    (Set.image_mono (feasibleStoppingPolicies_mono hc))

/-- Concavity of `minimalStoppingCost P₀ P₁ · c` on `[0, ∞)`. -/
theorem concaveOn_minimalStoppingCost_z (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] (c : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun z ↦ minimalStoppingCost P₀ P₁ z c) := by
  refine ⟨convex_Ici 0, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  dsimp only; simp only [smul_eq_mul]; nth_rw 3 [minimalStoppingCost_def]
  refine le_csInf ((feasibleStoppingPolicies_nonempty_all (X := X) c).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  have hconc := (concaveOn_stoppingCost P₀ P₁ ψ).2 hz₁ hz₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  calc a * minimalStoppingCost P₀ P₁ z₁ c + b * minimalStoppingCost P₀ P₁ z₂ c
      ≤ a * stoppingCost P₀ P₁ z₁ ψ + b * stoppingCost P₀ P₁ z₂ ψ :=
        add_le_add (mul_le_mul_of_nonneg_left (minimalStoppingCost_le_stoppingCost P₀ P₁ hz₁ hψ) ha)
          (mul_le_mul_of_nonneg_left (minimalStoppingCost_le_stoppingCost P₀ P₁ hz₂ hψ) hb)
    _ ≤ stoppingCost P₀ P₁ (a * z₁ + b * z₂) ψ := hconc

/-- `1`-Lipschitz continuity of `minimalStoppingCost P₀ P₁ · c` on `[0, ∞)` when `P₁ ≪ P₀`. -/
theorem abs_minimalStoppingCost_sub_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (c : ℝ) :
    |minimalStoppingCost P₀ P₁ z₁ c - minimalStoppingCost P₀ P₁ z₂ c| ≤ |z₁ - z₂| := by
  have hhalf : ∀ {w₁ w₂ : ℝ}, 0 ≤ w₁ → 0 ≤ w₂ →
      minimalStoppingCost P₀ P₁ w₁ c - minimalStoppingCost P₀ P₁ w₂ c ≤ |w₁ - w₂| := by
    intro w₁ w₂ hw₁ hw₂
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    nth_rw 2 [minimalStoppingCost_def]
    refine le_csInf ((feasibleStoppingPolicies_nonempty_all (X := X) c).image
      (fun ψ ↦ stoppingCost P₀ P₁ w₂ ψ)) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have hle := (le_abs_self _).trans (abs_stoppingCost_sub_stoppingCost_le hP hw₁ hw₂ ψ)
    linarith [minimalStoppingCost_le_stoppingCost P₀ P₁ hw₁ hψ]
  exact abs_le.mpr ⟨by linarith [hhalf hz₂ hz₁, abs_sub_comm z₂ z₁], hhalf hz₁ hz₂⟩

/-- Convexity of `minimalStoppingCost P₀ P₁ z ·` on `[0, ∞)`. -/
theorem convexOn_minimalStoppingCost_c (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) :
    ConvexOn ℝ (Set.Ici 0) (fun c ↦ minimalStoppingCost P₀ P₁ z c) := by
  refine ⟨convex_Ici 0, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    simp [hb1]
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    simp [ha1]
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hb_eq : 1 - a = b := by linarith
  have hpair : ∀ ψ₁ ∈ feasibleStoppingPolicies X c₁, ∀ ψ₂ ∈ feasibleStoppingPolicies X c₂,
      minimalStoppingCost P₀ P₁ z (a * c₁ + b * c₂) ≤
        a * stoppingCost P₀ P₁ z ψ₁ + b * stoppingCost P₀ P₁ z ψ₂ := fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ by
    have hmix_mem : mixStoppingPolicy ψ₁ ψ₂ a ha_mem ∈
        feasibleStoppingPolicies X (a * c₁ + b * c₂) := by
      simpa [hb_eq] using mixStoppingPolicy_mem_feasibleStoppingPolicies hc₁ hc₂ hψ₁ hψ₂ a ha_mem
    refine (minimalStoppingCost_le_stoppingCost P₀ P₁ hz hmix_mem).trans_eq ?_
    rw [stoppingCost_mixStoppingPolicy P₀ P₁ hz ψ₁ ψ₂ a ha_mem, hb_eq]
  have h1 : ∀ ψ₂ ∈ feasibleStoppingPolicies X c₂,
      minimalStoppingCost P₀ P₁ z (a * c₁ + b * c₂) - b * stoppingCost P₀ P₁ z ψ₂ ≤
        a * minimalStoppingCost P₀ P₁ z c₁ := fun ψ₂ hψ₂ ↦ by
    rw [← div_le_iff₀' hapos, minimalStoppingCost_def (c := c₁)]
    refine le_csInf ((feasibleStoppingPolicies_nonempty_all (X := X) c₁).image _) ?_
    rintro _ ⟨ψ₁, hψ₁, rfl⟩
    rw [div_le_iff₀' hapos]
    have hp := hpair ψ₁ hψ₁ ψ₂ hψ₂
    dsimp only; linarith
  have h2 : minimalStoppingCost P₀ P₁ z (a * c₁ + b * c₂) - a * minimalStoppingCost P₀ P₁ z c₁ ≤
      b * minimalStoppingCost P₀ P₁ z c₂ := by
    rw [← div_le_iff₀' hbpos, minimalStoppingCost_def (c := c₂)]
    refine le_csInf ((feasibleStoppingPolicies_nonempty_all (X := X) c₂).image _) ?_
    rintro _ ⟨ψ₂, hψ₂, rfl⟩
    rw [div_le_iff₀' hbpos]
    have h1' := h1 ψ₂ hψ₂
    dsimp only; linarith
  linarith

end Theorem32AndMinimalCost

end Papers.arxiv_2605_31465
