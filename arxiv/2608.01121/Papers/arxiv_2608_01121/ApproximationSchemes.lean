module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs
public import Papers.arxiv_2608_01121.OFMKernel
public import Papers.arxiv_2608_01121.LipschitzNoise
public import Papers.arxiv_2608_01121.SamplingAndNPHQ
public import Papers.arxiv_2608_01121.Repair

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.ODE.UnitaryPropagator

/-!
# Hybrid Approximation Schemes, Promised Fallback, and NISQ Solvability (`arXiv:2608.01121v1`)

End-to-end algorithmic guarantees of the CE--QAOA / NP-HQ pipeline from Sections 3 and 4 of
Onah and Michielsen (*Polynomial Time Quantum Approximation Schemes for Constrained Optimization*,
`arXiv:2608.01121v1`), under standard Lean axioms:

1. **NP-HQ output distribution**: `nphqPick`, `nphqShotOutputDist`, distribution validity,
   feasibility support, multi-shot optimal-mass lower bound, and `sum_optSet_le_pushforward`.
2. **Noiseless exact-hit `FPRAS_q` & strong `PTQAS`**: `nphq_isStrongPTQAS`,
   `nphq_isExactHitFPRASq`, and `nphq_tsp_exactHitFPRASq` with `hungarianRepairWord`.
3. **Noisy `FPRAS_q` & strong `PTQAS`**: `O(n^{k+1} * log(1 / δ))` shot/runtime guarantees under
   Lipschitz TV bounds and CPTP circuits (`nphq_noisy_isExactHitFPRASq`,
   `nphq_cptp_noisy_isExactHitFPRASq`).
4. **Promised multiplicative fallback**: `additive_repair_to_multiplicative_fallback`,
   `promised_fallback_conditioned_on_miss`, and bounded-aspect-ratio TSP `IsPromisedApproxScheme`
   instantiations via `swapRepair` and `hungarianRepairWord`.
5. **NISQ oracle model**: `NISQGate`, `zeroStateDensity`, `IsNISQSolvableModel`, and
   `cor_ehqc_in_nisq` on `n^2` one-hot qubits (`≤ p * (n^3 + n^2)` gates, `≤ p * n` parallel
   exchange rounds, `O(S * n^3)` classical post-processing).

## Source correspondence

- `main.tex` (`arXiv:2608.01121v1`):
  - `\label{def:ptqas}`, `\label{thm:ehqc-fprasq-exact}`: `nphqPick`,
    `nphqShotOutputDist`, `nphq_isStrongPTQAS`, `nphq_isExactHitFPRASq`, `nphq_tsp_exactHitFPRASq`.
  - `\label{cor:ehqc-fprasq-noisy}`: `nphq_noisy_isStrongPTQAS`, `nphq_noisy_isExactHitFPRASq`,
    `nphq_cptp_noisy_isExactHitFPRASq`.
  - `\label{def:bounded-approx}`, `\label{prop:promised-fallback}`:
    `additive_repair_to_multiplicative_fallback`, `promised_fallback_conditioned_on_miss`,
    `boundedAspectRatioTSP`, `tsp_swapRepair_isPromisedApproxScheme`,
    `tsp_hungarian_isPromisedApproxScheme`.
  - `\label{cor:ehqc-in-nisq}`: `NISQGate`, `zeroStateDensity`, `IsNISQSolvableModel`,
    `cor_ehqc_in_nisq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01121

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

/-! ### Section 1: NP-HQ Output Distribution and Repair-Preserving Optimal Mass -/

section NPHQOutputDist

/-- Deterministic candidate selected by `nphqPostProcess`, falling back to `fallback` when no
sample is feasible. -/
noncomputable def nphqPick {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (fallback : Cand) (samples : Fin S → Cand) : Cand :=
  (nphqPostProcess feasible repair cost samples).elim fallback Prod.fst

/-- Definitional unfolding of `nphqPick`. -/
lemma nphqPick_def {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (fallback : Cand) (samples : Fin S → Cand) :
    nphqPick feasible repair cost fallback samples =
      (nphqPostProcess feasible repair cost samples).elim fallback Prod.fst := by rfl

/-- Evaluation of `nphqPick`. -/
@[simp]
lemma nphqPick_apply {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (fallback : Cand) (samples : Fin S → Cand) :
    nphqPick feasible repair cost fallback samples =
      (nphqPostProcess feasible repair cost samples).elim fallback Prod.fst := by rfl

/-- When `nphqPostProcess` returns `some (b, c)`, `nphqPick` returns `b`. -/
lemma nphqPick_eq_of_nphqPostProcess_eq_some {Cand : Type*} (feasible : Cand → Bool)
    (repair : Cand → Cand) (cost : Cand → ℝ) {S : ℕ} (fallback : Cand)
    {samples : Fin S → Cand} {b : Cand} {c : ℝ}
    (h : nphqPostProcess feasible repair cost samples = some (b, c)) :
    nphqPick feasible repair cost fallback samples = b := by
  rw [nphqPick_def, h]; rfl

/-- Specification of `nphqPick` for positive shot count `S` and always-feasible repair: the
selected candidate is feasible, attains cost at most that of every repaired sample, and lands in
`optSet` whenever any repaired sample hits `optSet`. -/
theorem nphqPick_spec {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (hS : 0 < S) (fallback : Cand) (samples : Fin S → Cand)
    (hrep : ∀ b, feasible (repair b) = true) :
    feasible (nphqPick feasible repair cost fallback samples) = true ∧
    (∀ s : Fin S,
      cost (nphqPick feasible repair cost fallback samples) ≤
        cost (nphqRepairCand feasible repair (samples s))) ∧
    (∀ (optSet : Finset Cand) (optCost : ℝ),
      (∀ x, feasible x = true → optCost ≤ cost x) →
      (∀ x, x ∈ optSet ↔ feasible x = true ∧ cost x = optCost) →
      (∃ s : Fin S, nphqRepairCand feasible repair (samples s) ∈ optSet) →
      cost (nphqPick feasible repair cost fallback samples) = optCost ∧
      nphqPick feasible repair cost fallback samples ∈ optSet) := by
  rcases nphqPostProcess_spec feasible repair cost hS samples hrep with
    ⟨b, c, hres, hfb, hcb, hle, hopt⟩
  rw [nphqPick_eq_of_nphqPostProcess_eq_some feasible repair cost fallback hres, ← hcb]
  exact ⟨hfb, hle, hopt⟩

/-- `nphqRepairCand` coincides with `repair` whenever `repair` fixes all feasible candidates. -/
lemma nphqRepairCand_eq_of_eqOn_feasible {Cand : Type*} (feasible : Cand → Bool)
    (repair : Cand → Cand) (hfix : ∀ x, feasible x = true → repair x = x) :
    nphqRepairCand feasible repair = repair := by
  funext b; rw [nphqRepairCand_apply]
  split_ifs with hb
  · exact (hfix b hb).symm
  · rfl

/-- Output probability distribution of `NP-HQ` over `S` independent draws from `P`. -/
noncomputable def nphqShotOutputDist {Cand : Type*} [Fintype Cand] [MeasurableSpace Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    (fallback : Cand) (S : ℕ) {P : Cand → ℝ} (hP : ProbabilityTheory.IsProbDist P) :
    Cand → ℝ :=
  fun x ↦ (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real
    {ω | nphqPick feasible repair cost fallback ω = x}

/-- Definitional unfolding of `nphqShotOutputDist`. -/
lemma nphqShotOutputDist_def {Cand : Type*} [Fintype Cand] [MeasurableSpace Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    (fallback : Cand) (S : ℕ) {P : Cand → ℝ} (hP : ProbabilityTheory.IsProbDist P) :
    nphqShotOutputDist feasible repair cost fallback S hP =
      fun x ↦ (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real
        {ω | nphqPick feasible repair cost fallback ω = x} := by rfl

/-- Pointwise evaluation of `nphqShotOutputDist`. -/
@[simp]
lemma nphqShotOutputDist_apply {Cand : Type*} [Fintype Cand] [MeasurableSpace Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    (fallback : Cand) (S : ℕ) {P : Cand → ℝ} (hP : ProbabilityTheory.IsProbDist P)
    (x : Cand) :
    nphqShotOutputDist feasible repair cost fallback S hP x =
      (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real
        {ω | nphqPick feasible repair cost fallback ω = x} := by rfl

private lemma measurableSet_preimage_eq {Ω Cand : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → Cand) (x : Cand) :
    MeasurableSet {ω : Ω | f ω = x} :=
  Set.Finite.measurableSet (Set.toFinite _)

/-- Finite-sum pushforward mass of any deterministic map on `S` i.i.d. draws from `P`. -/
lemma sum_pushforward_measure_pi_eq {Ω Cand : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (S : ℕ) {P : Ω → ℝ} (hP : IsProbDist P)
    (f : (Fin S → Ω) → Cand) (A : Finset Cand) :
    ∑ x ∈ A, (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real {ω | f ω = x} =
      (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real {ω | f ω ∈ A} := by
  let μS := Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure
  have hunion : {ω : Fin S → Ω | f ω ∈ A} = ⋃ x ∈ A, {ω : Fin S → Ω | f ω = x} := by ext ω; simp
  have hdisj : (A : Set Cand).PairwiseDisjoint (fun x ↦ {ω : Fin S → Ω | f ω = x}) :=
    fun x _ y _ hxy ↦ by
      rw [Function.onFun, Set.disjoint_left]; exact fun ω hx hy ↦ hxy (hx.symm.trans hy)
  have hmeas : ∀ x ∈ A, MeasurableSet {ω : Fin S → Ω | f ω = x} :=
    fun x _ ↦ measurableSet_preimage_eq f x
  rw [hunion, measureReal_biUnion_finset hdisj hmeas (fun x _ ↦ measure_ne_top μS _)]

/-- Any deterministic map on `S` i.i.d. draws induces a finite probability distribution on
`Cand`. -/
theorem isProbDist_pushforward_measure_pi {Ω Cand : Type*} [Fintype Ω] [Fintype Cand]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (S : ℕ) {P : Ω → ℝ}
    (hP : IsProbDist P) (f : (Fin S → Ω) → Cand) :
    IsProbDist (fun x ↦ (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real {ω | f ω = x}) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  rw [sum_pushforward_measure_pi_eq S hP f Finset.univ]
  have huniv : {ω : Fin S → Ω | f ω ∈ (Finset.univ : Finset Cand)} = Set.univ := by ext ω; simp
  rw [huniv, probReal_univ]

/-- Mass of a finite subset `A` under `nphqShotOutputDist` equals the `S`-shot product measure
of picking an element of `A`. -/
theorem sum_nphqShotOutputDist_eq_measureReal {Cand : Type*} [Fintype Cand]
    [MeasurableSpace Cand] [MeasurableSingletonClass Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    (fallback : Cand) (S : ℕ) {P : Cand → ℝ} (hP : IsProbDist P) (A : Finset Cand) :
    ∑ x ∈ A, nphqShotOutputDist feasible repair cost fallback S hP x =
      (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real
        {ω | nphqPick feasible repair cost fallback ω ∈ A} := by
  simp_rw [nphqShotOutputDist_apply]
  exact sum_pushforward_measure_pi_eq S hP (nphqPick feasible repair cost fallback) A

/-- `nphqShotOutputDist` is a finite probability distribution on `Cand`. -/
theorem isProbDist_nphqShotOutputDist {Cand : Type*} [Fintype Cand]
    [MeasurableSpace Cand] [MeasurableSingletonClass Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    (fallback : Cand) (S : ℕ) {P : Cand → ℝ} (hP : IsProbDist P) :
    IsProbDist (nphqShotOutputDist feasible repair cost fallback S hP) := by
  simpa [nphqShotOutputDist_def] using
    isProbDist_pushforward_measure_pi S hP (nphqPick feasible repair cost fallback)

/-- Every candidate receiving positive probability under `nphqShotOutputDist` is feasible when
`0 < S` and `repair` always produces feasible candidates. -/
theorem nphqShotOutputDist_pos_feasible {Cand : Type*} [Fintype Cand] [MeasurableSpace Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    (fallback : Cand) {S : ℕ} (hS : 0 < S) {P : Cand → ℝ} (hP : IsProbDist P)
    (hrep : ∀ b, feasible (repair b) = true) {x : Cand}
    (hx : 0 < nphqShotOutputDist feasible repair cost fallback S hP x) :
    feasible x = true := by
  rw [nphqShotOutputDist_apply] at hx
  have hne : {ω : Fin S → Cand | nphqPick feasible repair cost fallback ω = x}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hx; exact absurd hx (lt_irrefl 0)
  rcases hne with ⟨ω, rfl⟩; exact (nphqPick_spec feasible repair cost hS fallback ω hrep).1

/-- Multi-shot optimal mass under `nphqShotOutputDist` is at least the probability that at least
one repaired sample lands in `optSet`. -/
theorem nphqShotOutputDist_opt_mass_ge {Cand : Type*} [Fintype Cand]
    [MeasurableSpace Cand] [MeasurableSingletonClass Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    {S : ℕ} (hS : 0 < S) (fallback : Cand) {P : Cand → ℝ} (hP : IsProbDist P)
    (hrep : ∀ b, feasible (repair b) = true)
    (optSet : Finset Cand) (optCost : ℝ)
    (hmin : ∀ x, feasible x = true → optCost ≤ cost x)
    (hopt : ∀ x, x ∈ optSet ↔ feasible x = true ∧ cost x = optCost) :
    (Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure).real
        {ω | ∃ s, nphqRepairCand feasible repair (ω s) ∈ optSet} ≤
      ∑ x ∈ optSet, nphqShotOutputDist feasible repair cost fallback S hP x := by
  rw [sum_nphqShotOutputDist_eq_measureReal]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  exact (nphqPick_spec feasible repair cost hS fallback ω hrep).2.2 optSet optCost hmin hopt hω |>.2

/-- Optimal feasible cost `F.optCost I` of a `ConstrainedMinFamily` is nonnegative. -/
theorem ConstrainedMinFamily.optCost_nonneg {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι) :
    0 ≤ F.optCost I := by
  rw [ConstrainedMinFamily.optCost_def]; exact Finset.le_inf' _ _ fun x hx ↦ F.cost_nonneg I x hx

/-- Every optimal solution belongs to the feasible set `F.feasible I`. -/
lemma ConstrainedMinFamily.optSet_subset_feasible {ι : Type*} (F : ConstrainedMinFamily ι)
    (I : ι) : F.optSet I ⊆ F.feasible I :=
  fun _ hx ↦ (ConstrainedMinFamily.mem_optSet.mp hx).1

/-- For `ε ≥ 0`, every optimal solution satisfies `F.cost I x ≤ (1 + ε) * F.optCost I`. -/
lemma ConstrainedMinFamily.cost_le_of_mem_optSet {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι)
    {ε : ℝ} (hε : 0 ≤ ε) {x : F.Cand I} (hx : x ∈ F.optSet I) :
    F.cost I x ≤ (1 + ε) * F.optCost I := by
  rw [(ConstrainedMinFamily.mem_optSet.mp hx).2]; nlinarith [F.optCost_nonneg I]

/-- For `ε ≥ 0`, `F.optSet I` is contained in the `(1 + ε)`-approximate feasible set. -/
lemma ConstrainedMinFamily.optSet_subset_approx {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι)
    {ε : ℝ} (hε : 0 ≤ ε) :
    F.optSet I ⊆ (F.feasible I).filter (fun x ↦ F.cost I x ≤ (1 + ε) * F.optCost I) :=
  fun _ hx ↦ Finset.mem_filter.mpr
    ⟨F.optSet_subset_feasible I hx, F.cost_le_of_mem_optSet I hε hx⟩

/-- Repair-preserving optimal mass inequality: if `R` fixes every feasible solution in
`F.feasible I` and `P ≥ 0`, then pushing `P` forward along `R` never decreases mass on
`F.optSet I`. -/
theorem sum_optSet_le_pushforward {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι)
    [DecidableEq (F.Cand I)] (R : F.Cand I → F.Cand I) (P : F.Cand I → ℝ)
    (hR_fix : ∀ x ∈ F.feasible I, R x = x) (hP : ∀ x, 0 ≤ P x) :
    ∑ x ∈ F.optSet I, P x ≤ ∑ x ∈ F.optSet I, pushforwardDist R P x :=
  sum_le_sum_pushforwardDist_of_eqOn hR_fix (F.optSet_subset_feasible I) hP

end NPHQOutputDist

/-! ### Section 2: Noiseless Exact-Hit `FPRAS_q` and Strong `PTQAS` -/

section ExactHitFPRASq

/-- Every strong `PTQAS` (degree `0` in `1 / ε`) is a `PTQAS`. -/
theorem IsStrongPTQAS.isPTQAS {ι : Type*} {F : ConstrainedMinFamily ι}
    {outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ} {runtime : ι → ℝ → ℝ → ℝ}
    (h : IsStrongPTQAS F outDist runtime) : IsPTQAS F outDist runtime := by
  rw [isStrongPTQAS_iff] at h; rw [isPTQAS_iff]
  rcases h with ⟨hprob, C, d₁, d₃, hC, hrt⟩
  refine ⟨hprob, C, d₁, 0, d₃, hC, fun I ε δ hε0 hε1 hδ0 hδ1 ↦ ?_⟩
  simpa using hrt I ε δ hε0 hε1 hδ0 hδ1

/-- Every strong `PTQAS` is an `FPRAS_q`. -/
theorem IsStrongPTQAS.isFPRASq {ι : Type*} {F : ConstrainedMinFamily ι}
    {outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ} {runtime : ι → ℝ → ℝ → ℝ}
    (h : IsStrongPTQAS F outDist runtime) : IsFPRASq F outDist runtime :=
  h.isPTQAS

/-- Canonical `NP-HQ` shot budget `max 1 ⌈log(1 / δ) / (c * (n + 1) ^ (-k))⌉₊`. -/
noncomputable def nphqShotBudget (c k : ℝ) (n : ℕ) (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (1 / δ) / (c * ((n : ℝ) + 1) ^ (-k))))

/-- Definitional unfolding of `nphqShotBudget`. -/
lemma nphqShotBudget_def (c k : ℝ) (n : ℕ) (δ : ℝ) :
    nphqShotBudget c k n δ =
      max 1 (Nat.ceil (Real.log (1 / δ) / (c * ((n : ℝ) + 1) ^ (-k)))) := by rfl

/-- `nphqShotBudget` is always at least `1`. -/
lemma one_le_nphqShotBudget (c k : ℝ) (n : ℕ) (δ : ℝ) : 1 ≤ nphqShotBudget c k n δ :=
  le_max_left _ _

/-- `nphqShotBudget` is always positive. -/
lemma nphqShotBudget_pos (c k : ℝ) (n : ℕ) (δ : ℝ) : 0 < nphqShotBudget c k n δ :=
  one_le_nphqShotBudget c k n δ

/-- `nphqShotBudget` dominates the logarithmic ceiling budget. -/
lemma ceil_le_nphqShotBudget (c k : ℝ) (n : ℕ) (δ : ℝ) :
    Nat.ceil (Real.log (1 / δ) / (c * ((n : ℝ) + 1) ^ (-k))) ≤ nphqShotBudget c k n δ :=
  le_max_right _ _

/-- Polynomial upper bound on `nphqShotBudget c k n δ` for `0 < c`, `0 ≤ k`, and `0 < δ < 1`. -/
theorem nphqShotBudget_le {c k : ℝ} (hc : 0 < c) (_hk : 0 ≤ k) (n : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nphqShotBudget c k n δ : ℝ) ≤
      max c⁻¹ 1 * ((n : ℝ) + 1) ^ (Nat.ceil k) * (Real.log (1 / δ) + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set B : ℝ := Real.log (1 / δ) / (c * ((n : ℝ) + 1) ^ (-k))
  have hB_nn : 0 ≤ B := div_nonneg hlog.le (mul_pos hc (Real.rpow_pos_of_pos hn_pos (-k))).le
  have hmax : (nphqShotBudget c k n δ : ℝ) ≤ B + 1 := by
    rw [nphqShotBudget_def, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hB_nn).le
  have hrpow : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ (Nat.ceil k) := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil k)
  have hB_eq : B = c⁻¹ * ((n : ℝ) + 1) ^ k * Real.log (1 / δ) := by
    dsimp [B]; rw [Real.rpow_neg hn_pos.le k, div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hpow1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (Nat.ceil k) := one_le_pow₀ hn1
  have hterm1 : c⁻¹ * ((n : ℝ) + 1) ^ k * Real.log (1 / δ) ≤
      max c⁻¹ 1 * ((n : ℝ) + 1) ^ (Nat.ceil k) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hrpow
      (Real.rpow_nonneg hn_pos.le k) (le_trans zero_le_one (le_max_right _ _))) hlog.le
  have hterm2 : (1 : ℝ) ≤ max c⁻¹ 1 * ((n : ℝ) + 1) ^ (Nat.ceil k) * 1 := by
    have := le_max_right c⁻¹ (1 : ℝ); nlinarith
  nlinarith

/-- Exact-hit `NP-HQ` output distribution specialized to a `ConstrainedMinFamily`. -/
noncomputable def nphqOutDist {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I, F.Cand I → F.Cand I) (shots : ι → ℝ → ℕ)
    (I : ι) (_ε δ : ℝ) : F.Cand I → ℝ :=
  let _ := decEq I; let _ := meas I
  nphqShotOutputDist (fun x ↦ decide (x ∈ F.feasible I)) (R I) (F.cost I)
    (F.feasible_nonempty I).choose (shots I δ) (hP I)

/-- Total runtime of `NP-HQ` with shot count `shots I δ` and per-shot cost `perShotCost I`. -/
noncomputable def nphqRuntime {ι : Type*} (shots : ι → ℝ → ℕ) (perShotCost : ι → ℝ)
    (I : ι) (_ε δ : ℝ) : ℝ :=
  (shots I δ : ℝ) * perShotCost I

private lemma nphq_family_correctness {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    (shots : ι → ℝ → ℕ) (hshots_pos : ∀ I δ, 0 < δ → δ < 1 → 0 < shots I δ)
    (hhit_rep : ∀ I δ, 0 < δ → δ < 1 →
      1 - δ ≤ (Measure.pi fun _ : Fin (shots I δ) ↦ (hP I).toPMF.toMeasure).real
        {ω | ∃ s, nphqRepairCand (fun x ↦ decide (x ∈ F.feasible I)) (R I) (ω s) ∈ F.optSet I}) :
    (∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      IsProbDist (nphqOutDist F decEq meas P hP R shots I ε δ) ∧
      (∀ x, 0 < nphqOutDist F decEq meas P hP R shots I ε δ x → x ∈ F.feasible I) ∧
      1 - δ ≤ ∑ x ∈ (F.feasible I).filter (fun x ↦ F.cost I x ≤ (1 + ε) * F.optCost I),
        nphqOutDist F decEq meas P hP R shots I ε δ x) ∧
    (∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      1 - δ ≤ ∑ x ∈ F.optSet I, nphqOutDist F decEq meas P hP R shots I ε δ x) := by
  have hopt_hit : ∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      1 - δ ≤ ∑ x ∈ F.optSet I, nphqOutDist F decEq meas P hP R shots I ε δ x := by
    intro I ε δ _ _ hδ0 hδ1
    let _ := decEq I; let _ := meas I; let _ := msc I
    let feas := fun x : F.Cand I ↦ decide (x ∈ F.feasible I)
    have hrep : ∀ b, feas (R I b) = true := fun b ↦ decide_eq_true (hR_feas I b)
    have hmin : ∀ x, feas x = true → F.optCost I ≤ F.cost I x := fun x hx ↦ by
      rw [ConstrainedMinFamily.optCost_def]; exact Finset.inf'_le (F.cost I) (of_decide_eq_true hx)
    have hopt_iff : ∀ x, x ∈ F.optSet I ↔ feas x = true ∧ F.cost I x = F.optCost I := fun x ↦ by
      simp [feas]
    exact (hhit_rep I δ hδ0 hδ1).trans (nphqShotOutputDist_opt_mass_ge feas (R I) (F.cost I)
      (hshots_pos I δ hδ0 hδ1) (F.feasible_nonempty I).choose (hP I) hrep (F.optSet I)
      (F.optCost I) hmin hopt_iff)
  refine ⟨fun I ε δ hε0 hε1 hδ0 hδ1 ↦ ?_, hopt_hit⟩
  let _ := decEq I; let _ := meas I; let _ := msc I
  have hprob := isProbDist_nphqShotOutputDist (fun x ↦ decide (x ∈ F.feasible I)) (R I)
    (F.cost I) (F.feasible_nonempty I).choose (shots I δ) (hP I)
  refine ⟨hprob, fun x hx ↦ ?_, (hopt_hit I ε δ hε0 hε1 hδ0 hδ1).trans ?_⟩
  · exact of_decide_eq_true (nphqShotOutputDist_pos_feasible _ (R I) (F.cost I) _
      (hshots_pos I δ hδ0 hδ1) (hP I) (fun b ↦ decide_eq_true (hR_feas I b)) hx)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (F.optSet_subset_approx I hε0.le)
      (fun y _ _ ↦ hprob.nonneg y)

private lemma nphq_isStrongPTQAS_and_exactHit_of_rep_hit {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    {c k C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_step : 0 < C_step)
    (hhit_rep : ∀ I δ, 0 < δ → δ < 1 →
      1 - δ ≤ (Measure.pi fun _ : Fin (nphqShotBudget c k (F.size I) δ) ↦
        (hP I).toPMF.toMeasure).real
        {ω | ∃ s, nphqRepairCand (fun x ↦ decide (x ∈ F.feasible I)) (R I) (ω s) ∈ F.optSet I})
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    IsExactHitFPRASq F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) ∧
    IsStrongPTQAS F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) := by
  have hcorr := nphq_family_correctness F decEq meas msc P hP R hR_feas
    (fun I δ ↦ nphqShotBudget c k (F.size I) δ)
    (fun I _ _ _ ↦ nphqShotBudget_pos c k (F.size I) _) hhit_rep
  have hstrong : IsStrongPTQAS F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) := by
    rw [isStrongPTQAS_iff]
    refine ⟨hcorr.1, max c⁻¹ 1 * C_step, Nat.ceil k + r, 1, mul_pos (by positivity) hC_step,
      fun I ε δ _ _ hδ0 hδ1 ↦ ?_⟩
    rw [nphqRuntime, pow_one]
    have hS := nphqShotBudget_le hc hk (F.size I) hδ0 hδ1
    have hS_nn : 0 ≤ (nphqShotBudget c k (F.size I) δ : ℝ) := Nat.cast_nonneg _
    calc (nphqShotBudget c k (F.size I) δ : ℝ) * perShotCost I
        ≤ (nphqShotBudget c k (F.size I) δ : ℝ) * (C_step * ((F.size I : ℝ) + 1) ^ r) :=
          mul_le_mul_of_nonneg_left (hper I) hS_nn
      _ ≤ (max c⁻¹ 1 * ((F.size I : ℝ) + 1) ^ (Nat.ceil k) * (Real.log (1 / δ) + 1)) *
            (C_step * ((F.size I : ℝ) + 1) ^ r) :=
          mul_le_mul_of_nonneg_right hS (mul_nonneg hC_step.le (pow_nonneg (by positivity) r))
      _ = max c⁻¹ 1 * C_step * ((F.size I : ℝ) + 1) ^ (Nat.ceil k + r) *
            (Real.log (1 / δ) + 1) := by rw [pow_add]; ring
  exact ⟨isExactHitFPRASq_iff.mpr ⟨hstrong.isFPRASq, hcorr.2⟩, hstrong⟩

private lemma nphq_rep_hit_of_raw_mass {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I)) (R : ∀ I, F.Cand I → F.Cand I)
    {c k : ℝ} (hc : 0 < c) (hp_lb : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤ ∑ x ∈ F.optSet I, P I x)
    (I : ι) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin (nphqShotBudget c k (F.size I) δ) ↦
      (hP I).toPMF.toMeasure).real
      {ω | ∃ s, nphqRepairCand (fun x ↦ decide (x ∈ F.feasible I)) (R I) (ω s) ∈ F.optSet I} := by
  let _ := decEq I; let _ := meas I; let _ := msc I
  have hp_pos : 0 < c * ((F.size I : ℝ) + 1) ^ (-k) :=
    mul_pos hc (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (F.size I)]) (-k))
  have hraw := phqc_hit_prob_ge (hP I) (F.optSet I) hp_pos (hp_lb I) hδ0
    (ceil_le_nphqShotBudget c k (F.size I) δ)
  have hsub : {ω : Fin (nphqShotBudget c k (F.size I) δ) → F.Cand I | ∃ s, ω s ∈ F.optSet I} ⊆
      {ω | ∃ s, nphqRepairCand (fun x ↦ decide (x ∈ F.feasible I)) (R I) (ω s) ∈ F.optSet I} := by
    rintro ω ⟨s, hs⟩
    have hfeas : decide (ω s ∈ F.feasible I) = true :=
      decide_eq_true (F.optSet_subset_feasible I hs)
    exact ⟨s, by rwa [nphqRepairCand_eq_self_of_feasible _ (R I) hfeas]⟩
  exact hraw.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Strong `PTQAS` guarantee for `NP-HQ` (`thm:ehqc-fprasq-exact`): when the optimal mass is at
least `c * (n + 1) ^ (-k)` and per-shot cost is `O((n + 1) ^ r)`, `NP-HQ` achieves runtime
`poly(n, log(1 / δ))` (degree `0` in `1 / ε`). -/
theorem nphq_isStrongPTQAS {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    {c k C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_step : 0 < C_step)
    (hp_lb : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤ ∑ x ∈ F.optSet I, P I x)
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    IsStrongPTQAS F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) :=
  (nphq_isStrongPTQAS_and_exactHit_of_rep_hit F decEq meas msc P hP R hR_feas hc hk hC_step
    (fun I _ hδ0 hδ1 ↦ nphq_rep_hit_of_raw_mass F decEq meas msc P hP R hc hp_lb I hδ0 hδ1)
    perShotCost hper).2

/-- Exact-hit `FPRAS_q` guarantee for `NP-HQ` (`thm:ehqc-fprasq-exact`). -/
theorem nphq_isExactHitFPRASq {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    {c k C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_step : 0 < C_step)
    (hp_lb : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤ ∑ x ∈ F.optSet I, P I x)
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    IsExactHitFPRASq F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) :=
  (nphq_isStrongPTQAS_and_exactHit_of_rep_hit F decEq meas msc P hP R hR_feas hc hk hC_step
    (fun I _ hδ0 hδ1 ↦ nphq_rep_hit_of_raw_mass F decEq meas msc P hP R hc hp_lb I hδ0 hδ1)
    perShotCost hper).1

/-- Post-repair optimal-mass exact-hit `FPRAS_q` theorem: when the repaired distribution
`pushforwardDist (R I) (P I)` has inverse-polynomial optimal mass and `R I` fixes all feasible
candidates, `nphqOutDist` achieves `IsExactHitFPRASq` and `IsStrongPTQAS`. -/
theorem nphq_isExactHitFPRASq_of_postRepair_mass {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I, F.Cand I → F.Cand I)
    (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    (hR_fix : ∀ I, ∀ x ∈ F.feasible I, R I x = x)
    {c k C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_step : 0 < C_step)
    (hp_rep : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤
      ∑ x ∈ F.optSet I, let _ := decEq I; pushforwardDist (R I) (P I) x)
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    IsExactHitFPRASq F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) ∧
    IsStrongPTQAS F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) := by
  refine nphq_isStrongPTQAS_and_exactHit_of_rep_hit F decEq meas msc P hP R hR_feas hc hk hC_step
    (fun I δ hδ0 _ ↦ ?_) perShotCost hper
  let _ := decEq I; let _ := meas I; let _ := msc I
  have hrepair_eq : nphqRepairCand (fun x ↦ decide (x ∈ F.feasible I)) (R I) = R I :=
    nphqRepairCand_eq_of_eqOn_feasible _ (R I) fun x hx ↦ hR_fix I x (of_decide_eq_true hx)
  have hp_pos : 0 < c * ((F.size I : ℝ) + 1) ^ (-k) :=
    mul_pos hc (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (F.size I)]) (-k))
  have hpre_lb : c * ((F.size I : ℝ) + 1) ^ (-k) ≤
      ∑ y ∈ Finset.univ.filter (fun y ↦ R I y ∈ F.optSet I), P I y :=
    (sum_pushforwardDist_eq_sum_preimage (R I) (P I) (F.optSet I)) ▸ hp_rep I
  have hhit_pre := phqc_hit_prob_ge (hP I) (Finset.univ.filter (fun y ↦ R I y ∈ F.optSet I))
    hp_pos hpre_lb hδ0 (ceil_le_nphqShotBudget c k (F.size I) δ)
  have hset_eq : {ω : Fin (nphqShotBudget c k (F.size I) δ) → F.Cand I |
      ∃ s, ω s ∈ Finset.univ.filter (fun y ↦ R I y ∈ F.optSet I)} =
      {ω | ∃ s, nphqRepairCand (fun x ↦ decide (x ∈ F.feasible I)) (R I) (ω s) ∈ F.optSet I} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, hrepair_eq]
  rwa [← hset_eq]

/-- Positive-size `(F.size I : ℝ) ^ (-k)` variant of `nphq_isExactHitFPRASq` and
`nphq_isStrongPTQAS` for families with `1 ≤ F.size I`. -/
theorem nphq_isExactHitFPRASq_of_pos_size {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (hsize : ∀ I, 1 ≤ F.size I)
    (P : ∀ I, F.Cand I → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    {c k C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_step : 0 < C_step)
    (hp_lb : ∀ I, c * (F.size I : ℝ) ^ (-k) ≤ ∑ x ∈ F.optSet I, P I x)
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    IsExactHitFPRASq F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) ∧
    IsStrongPTQAS F
      (nphqOutDist F decEq meas P hP R (fun I δ ↦ nphqShotBudget c k (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget c k (F.size I) δ) perShotCost) := by
  have hp_lb' : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤ ∑ x ∈ F.optSet I, P I x := by
    intro I
    have hn_pos : (0 : ℝ) < (F.size I : ℝ) := by exact_mod_cast hsize I
    have hle : (F.size I : ℝ) ≤ (F.size I : ℝ) + 1 := by linarith
    have hrpow : ((F.size I : ℝ) + 1) ^ (-k) ≤ (F.size I : ℝ) ^ (-k) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos k) (Real.rpow_le_rpow hn_pos.le hle hk)
    exact (mul_le_mul_of_nonneg_left hrpow hc.le).trans (hp_lb I)
  exact ⟨nphq_isExactHitFPRASq F decEq meas msc P hP R hR_feas hc hk hC_step hp_lb' perShotCost
    hper, nphq_isStrongPTQAS F decEq meas msc P hP R hR_feas hc hk hC_step hp_lb' perShotCost hper⟩

/-- Travelling Salesman Problem instance with `n ≥ 1` cities and nonnegative weight matrix `W`. -/
structure TSPInstance where
  /-- Number of cities `n ≥ 1`. -/
  n : ℕ
  /-- Positivity witness `1 ≤ n`. -/
  hn : 1 ≤ n
  /-- Nonnegative edge-weight matrix `W`. -/
  W : Matrix (Fin n) (Fin n) ℝ
  /-- Nonnegativity of edge weights. -/
  hW_nonneg : ∀ i j, 0 ≤ W i j

instance (I : TSPInstance) : NeZero I.n := ⟨Nat.ne_of_gt I.hn⟩

/-- Canonical `ConstrainedMinFamily` for the Travelling Salesman Problem over `TSPInstance`. -/
@[expose, reducible] def tspMinFamily : ConstrainedMinFamily TSPInstance where
  Cand I := Fin I.n → Fin I.n
  fintypeCand _ := inferInstance
  feasible I := assignmentFeasible I.n
  feasible_nonempty I := ⟨id, mem_assignmentFeasible.mpr Function.injective_id⟩
  cost I := tspWordCost I.W
  cost_nonneg I _ _ := by rw [tspWordCost_def]; exact Finset.sum_nonneg fun _ _ ↦ I.hW_nonneg _ _
  size I := I.n

/-- Hungarian feasibility repair lifted from Boolean matrices to row-one-hot words `Fin n → Fin n`
via `oneHotWordEmbed` and `reshapeBoolMat`. -/
def tspHungarianRepair {n : ℕ} (x : Fin n → Fin n) : Fin n → Fin n :=
  hungarianRepairWord (reshapeBoolMat (oneHotWordEmbed x))

/-- Definitional unfolding of `tspHungarianRepair`. -/
lemma tspHungarianRepair_def {n : ℕ} (x : Fin n → Fin n) :
    tspHungarianRepair x = hungarianRepairWord (reshapeBoolMat (oneHotWordEmbed x)) := by rfl

/-- `tspHungarianRepair` always outputs a valid permutation word in `assignmentFeasible n`. -/
theorem tspHungarianRepair_mem_feasible {n : ℕ} (x : Fin n → Fin n) :
    tspHungarianRepair x ∈ assignmentFeasible n :=
  hungarianRepairWord_mem_assignmentFeasible _

/-- `tspHungarianRepair` fixes every permutation word in `assignmentFeasible n`. -/
theorem tspHungarianRepair_of_mem_feasible {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ assignmentFeasible n) : tspHungarianRepair x = x := by
  let σ := assignmentFeasible_equiv_perm n ⟨x, hx⟩
  have hmat : reshapeBoolMat (oneHotWordEmbed x) = permBoolMatrix σ := by ext i j; simp [σ]
  rw [tspHungarianRepair_def, hmat]
  ext i
  rw [hungarianRepairWord_apply, hungarianRepairPerm_permBoolMatrix]
  exact congrArg Fin.val (assignmentFeasible_equiv_perm_apply n ⟨x, hx⟩ i)

/-- The optimal set and cost of `tspMinFamily I` match those of `tspOFMKernel I.n I.W`. -/
lemma tspMinFamily_optSet_eq (I : TSPInstance) :
    tspMinFamily.optSet I = (tspOFMKernel I.n I.W).optSet := by
  ext x
  rw [ConstrainedMinFamily.mem_optSet, OFMKernel.mem_optSet,
    ConstrainedMinFamily.optCost_def, OFMKernel.optCost_def]
  dsimp only [tspMinFamily]
  simp only [tspOFMKernel_feasible, tspOFMKernel_hObj]

/-- Exact-hit `FPRAS_q` and strong `PTQAS` instantiation of `NP-HQ` on `TSPInstance`
(`thm:ehqc-fprasq-exact`), pairing `ceQAOADist (tspOFMKernel I.n I.W)` with `tspHungarianRepair`,
`O(p * n)` parallel exchange depth, and `≤ 7 * n^3` repair work. -/
theorem nphq_tsp_exactHitFPRASq (p : ℕ) (β γ : TSPInstance → Fin p → ℝ)
    {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (hp_mass : ∀ I : TSPInstance,
      c * ((I.n : ℝ) + 1) ^ (-k) ≤ ceQAOAOptMass (tspOFMKernel I.n I.W) (β I) (γ I)) :
    let P : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → ℝ :=
      fun I ↦ ceQAOADist (tspOFMKernel I.n I.W) (β I) (γ I)
    let hP : ∀ I, IsProbDist (P I) :=
      fun I ↦ isProbDist_ceQAOADist (tspOFMKernel I.n I.W) (β I) (γ I)
    let shots := fun (I : TSPInstance) (δ : ℝ) ↦ nphqShotBudget c k I.n δ
    let perShotCost := fun I : TSPInstance ↦ ((p * I.n : ℕ) : ℝ) + 7 * (I.n : ℝ) ^ 3
    let outDist := nphqOutDist tspMinFamily (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      P hP (fun I ↦ tspHungarianRepair (n := I.n)) shots
    let runtime := nphqRuntime shots perShotCost
    IsExactHitFPRASq tspMinFamily outDist runtime ∧
    IsStrongPTQAS tspMinFamily outDist runtime ∧
    (∀ I : TSPInstance, ∃ (kCol : ℕ) (col : (⊤ : SimpleGraph (Fin I.n)).EdgeLabeling (Fin kCol)),
      (⊤ : SimpleGraph (Fin I.n)).IsProperEdgeColoring col ∧ kCol ≤ I.n ∧ p * kCol ≤ p * I.n) ∧
    (∀ I : TSPInstance, ∀ b : Fin (I.n * I.n) → Bool,
      hungarianRepairSteps (reshapeBoolMat b) ≤ 7 * I.n ^ 3) := by
  intro P hP shots perShotCost outDist runtime
  have hp_lb : ∀ I : TSPInstance, c * ((tspMinFamily.size I : ℝ) + 1) ^ (-k) ≤
      ∑ x ∈ tspMinFamily.optSet I, P I x := fun I ↦ by
    rw [tspMinFamily_optSet_eq]
    simpa [P, ceQAOAOptMass_def, tspMinFamily] using hp_mass I
  have hper : ∀ I : TSPInstance,
      perShotCost I ≤ ((p : ℝ) + 7) * ((tspMinFamily.size I : ℝ) + 1) ^ 3 := fun I ↦ by
    dsimp [perShotCost, tspMinFamily]
    have hn_nn : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _
    have hsq : (0 : ℝ) ≤ (I.n : ℝ) ^ 2 := sq_nonneg _
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    have h1 : (I.n : ℝ) ≤ ((I.n : ℝ) + 1) ^ 3 := by nlinarith
    have h2 : (I.n : ℝ) ^ 3 ≤ ((I.n : ℝ) + 1) ^ 3 := by nlinarith
    push_cast; nlinarith
  have hC_pos : (0 : ℝ) < (p : ℝ) + 7 := by positivity
  refine ⟨nphq_isExactHitFPRASq tspMinFamily (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance) P hP (fun I ↦ tspHungarianRepair (n := I.n))
      (fun I b ↦ tspHungarianRepair_mem_feasible b) hc hk hC_pos hp_lb perShotCost hper,
    nphq_isStrongPTQAS tspMinFamily (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance) P hP (fun I ↦ tspHungarianRepair (n := I.n))
      (fun I b ↦ tspHungarianRepair_mem_feasible b) hc hk hC_pos hp_lb perShotCost hper,
    fun I ↦ ?_, fun I b ↦ hungarianRepairSteps_le (reshapeBoolMat b)⟩
  obtain ⟨kCol, col, hcol, hk_le⟩ := exists_parallel_exchange_schedule I.n I.hn
  exact ⟨kCol, col, hcol, hk_le, totalSequentialDepth_le hk_le⟩

end ExactHitFPRASq

/-! ### Section 3: Noisy Exact-Hit `FPRAS_q` and Strong `PTQAS` -/

section NoisyFPRASq

/-- Explicit `O(n^{k + 1} * log(1 / δ))` upper bound on the noisy `NP-HQ` shot budget. -/
theorem nphqNoisyShotBudget_le {c C_G k : ℝ} (hc : 0 < c) (hC_G : 0 < C_G) (_hk : 0 ≤ k)
    (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nphqShotBudget (c / C_G) (k + 1) n δ : ℝ) ≤
      (C_G / c) * ((n : ℝ) + 1) ^ (k + 1) * Real.log (1 / δ) + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set B : ℝ := Real.log (1 / δ) / ((c / C_G) * ((n : ℝ) + 1) ^ (-(k + 1)))
  have hB_nn : 0 ≤ B :=
    div_nonneg hlog.le (mul_pos (div_pos hc hC_G) (Real.rpow_pos_of_pos hn_pos _)).le
  have hmax : (nphqShotBudget (c / C_G) (k + 1) n δ : ℝ) ≤ B + 1 := by
    rw [nphqShotBudget_def, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hB_nn).le
  have hB_eq : B = (C_G / c) * ((n : ℝ) + 1) ^ (k + 1) * Real.log (1 / δ) := by
    dsimp [B]; rw [Real.rpow_neg hn_pos.le (k + 1)]; field_simp [hc.ne', hC_G.ne']
  linarith

private lemma noisy_optimal_mass_poly_lb {ι : Type*} (F : ConstrainedMinFamily ι)
    (meas : ∀ I, MeasurableSpace (F.Cand I)) (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P₀ P_eps : ∀ I, F.Cand I → ℝ) (hP₀ : ∀ I, IsProbDist (P₀ I))
    (hP_eps : ∀ I, IsProbDist (P_eps I))
    {c k C_G : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (_hC_G : 0 < C_G)
    (G ε_noise : ι → ℝ) (hG_gt : ∀ I, 1 < G I)
    (hG_ub : ∀ I, G I ≤ C_G * ((F.size I : ℝ) + 1))
    (hε0 : ∀ I, 0 ≤ ε_noise I)
    (hε_ub : ∀ I, ε_noise I ≤ (2 * (∑ x ∈ F.optSet I, P₀ I x) / G I) * (1 - 1 / G I))
    (htv : ∀ I, tvDistVec (P_eps I) (P₀ I) ≤ (1 / 2 : ℝ) * G I * ε_noise I)
    (hp0_lb : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤ ∑ x ∈ F.optSet I, P₀ I x) :
    ∀ I, (c / C_G) * ((F.size I : ℝ) + 1) ^ (-(k + 1)) ≤ ∑ x ∈ F.optSet I, P_eps I x := by
  intro I
  let _ := meas I; let _ := msc I
  have hrob := thm_noise_robust (hP₀ I) (hP_eps I) (F.optSet I) (n := F.size I + 1)
    (Nat.succ_pos _) hc hk (by simpa [Nat.cast_add, Nat.cast_one] using hp0_lb I)
    (hG_gt I) (hε0 I) (hε_ub I) (htv I)
  have hn_pos : (0 : ℝ) < (F.size I : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (F.size I)]
  have hinv_le := inv_anti₀ (lt_trans zero_lt_one (hG_gt I)) (hG_ub I)
  have hcoeff : (c / C_G) * ((F.size I : ℝ) + 1) ^ (-1 : ℝ) ≤ c / G I := by
    rw [Real.rpow_neg_one, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_le hc.le
  have hrpow : ((F.size I : ℝ) + 1) ^ (-(k + 1)) =
      ((F.size I : ℝ) + 1) ^ (-1 : ℝ) * ((F.size I : ℝ) + 1) ^ (-k) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc (c / C_G) * ((F.size I : ℝ) + 1) ^ (-(k + 1))
      = ((c / C_G) * ((F.size I : ℝ) + 1) ^ (-1 : ℝ)) * ((F.size I : ℝ) + 1) ^ (-k) := by
        rw [hrpow]; ring
    _ ≤ (c / G I) * ((F.size I : ℝ) + 1) ^ (-k) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn_pos.le (-k))
    _ ≤ ∑ x ∈ F.optSet I, P_eps I x := by simpa [Nat.cast_add, Nat.cast_one] using hrob.2.1

/-- Noisy strong `PTQAS` guarantee (`cor:ehqc-fprasq-noisy`) with `O(n^{k+1} * log(1 / δ))` shots
and polynomial runtime `poly(n, log(1 / δ))`. -/
theorem nphq_noisy_isStrongPTQAS {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P₀ P_eps : ∀ I, F.Cand I → ℝ) (hP₀ : ∀ I, IsProbDist (P₀ I))
    (hP_eps : ∀ I, IsProbDist (P_eps I))
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    {c k C_G C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_G : 0 < C_G)
    (hC_step : 0 < C_step)
    (G ε_noise : ι → ℝ) (hG_gt : ∀ I, 1 < G I)
    (hG_ub : ∀ I, G I ≤ C_G * ((F.size I : ℝ) + 1))
    (hε0 : ∀ I, 0 ≤ ε_noise I)
    (hε_ub : ∀ I, ε_noise I ≤ (2 * (∑ x ∈ F.optSet I, P₀ I x) / G I) * (1 - 1 / G I))
    (htv : ∀ I, tvDistVec (P_eps I) (P₀ I) ≤ (1 / 2 : ℝ) * G I * ε_noise I)
    (hp0_lb : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤ ∑ x ∈ F.optSet I, P₀ I x)
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    IsStrongPTQAS F
      (nphqOutDist F decEq meas P_eps hP_eps R
        (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ) perShotCost) :=
  nphq_isStrongPTQAS F decEq meas msc P_eps hP_eps R hR_feas (div_pos hc hC_G) (by linarith)
    hC_step (noisy_optimal_mass_poly_lb F meas msc P₀ P_eps hP₀ hP_eps hc hk hC_G G ε_noise hG_gt
      hG_ub hε0 hε_ub htv hp0_lb) perShotCost hper

/-- Noisy exact-hit `FPRAS_q` guarantee (`cor:ehqc-fprasq-noisy`) with `O(n^{k+1} * log(1 / δ))`
shots. -/
theorem nphq_noisy_isExactHitFPRASq {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (P₀ P_eps : ∀ I, F.Cand I → ℝ) (hP₀ : ∀ I, IsProbDist (P₀ I))
    (hP_eps : ∀ I, IsProbDist (P_eps I))
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    {c k C_G C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_G : 0 < C_G)
    (hC_step : 0 < C_step)
    (G ε_noise : ι → ℝ) (hG_gt : ∀ I, 1 < G I)
    (hG_ub : ∀ I, G I ≤ C_G * ((F.size I : ℝ) + 1))
    (hε0 : ∀ I, 0 ≤ ε_noise I)
    (hε_ub : ∀ I, ε_noise I ≤ (2 * (∑ x ∈ F.optSet I, P₀ I x) / G I) * (1 - 1 / G I))
    (htv : ∀ I, tvDistVec (P_eps I) (P₀ I) ≤ (1 / 2 : ℝ) * G I * ε_noise I)
    (hp0_lb : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤ ∑ x ∈ F.optSet I, P₀ I x)
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    IsExactHitFPRASq F
      (nphqOutDist F decEq meas P_eps hP_eps R
        (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ))
      (nphqRuntime (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ) perShotCost) :=
  nphq_isExactHitFPRASq F decEq meas msc P_eps hP_eps R hR_feas (div_pos hc hC_G) (by linarith)
    hC_step (noisy_optimal_mass_poly_lb F meas msc P₀ P_eps hP₀ hP_eps hc hk hC_G G ε_noise hG_gt
      hG_ub hε0 hε_ub htv hp0_lb) perShotCost hper

/-- CPTP-circuit noisy strong `PTQAS` and exact-hit `FPRAS_q` theorem deriving output
distributions and the Lipschitz TV bound from `cptp_noisy_optimal_mass_ge`. -/
theorem nphq_cptp_noisy_isExactHitFPRASq {ι : Type*} (F : ConstrainedMinFamily ι)
    (decEq : ∀ I, DecidableEq (F.Cand I)) (meas : ∀ I, MeasurableSpace (F.Cand I))
    (msc : ∀ I, MeasurableSingletonClass (F.Cand I))
    (G_len : ι → ℕ) (hG_gt : ∀ I, 1 < G_len I)
    (E U : ∀ I, Fin (G_len I) → Module.End ℂ (Matrix (F.Cand I) (F.Cand I) ℂ))
    (hE : ∀ I j, Matrix.IsCPTP (E I j)) (hU : ∀ I j, Matrix.IsCPTP (U I j))
    (ρ₀ : ∀ I, Matrix (F.Cand I) (F.Cand I) ℂ) (hρ₀ : ∀ I, (ρ₀ I).IsDensityMatrix)
    (R : ∀ I, F.Cand I → F.Cand I) (hR_feas : ∀ I b, R I b ∈ F.feasible I)
    {c k C_G C_step : ℝ} {r : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hC_G : 0 < C_G)
    (hC_step : 0 < C_step)
    (hG_ub : ∀ I, (G_len I : ℝ) ≤ C_G * ((F.size I : ℝ) + 1))
    (ε_noise : ι → ℝ) (hbd : ∀ I j, diamondNorm (E I j - U I j) ≤ ε_noise I)
    (hε0 : ∀ I, 0 ≤ ε_noise I)
    (hp0_lb : ∀ I, c * ((F.size I : ℝ) + 1) ^ (-k) ≤
      ∑ x ∈ F.optSet I, measProbDist (seqSuperop (U I) (ρ₀ I)) x)
    (hε_ub : ∀ I, ε_noise I ≤
      (2 * (∑ x ∈ F.optSet I, measProbDist (seqSuperop (U I) (ρ₀ I)) x) / (G_len I : ℝ)) *
        (1 - 1 / (G_len I : ℝ)))
    (perShotCost : ι → ℝ)
    (hper : ∀ I, perShotCost I ≤ C_step * ((F.size I : ℝ) + 1) ^ r) :
    let P_eps := fun I ↦ measProbDist (seqSuperop (E I) (ρ₀ I))
    ∃ hP_eps : ∀ I, IsProbDist (P_eps I),
      IsExactHitFPRASq F
        (nphqOutDist F decEq meas P_eps hP_eps R
          (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ))
        (nphqRuntime (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ) perShotCost) ∧
      IsStrongPTQAS F
        (nphqOutDist F decEq meas P_eps hP_eps R
          (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ))
        (nphqRuntime (fun I δ ↦ nphqShotBudget (c / C_G) (k + 1) (F.size I) δ) perShotCost) := by
  intro P_eps
  let P₀ : ∀ I, F.Cand I → ℝ := fun I ↦ measProbDist (seqSuperop (U I) (ρ₀ I))
  have hP₀ : ∀ I, IsProbDist (P₀ I) := fun I ↦
    isProbDist_measProbDist_of_isDensityMatrix (IsCPTP.isDensityMatrix (isCPTP_seqSuperop (hU I))
      (hρ₀ I))
  have hP_eps : ∀ I, IsProbDist (P_eps I) := fun I ↦
    isProbDist_measProbDist_of_isDensityMatrix (IsCPTP.isDensityMatrix (isCPTP_seqSuperop (hE I))
      (hρ₀ I))
  have htv : ∀ I, tvDistVec (P_eps I) (P₀ I) ≤ (1 / 2 : ℝ) * (G_len I : ℝ) * ε_noise I :=
    fun I ↦ lipschitz_noise_tv_bound_one (G_len I) (E I) (U I) (hE I) (hU I) (hbd I) (hρ₀ I)
  have hG_gt' : ∀ I, (1 : ℝ) < (G_len I : ℝ) := fun I ↦ by exact_mod_cast hG_gt I
  refine ⟨hP_eps,
    nphq_noisy_isExactHitFPRASq F decEq meas msc P₀ P_eps hP₀ hP_eps R hR_feas hc hk hC_G hC_step
      (fun I ↦ (G_len I : ℝ)) ε_noise hG_gt' hG_ub hε0 hε_ub htv hp0_lb perShotCost hper,
    nphq_noisy_isStrongPTQAS F decEq meas msc P₀ P_eps hP₀ hP_eps R hR_feas hc hk hC_G hC_step
      (fun I ↦ (G_len I : ℝ)) ε_noise hG_gt' hG_ub hε0 hε_ub htv hp0_lb perShotCost hper⟩

end NoisyFPRASq

/-! ### Section 4: Promised Multiplicative Fallback -/

section PromisedFallback

/-- Algebraic reduction from an additive repair loss `Δ ≤ c * n * w_max` to a multiplicative
approximation `C_rep ≤ (1 + ε) * CStar` under bounded aspect ratio `κ = w_max / w_min` and
`c * κ ≤ ε` (`prop:promised-fallback`). -/
theorem additive_repair_to_multiplicative_fallback {n : ℕ}
    {w_min w_max CStar C_rep Δ c ε : ℝ}
    (hw_min : 0 < w_min) (h_le : w_min ≤ w_max) (hc : 0 ≤ c)
    (hCStar_lb : (n : ℝ) * w_min ≤ CStar) (hCStar_pos : 0 < CStar)
    (hrep_ub : C_rep ≤ CStar + Δ) (hΔ : Δ ≤ c * (n : ℝ) * w_max)
    (hε : c * (w_max / w_min) ≤ ε) :
    C_rep ≤ (1 + ε) * CStar := by
  set κ : ℝ := w_max / w_min
  have hκ_pos : 0 < κ := div_pos (lt_of_lt_of_le hw_min h_le) hw_min
  have hw_eq : w_max = κ * w_min := by dsimp [κ]; field_simp [hw_min.ne']
  have h1 : c * (n : ℝ) * w_max = (c * κ) * ((n : ℝ) * w_min) := by rw [hw_eq]; ring
  have h2 : (c * κ) * ((n : ℝ) * w_min) ≤ (c * κ) * CStar :=
    mul_le_mul_of_nonneg_left hCStar_lb (mul_nonneg hc hκ_pos.le)
  have h3 : (c * κ) * CStar ≤ ε * CStar := mul_le_mul_of_nonneg_right hε hCStar_pos.le
  linarith

/-- Deterministic fallback conditioned on miss (`prop:promised-fallback`): when `0 < S`, `repair`
is always feasible, and every feasible candidate has cost at most `(1 + ε) * CStar`, `NP-HQ`
attains `(1 + ε) * CStar` with probability `1` (hence `≥ 1 - δ` and with conditional probability
`1` on any positive-probability miss event `M`). -/
theorem promised_fallback_conditioned_on_miss {Cand : Type*} [Fintype Cand]
    [MeasurableSpace Cand] [MeasurableSingletonClass Cand]
    (feasible : Cand → Bool) (repair : Cand → Cand) (cost : Cand → ℝ)
    (fallback : Cand) {S : ℕ} (hS : 0 < S) {P : Cand → ℝ} (hP : IsProbDist P)
    (hrep : ∀ b, feasible (repair b) = true)
    {ε CStar : ℝ} (hbound : ∀ x, feasible x = true → cost x ≤ (1 + ε) * CStar) :
    let μS := Measure.pi fun _ : Fin S ↦ hP.toPMF.toMeasure
    let G : Set (Fin S → Cand) :=
      {ω | feasible (nphqPick feasible repair cost fallback ω) = true ∧
        cost (nphqPick feasible repair cost fallback ω) ≤ (1 + ε) * CStar}
    μS.real G = 1 ∧
    (∑ x ∈ Finset.univ.filter (fun x ↦ feasible x = true ∧ cost x ≤ (1 + ε) * CStar),
      nphqShotOutputDist feasible repair cost fallback S hP x = 1) ∧
    (∀ δ : ℝ, 0 < δ → 1 - δ ≤ μS.real G) ∧
    (∀ M : Set (Fin S → Cand), 0 < μS.real M → μS.real (G ∩ M) / μS.real M = 1) := by
  intro μS G
  have hG_univ : G = Set.univ := by
    ext ω; have hf := (nphqPick_spec feasible repair cost hS fallback ω hrep).1
    exact iff_true_intro ⟨hf, hbound _ hf⟩
  have hμG : μS.real G = 1 := by rw [hG_univ, probReal_univ]
  refine ⟨hμG, ?_, fun _ hδ ↦ by linarith, fun M hM ↦ ?_⟩
  · rw [sum_nphqShotOutputDist_eq_measureReal]
    have hset : {ω : Fin S → Cand | nphqPick feasible repair cost fallback ω ∈
        Finset.univ.filter (fun x ↦ feasible x = true ∧ cost x ≤ (1 + ε) * CStar)} = G := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, G]
    rw [hset, hμG]
  · rw [hG_univ, Set.univ_inter, div_self hM.ne']

/-- Bounded-aspect-ratio TSP promise class `P_κ`: instances with `w_min ≤ W i j ≤ w_max` and
`0 < w_min ≤ w_max ≤ κ * w_min`. -/
def boundedAspectRatioTSP (κ : ℝ) : Set TSPInstance :=
  { I : TSPInstance | ∃ w_min w_max : ℝ,
      0 < w_min ∧ w_min ≤ w_max ∧ w_max ≤ κ * w_min ∧
      ∀ i j, w_min ≤ I.W i j ∧ I.W i j ≤ w_max }

/-- Definitional unfolding of `boundedAspectRatioTSP`. -/
lemma mem_boundedAspectRatioTSP {κ : ℝ} {I : TSPInstance} :
    I ∈ boundedAspectRatioTSP κ ↔
      ∃ w_min w_max : ℝ, 0 < w_min ∧ w_min ≤ w_max ∧ w_max ≤ κ * w_min ∧
        ∀ i j, w_min ≤ I.W i j ∧ I.W i j ≤ w_max := by rfl

private lemma tspMinFamily_optCost_bounds_of_mem {κ : ℝ} {I : TSPInstance}
    (hI : I ∈ boundedAspectRatioTSP κ) :
    ∃ w_min w_max : ℝ, 0 < w_min ∧ w_min ≤ w_max ∧ w_max ≤ κ * w_min ∧
      (∀ i j, 0 ≤ I.W i j ∧ I.W i j ≤ w_max) ∧
      (I.n : ℝ) * w_min ≤ tspMinFamily.optCost I ∧ 0 < tspMinFamily.optCost I := by
  rcases hI with ⟨w_min, w_max, hw0, hle, hκ, hW⟩
  have hopt_lb : (I.n : ℝ) * w_min ≤ tspMinFamily.optCost I := by
    rw [ConstrainedMinFamily.optCost_def]
    refine Finset.le_inf' _ _ fun x _ ↦ ?_
    change (I.n : ℝ) * w_min ≤ tspWordCost I.W x
    rw [tspWordCost_def]
    calc (I.n : ℝ) * w_min = ∑ _ : Fin I.n, w_min := by simp [Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ i : Fin I.n, I.W (x i) (x (cyclicNext i)) := Finset.sum_le_sum fun i _ ↦ (hW _ _).1
  have hn_pos : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.hn
  exact ⟨w_min, w_max, hw0, hle, hκ, fun i j ↦ ⟨hw0.le.trans (hW i j).1, (hW i j).2⟩,
    hopt_lb, (mul_pos hn_pos hw0).trans_le hopt_lb⟩

private lemma tspMinFamily_feasible_cost_le_of_mem {κ : ℝ} {I : TSPInstance}
    (hI : I ∈ boundedAspectRatioTSP κ) {x : Fin I.n → Fin I.n} :
    tspWordCost I.W x ≤ max 1 (1 + κ) * tspMinFamily.optCost I := by
  rcases tspMinFamily_optCost_bounds_of_mem hI with
    ⟨w_min, w_max, hw0, hle, hκ, hW, hopt_lb, hopt_pos⟩
  have h2 : tspWordCost I.W x ≤ tspMinFamily.optCost I + (I.n : ℝ) * w_max := by
    linarith [tspWordCost_le_of_entry_le I.W w_max (fun i j ↦ (hW i j).2) x, hopt_pos.le]
  have hmul : tspWordCost I.W x ≤ (1 + κ) * tspMinFamily.optCost I :=
    additive_repair_to_multiplicative_fallback hw0 hle zero_le_one hopt_lb hopt_pos h2
      (by ring_nf; exact le_rfl) (by simpa [one_mul] using (div_le_iff₀ hw0).mpr hκ)
  exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hopt_pos.le)

/-- Bounded-aspect-ratio TSP cost bound for `swapRepair` via
`tspTourCost_swapRepair_sub_tspOFMKernel_optCost_le` and
`additive_repair_to_multiplicative_fallback`. -/
theorem tspSwapRepair_cost_le_of_boundedAspectRatio {κ : ℝ} {I : TSPInstance}
    (hI : I ∈ boundedAspectRatioTSP κ) (x : Fin I.n → Fin I.n) :
    tspWordCost I.W (swapRepair x) ≤ max 1 (1 + κ) * tspMinFamily.optCost I := by
  rcases tspMinFamily_optCost_bounds_of_mem hI with
    ⟨w_min, w_max, hw0, hle, hκ, hW, hopt_lb, hopt_pos⟩
  have hsub := tspTourCost_swapRepair_sub_tspOFMKernel_optCost_le I.W w_max hW x
  have hopt_eq : (tspOFMKernel I.n I.W).optCost = tspMinFamily.optCost I := by
    simp only [OFMKernel.optCost_def, ConstrainedMinFamily.optCost_def, tspOFMKernel_feasible,
      tspOFMKernel_hObj, tspMinFamily]
  rw [tspTourCost_apply, hopt_eq] at hsub
  have hrep : tspWordCost I.W (swapRepair x) ≤ tspMinFamily.optCost I + 1 * (I.n : ℝ) * w_max := by
    linarith
  have hmul : tspWordCost I.W (swapRepair x) ≤ (1 + κ) * tspMinFamily.optCost I :=
    additive_repair_to_multiplicative_fallback hw0 hle zero_le_one hopt_lb hopt_pos hrep le_rfl
      (by simpa [one_mul] using (div_le_iff₀ hw0).mpr hκ)
  exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hopt_pos.le)

/-- Bounded-aspect-ratio TSP cost bound for `hungarianRepairWord` on arbitrary `n × n` Boolean
matrices `b : Fin (I.n * I.n) → Bool`. -/
theorem tspHungarianRepair_cost_le_of_boundedAspectRatio {κ : ℝ} {I : TSPInstance}
    (hI : I ∈ boundedAspectRatioTSP κ) (b : Fin (I.n * I.n) → Bool) :
    tspWordCost I.W (hungarianRepairWord (reshapeBoolMat b)) ≤
      max 1 (1 + κ) * tspMinFamily.optCost I :=
  tspMinFamily_feasible_cost_le_of_mem hI

private lemma tsp_isPromisedApproxScheme_of_repair (κ : ℝ)
    (P : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → ℝ) (hP : ∀ I, IsProbDist (P I))
    (R : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → (Fin I.n → Fin I.n))
    (hR : ∀ I b, R I b ∈ assignmentFeasible I.n)
    (shots : TSPInstance → ℕ) (hshots_pos : ∀ I, 0 < shots I)
    {C_s C_step : ℝ} {d_s r : ℕ} (hC_s : 0 < C_s) (hC_step : 0 < C_step)
    (hshots_ub : ∀ I ∈ boundedAspectRatioTSP κ, (shots I : ℝ) ≤ C_s * ((I.n : ℝ) + 1) ^ d_s)
    (perShotCost : TSPInstance → ℝ)
    (hper : ∀ I ∈ boundedAspectRatioTSP κ, perShotCost I ≤ C_step * ((I.n : ℝ) + 1) ^ r) :
    IsPromisedApproxScheme tspMinFamily (boundedAspectRatioTSP κ) (max 1 (1 + κ))
      (fun I ↦ nphqShotOutputDist (fun x ↦ decide (x ∈ assignmentFeasible I.n))
        (R I) (tspWordCost I.W) id (shots I) (hP I))
      (fun I ↦ (shots I : ℝ) * perShotCost I) := by
  rw [isPromisedApproxScheme_iff]
  refine ⟨le_max_left _ _, fun I hI ↦ ⟨isProbDist_nphqShotOutputDist _ _ _ _ _ _, fun x hx ↦ ?_⟩,
    C_s * C_step, d_s + r, mul_pos hC_s hC_step, fun I hI ↦ ?_⟩
  · exact ⟨of_decide_eq_true (nphqShotOutputDist_pos_feasible _ (R I) (tspWordCost I.W) id
      (hshots_pos I) (hP I) (fun b ↦ decide_eq_true (hR I b)) hx),
      tspMinFamily_feasible_cost_le_of_mem hI⟩
  · calc (shots I : ℝ) * perShotCost I
        ≤ (shots I : ℝ) * (C_step * ((I.n : ℝ) + 1) ^ r) :=
          mul_le_mul_of_nonneg_left (hper I hI) (Nat.cast_nonneg _)
      _ ≤ (C_s * ((I.n : ℝ) + 1) ^ d_s) * (C_step * ((I.n : ℝ) + 1) ^ r) :=
          mul_le_mul_of_nonneg_right (hshots_ub I hI) (by positivity)
      _ = C_s * C_step * ((tspMinFamily.size I : ℝ) + 1) ^ (d_s + r) := by
          dsimp [tspMinFamily]; rw [pow_add]; ring

/-- Promised bounded-error `NP-HQ` approximation scheme (`def:bounded-approx`,
`prop:promised-fallback`) on `boundedAspectRatioTSP κ` using `O(n)` `swapRepair`. -/
theorem tsp_swapRepair_isPromisedApproxScheme (κ : ℝ)
    (P : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → ℝ) (hP : ∀ I, IsProbDist (P I))
    (shots : TSPInstance → ℕ) (hshots_pos : ∀ I, 0 < shots I)
    {C_s C_step : ℝ} {d_s r : ℕ} (hC_s : 0 < C_s) (hC_step : 0 < C_step)
    (hshots_ub : ∀ I ∈ boundedAspectRatioTSP κ, (shots I : ℝ) ≤ C_s * ((I.n : ℝ) + 1) ^ d_s)
    (perShotCost : TSPInstance → ℝ)
    (hper : ∀ I ∈ boundedAspectRatioTSP κ, perShotCost I ≤ C_step * ((I.n : ℝ) + 1) ^ r) :
    let R : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → (Fin I.n → Fin I.n) :=
      fun _ x ↦ (swapRepair x : Fin _ → Fin _)
    let outDist : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → ℝ :=
      fun I ↦ nphqShotOutputDist (fun x ↦ decide (x ∈ assignmentFeasible I.n))
        (R I) (tspWordCost I.W) id (shots I) (hP I)
    let runtime : TSPInstance → ℝ := fun I ↦ (shots I : ℝ) * perShotCost I
    IsPromisedApproxScheme tspMinFamily (boundedAspectRatioTSP κ) (max 1 (1 + κ))
      outDist runtime ∧
    (∀ I : TSPInstance, ∀ x : Fin I.n → Fin I.n, swapRepairSteps x ≤ 3 * I.n) :=
  ⟨tsp_isPromisedApproxScheme_of_repair κ P hP (fun _ x ↦ swapRepair x)
      (fun _ b ↦ mem_assignmentFeasible.mpr (swapRepair b).injective)
      shots hshots_pos hC_s hC_step hshots_ub perShotCost hper, fun _ x ↦ swapRepairSteps_le x⟩

/-- Promised bounded-error `NP-HQ` approximation scheme (`def:bounded-approx`,
`prop:promised-fallback`) on `boundedAspectRatioTSP κ` using `O(n^3)` `hungarianRepairWord`. -/
theorem tsp_hungarian_isPromisedApproxScheme (κ : ℝ)
    (P : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → ℝ) (hP : ∀ I, IsProbDist (P I))
    (shots : TSPInstance → ℕ) (hshots_pos : ∀ I, 0 < shots I)
    {C_s C_step : ℝ} {d_s r : ℕ} (hC_s : 0 < C_s) (hC_step : 0 < C_step)
    (hshots_ub : ∀ I ∈ boundedAspectRatioTSP κ, (shots I : ℝ) ≤ C_s * ((I.n : ℝ) + 1) ^ d_s)
    (perShotCost : TSPInstance → ℝ)
    (hper : ∀ I ∈ boundedAspectRatioTSP κ, perShotCost I ≤ C_step * ((I.n : ℝ) + 1) ^ r) :
    let outDist : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → ℝ :=
      fun I ↦ nphqShotOutputDist (fun x ↦ decide (x ∈ assignmentFeasible I.n))
        (tspHungarianRepair (n := I.n)) (tspWordCost I.W) id (shots I) (hP I)
    let runtime : TSPInstance → ℝ := fun I ↦ (shots I : ℝ) * perShotCost I
    IsPromisedApproxScheme tspMinFamily (boundedAspectRatioTSP κ) (max 1 (1 + κ))
      outDist runtime ∧
    (∀ I : TSPInstance, ∀ b : Fin (I.n * I.n) → Bool,
      hungarianRepairSteps (reshapeBoolMat b) ≤ 7 * I.n ^ 3) :=
  ⟨tsp_isPromisedApproxScheme_of_repair κ P hP (fun I ↦ tspHungarianRepair (n := I.n))
      (fun _ b ↦ tspHungarianRepair_mem_feasible b)
      shots hshots_pos hC_s hC_step hshots_ub perShotCost hper,
    fun _ b ↦ hungarianRepairSteps_le (reshapeBoolMat b)⟩

end PromisedFallback

/-! ### Section 5: Chen--Cotler--Huang--Li NISQ Oracle Model -/

section NISQModel

private def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0
private def fin2ToBool (a : Fin 2) : Bool := a == 1
private lemma fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by cases b <;> rfl
private lemma boolToFin2_fin2ToBool (a : Fin 2) : boolToFin2 (fin2ToBool a) = a := by
  fin_cases a <;> rfl
private def boolPairToFin4 (b₁ b₂ : Bool) : Fin 4 :=
  ⟨(if b₁ then 2 else 0) + (if b₂ then 1 else 0), by cases b₁ <;> cases b₂ <;> decide⟩
private def fin4ToBoolFst (a : Fin 4) : Bool := decide (2 ≤ a.1)
private def fin4ToBoolSnd (a : Fin 4) : Bool := decide (a.1 % 2 = 1)
private lemma fin4ToBool_boolPair (b₁ b₂ : Bool) :
    fin4ToBoolFst (boolPairToFin4 b₁ b₂) = b₁ ∧ fin4ToBoolSnd (boolPairToFin4 b₁ b₂) = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolPairToFin4, fin4ToBoolFst, fin4ToBoolSnd]
private lemma boolPair_fin4ToBool (a : Fin 4) :
    boolPairToFin4 (fin4ToBoolFst a) (fin4ToBoolSnd a) = a := by fin_cases a <;> rfl

/-- Splitting equivalence isolating qubit `q : Fin N` as a `Fin 2` factor. -/
def qubitSplitOneEquiv {N : ℕ} (q : Fin N) :
    (Fin N → Bool) ≃ Fin 2 × ({k : Fin N // k ≠ q} → Bool) where
  toFun x := (boolToFin2 (x q), fun k ↦ x k.1)
  invFun p i := if h : i = q then fin2ToBool p.1 else p.2 ⟨i, h⟩
  left_inv x := by ext i; by_cases h : i = q <;> simp [h, fin2ToBool_boolToFin2]
  right_inv p := by
    rcases p with ⟨a, rest⟩
    ext1
    · simp [boolToFin2_fin2ToBool]
    · funext ⟨k, hk⟩; simp [hk]

/-- Splitting equivalence isolating two distinct qubits `q₁ ≠ q₂` as a `Fin 4` factor. -/
def qubitSplitTwoEquiv {N : ℕ} {q₁ q₂ : Fin N} (hq : q₁ ≠ q₂) :
    (Fin N → Bool) ≃ Fin 4 × ({k : Fin N // k ≠ q₁ ∧ k ≠ q₂} → Bool) where
  toFun x := (boolPairToFin4 (x q₁) (x q₂), fun k ↦ x k.1)
  invFun p i :=
    if h₁ : i = q₁ then fin4ToBoolFst p.1
    else if h₂ : i = q₂ then fin4ToBoolSnd p.1
    else p.2 ⟨i, h₁, h₂⟩
  left_inv x := by
    ext i
    by_cases h₁ : i = q₁
    · subst h₁; simp [(fin4ToBool_boolPair (x i) (x q₂)).1]
    · by_cases h₂ : i = q₂
      · subst h₂; simp [h₁, (fin4ToBool_boolPair (x q₁) (x i)).2]
      · simp [h₁, h₂]
  right_inv p := by
    rcases p with ⟨a, rest⟩
    ext1
    · simp [hq.symm, boolPair_fin4ToBool]
    · funext ⟨k, hk₁, hk₂⟩; simp [hk₁, hk₂]

/-- Conjugation of a matrix superoperator by an index equivalence `e : γ ≃ δ`. -/
def conjEquivSuperop {γ δ : Type*} (e : γ ≃ δ)
    (Ψ : Module.End ℂ (Matrix δ δ ℂ)) : Module.End ℂ (Matrix γ γ ℂ) where
  toFun X := (Ψ (X.submatrix e.symm e.symm)).submatrix e e
  map_add' X Y := by
    have h : (X + Y).submatrix e.symm e.symm =
        X.submatrix e.symm e.symm + Y.submatrix e.symm e.symm := by ext i j; rfl
    rw [h, map_add]; ext i j; rfl
  map_smul' c X := by
    have h : (c • X).submatrix e.symm e.symm = c • X.submatrix e.symm e.symm := by ext i j; rfl
    rw [h, map_smul, RingHom.id_apply]; ext i j; rfl

/-- Pointwise evaluation of `conjEquivSuperop`. -/
@[simp]
lemma conjEquivSuperop_apply {γ δ : Type*} (e : γ ≃ δ)
    (Ψ : Module.End ℂ (Matrix δ δ ℂ)) (X : Matrix γ γ ℂ) :
    conjEquivSuperop e Ψ X = (Ψ (X.submatrix e.symm e.symm)).submatrix e e := by rfl

private lemma isCPTP_conjEquivSuperop {γ δ : Type*} [Fintype γ] [Fintype δ] (e : γ ≃ δ)
    {Ψ : Module.End ℂ (Matrix δ δ ℂ)} (hΨ : Matrix.IsCPTP Ψ) :
    Matrix.IsCPTP (conjEquivSuperop e Ψ) := by
  classical
  refine ⟨?_, fun X ↦ ?_⟩
  · obtain ⟨L, hL⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus Ψ).mp hΨ.1
    refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
      (fun s ↦ (L s).submatrix e e) fun X ↦ ?_
    have hX : X = (X.submatrix e.symm e.symm).submatrix e e := by ext i j; simp
    have hsum : (∑ s, L s * X.submatrix e.symm e.symm * (L s)ᴴ).submatrix e e =
        ∑ s, (L s * X.submatrix e.symm e.symm * (L s)ᴴ).submatrix e e := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    rw [conjEquivSuperop_apply, hL, hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_rhs => rw [hX]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv (L s) _ e e e,
      Matrix.submatrix_mul_equiv (L s * X.submatrix e.symm e.symm) (L s)ᴴ e e e]
  · simp only [conjEquivSuperop_apply, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    calc ∑ x : γ, Ψ (X.submatrix e.symm e.symm) (e x) (e x)
        = (Ψ (X.submatrix e.symm e.symm)).trace :=
          Equiv.sum_comp e (fun y ↦ Ψ (X.submatrix e.symm e.symm) y y)
      _ = (X.submatrix e.symm e.symm).trace := hΨ.2 _
      _ = X.trace := Equiv.sum_comp e.symm (fun y ↦ X y y)

private lemma diamondNorm_conjEquivSuperop_le {γ δ : Type*} [Fintype γ] [Fintype δ] (e : γ ≃ δ)
    (Ψ : Module.End ℂ (Matrix δ δ ℂ)) :
    diamondNorm (conjEquivSuperop e Ψ) ≤ diamondNorm Ψ := by
  rw [diamondNorm_def]; refine Real.sSup_le ?_ (diamondNorm_nonneg Ψ)
  rintro r ⟨k, X, hX, rfl⟩
  let eProd : (γ × Fin k) ≃ (δ × Fin k) := Equiv.prodCongr e (Equiv.refl (Fin k))
  let X' : Matrix (δ × Fin k) (δ × Fin k) ℂ := X.submatrix eProd.symm eProd.symm
  have hX' : X'.traceNorm ≤ 1 := by rwa [Matrix.traceNorm_submatrix_equiv eProd.symm eProd.symm X]
  have hkron : (kronIdSuperop (conjEquivSuperop e Ψ) X).submatrix eProd.symm eProd.symm =
      kronIdSuperop Ψ X' := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.submatrix_apply, kronIdSuperop_apply, conjEquivSuperop_apply, eProd,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply, Equiv.apply_symm_apply]
    congr 1
  rw [← Matrix.traceNorm_submatrix_equiv eProd.symm eProd.symm _, hkron, diamondNorm_def]
  exact le_csSup (bddAbove_diamondNorm_set Ψ) ⟨k, X', hX', rfl⟩

private lemma diamondNorm_kronIdSuperop_le {α β : Type*} [Fintype α] [Fintype β]
    (Φ : Module.End ℂ (Matrix α α ℂ)) :
    diamondNorm (kronIdSuperop (k := β) Φ) ≤ diamondNorm Φ := by
  rw [diamondNorm_def]; refine Real.sSup_le ?_ (diamondNorm_nonneg Φ)
  rintro r ⟨k, X, hX, rfl⟩
  let eAssoc : ((α × β) × Fin k) ≃ (α × (β × Fin k)) := Equiv.prodAssoc α β (Fin k)
  let X' : Matrix (α × (β × Fin k)) (α × (β × Fin k)) ℂ := X.submatrix eAssoc.symm eAssoc.symm
  have hX' : X'.traceNorm ≤ 1 := by rwa [Matrix.traceNorm_submatrix_equiv eAssoc.symm eAssoc.symm X]
  have hkron : (kronIdSuperop (kronIdSuperop (k := β) Φ) X).submatrix eAssoc.symm eAssoc.symm =
      kronIdSuperop Φ X' := by
    ext ⟨p₁, ⟨p₂, p₃⟩⟩ ⟨q₁, ⟨q₂, q₃⟩⟩
    simp only [Matrix.submatrix_apply, kronIdSuperop_apply, eAssoc, Equiv.prodAssoc_symm_apply]
    congr 1
  rw [← Matrix.traceNorm_submatrix_equiv eAssoc.symm eAssoc.symm _, hkron]
  exact (kronIdSuperop_traceNorm_le_diamondNorm_mul Φ X').trans
    (mul_le_of_le_one_right (diamondNorm_nonneg Φ) hX')

/-- Embedding of a 1-qubit superoperator on qubit `q : Fin N` into `Fin N → Bool`. -/
def embedChannelOneQubit {N : ℕ} (q : Fin N)
    (Φ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    Module.End ℂ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  conjEquivSuperop (qubitSplitOneEquiv q) (kronIdSuperop Φ)

/-- Embedding of a 2-qubit superoperator on distinct qubits `q₁ ≠ q₂` into `Fin N → Bool`. -/
def embedChannelTwoQubit {N : ℕ} {q₁ q₂ : Fin N} (hq : q₁ ≠ q₂)
    (Φ : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)) :
    Module.End ℂ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  conjEquivSuperop (qubitSplitTwoEquiv hq) (kronIdSuperop Φ)

/-- Elementary 1- or 2-qubit unitary gate acting on an `N`-qubit register. -/
inductive NISQGate (N : ℕ) : Type
  /-- Single-qubit unitary gate acting on qubit `q : Fin N`. -/
  | oneQubit (q : Fin N) (U : Matrix (Fin 2) (Fin 2) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  /-- Two-qubit unitary gate acting on distinct qubits `q₁ ≠ q₂`. -/
  | twoQubit (q₁ q₂ : Fin N) (hq : q₁ ≠ q₂) (U : Matrix (Fin 4) (Fin 4) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ)

/-- Ideal CPTP unitary channel of a `NISQGate`. -/
def NISQGate.idealChannel {N : ℕ} :
    NISQGate N → Module.End ℂ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
  | .oneQubit q U _ => embedChannelOneQubit q (unitaryChannel U)
  | .twoQubit _ _ hq U _ => embedChannelTwoQubit hq (unitaryChannel U)

/-- Noisy channel of a `NISQGate`: the ideal 1- or 2-qubit unitary gate followed by local
depolarizing noise at rate `η`. -/
noncomputable def NISQGate.noisyChannel {N : ℕ} (η : ℝ) :
    NISQGate N → Module.End ℂ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
  | .oneQubit q U _ =>
      embedChannelOneQubit q (depolarizingChannel (Fin 2) η ∘ₗ unitaryChannel U)
  | .twoQubit _ _ hq U _ =>
      embedChannelTwoQubit hq (depolarizingChannel (Fin 4) η ∘ₗ unitaryChannel U)

/-- Every `NISQGate.idealChannel` is CPTP. -/
theorem isCPTP_nisqGate_idealChannel {N : ℕ} (g : NISQGate N) : Matrix.IsCPTP g.idealChannel := by
  cases g with
  | oneQubit _ _ hU => exact isCPTP_conjEquivSuperop _ (IsCPTP.kronId (isCPTP_unitaryChannel hU))
  | twoQubit _ _ _ _ hU =>
      exact isCPTP_conjEquivSuperop _ (IsCPTP.kronId (isCPTP_unitaryChannel hU))

/-- Every `NISQGate.noisyChannel η` is CPTP for `η ∈ [0, 1]`. -/
theorem isCPTP_nisqGate_noisyChannel {N : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (g : NISQGate N) : Matrix.IsCPTP (g.noisyChannel η) := by
  cases g with
  | oneQubit _ _ hU =>
      exact isCPTP_conjEquivSuperop _ <| IsCPTP.kronId <|
        (isCPTP_depolarizingChannel (Fin 2) hη0 hη1).comp (isCPTP_unitaryChannel hU)
  | twoQubit _ _ _ _ hU =>
      exact isCPTP_conjEquivSuperop _ <| IsCPTP.kronId <|
        (isCPTP_depolarizingChannel (Fin 4) hη0 hη1).comp (isCPTP_unitaryChannel hU)

/-- Diamond-norm error per noisy gate is at most `2 * η` for `η ≥ 0`. -/
theorem diamondNorm_nisqGate_noisy_sub_ideal_le {N : ℕ} {η : ℝ} (hη : 0 ≤ η) (g : NISQGate N) :
    diamondNorm (g.noisyChannel η - g.idealChannel) ≤ 2 * η := by
  cases g with
  | oneQubit q U hU =>
      have hdiff : (NISQGate.oneQubit q U hU).noisyChannel η -
          (NISQGate.oneQubit q U hU).idealChannel = conjEquivSuperop (qubitSplitOneEquiv q)
            (kronIdSuperop
              ((depolarizingChannel (Fin 2) η - LinearMap.id) ∘ₗ unitaryChannel U)) := by
        ext X i j; simp [NISQGate.noisyChannel, NISQGate.idealChannel, embedChannelOneQubit]
      rw [hdiff]
      refine (diamondNorm_conjEquivSuperop_le _ _).trans ((diamondNorm_kronIdSuperop_le _).trans ?_)
      have hcomp := diamondNorm_comp_le_of_isCPTP_right
        (depolarizingChannel (Fin 2) η - LinearMap.id) (isCPTP_unitaryChannel hU)
      have hdep := half_diamondNorm_depolarizingChannel_sub_id (Fin 2) hη
      rw [Fintype.card_fin] at hdep; linarith
  | twoQubit q₁ q₂ hq U hU =>
      have hdiff : (NISQGate.twoQubit q₁ q₂ hq U hU).noisyChannel η -
          (NISQGate.twoQubit q₁ q₂ hq U hU).idealChannel = conjEquivSuperop (qubitSplitTwoEquiv hq)
            (kronIdSuperop
              ((depolarizingChannel (Fin 4) η - LinearMap.id) ∘ₗ unitaryChannel U)) := by
        ext X i j; simp [NISQGate.noisyChannel, NISQGate.idealChannel, embedChannelTwoQubit]
      rw [hdiff]
      refine (diamondNorm_conjEquivSuperop_le _ _).trans ((diamondNorm_kronIdSuperop_le _).trans ?_)
      have hcomp := diamondNorm_comp_le_of_isCPTP_right
        (depolarizingChannel (Fin 4) η - LinearMap.id) (isCPTP_unitaryChannel hU)
      have hdep := half_diamondNorm_depolarizingChannel_fin_four_le hη; linarith

/-- Initial all-zero density matrix `|0⟩⟨0|^{⊗ N}` on `N` qubits. -/
def zeroStateDensity (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.single (fun _ : Fin N ↦ false) (fun _ : Fin N ↦ false) (1 : ℂ)

/-- `zeroStateDensity N` is a valid density matrix. -/
theorem isDensityMatrix_zeroStateDensity (N : ℕ) : (zeroStateDensity N).IsDensityMatrix := by
  classical
  let z₀ : Fin N → Bool := fun _ ↦ false
  have hdiag : zeroStateDensity N = Matrix.diagonal (fun x ↦ if x = z₀ then (1 : ℂ) else 0) := by
    ext x y; by_cases hx : x = z₀ <;> by_cases hy : y = z₀ <;>
      simp [zeroStateDensity, z₀, Matrix.single_apply, Matrix.diagonal_apply, hx, hy] <;> grind
  have hpsd : (zeroStateDensity N).PosSemidef := by
    rw [hdiag]; exact Matrix.PosSemidef.diagonal fun _ ↦ by split_ifs <;> simp
  exact isDensityMatrix_iff.mpr ⟨hpsd, by simp [zeroStateDensity, Matrix.trace]⟩

/-- Chen--Cotler--Huang--Li NISQ oracle model (`main.tex:1968-1976`): polynomial qubit count
`N(I)`, polynomial-length sequence of 1- and 2-qubit unitary gates followed by local depolarizing
channels of rate `η ∈ [0, 1]` applied to `zeroStateDensity N`, computational-basis measurement
`measProbDist`, and polynomial classical queries and post-processing returning feasible
solutions. -/
def IsNISQSolvableModel {ι : Type*} (F : ConstrainedMinFamily ι) (η : ℝ)
    (outDist : ∀ I, F.Cand I → ℝ) : Prop :=
  0 ≤ η ∧ η ≤ 1 ∧ ∃ (numQubits numGates numQueries postOps : ι → ℕ)
    (gates : ∀ I, Fin (numGates I) → NISQGate (numQubits I))
    (postProc : ∀ I, (Fin (numQueries I) → (Fin (numQubits I) → Bool)) → F.Cand I)
    (C_q C_g C_s C_c : ℝ) (d_q d_g d_s d_c : ℕ), 0 < C_q ∧ 0 < C_g ∧ 0 < C_s ∧ 0 < C_c ∧
    (∀ I, (numQubits I : ℝ) ≤ C_q * ((F.size I : ℝ) + 1) ^ d_q) ∧
    (∀ I, (numGates I : ℝ) ≤ C_g * ((F.size I : ℝ) + 1) ^ d_g) ∧
    (∀ I, 1 ≤ numQueries I ∧ (numQueries I : ℝ) ≤ C_s * ((F.size I : ℝ) + 1) ^ d_s) ∧
    (∀ I, (postOps I : ℝ) ≤ (numQueries I : ℝ) * (C_c * ((F.size I : ℝ) + 1) ^ d_c)) ∧
    (∀ I samples, postProc I samples ∈ F.feasible I) ∧ ∀ I,
      let P_dev := measProbDist <|
        seqSuperop (fun j ↦ (gates I j).noisyChannel η) (zeroStateDensity (numQubits I))
      ∃ hP_dev : IsProbDist P_dev, outDist I = fun x ↦
        (Measure.pi fun _ : Fin (numQueries I) ↦ hP_dev.toPMF.toMeasure).real
          {ω | postProc I ω = x}

/-- Definitional unfolding of `IsNISQSolvableModel`. -/
lemma isNISQSolvableModel_iff {ι : Type*} {F : ConstrainedMinFamily ι} {η : ℝ}
    {outDist : ∀ I, F.Cand I → ℝ} :
    IsNISQSolvableModel F η outDist ↔ 0 ≤ η ∧ η ≤ 1 ∧
      ∃ (numQubits numGates numQueries postOps : ι → ℕ)
        (gates : ∀ I, Fin (numGates I) → NISQGate (numQubits I))
        (postProc : ∀ I, (Fin (numQueries I) → (Fin (numQubits I) → Bool)) → F.Cand I)
        (C_q C_g C_s C_c : ℝ) (d_q d_g d_s d_c : ℕ), 0 < C_q ∧ 0 < C_g ∧ 0 < C_s ∧ 0 < C_c ∧
        (∀ I, (numQubits I : ℝ) ≤ C_q * ((F.size I : ℝ) + 1) ^ d_q) ∧
        (∀ I, (numGates I : ℝ) ≤ C_g * ((F.size I : ℝ) + 1) ^ d_g) ∧
        (∀ I, 1 ≤ numQueries I ∧ (numQueries I : ℝ) ≤ C_s * ((F.size I : ℝ) + 1) ^ d_s) ∧
        (∀ I, (postOps I : ℝ) ≤ (numQueries I : ℝ) * (C_c * ((F.size I : ℝ) + 1) ^ d_c)) ∧
        (∀ I samples, postProc I samples ∈ F.feasible I) ∧ ∀ I,
          let P_dev := measProbDist <|
            seqSuperop (fun j ↦ (gates I j).noisyChannel η) (zeroStateDensity (numQubits I))
          ∃ hP_dev : IsProbDist P_dev, outDist I = fun x ↦
            (Measure.pi fun _ : Fin (numQueries I) ↦ hP_dev.toPMF.toMeasure).real
              {ω | postProc I ω = x} := by rfl

private noncomputable def diagPhaseMat {d : ℕ} (φ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun a ↦ Complex.exp (-Complex.I * (φ a : ℂ))
private lemma diagPhaseMat_mem_unitaryGroup {d : ℕ} (φ : Fin d → ℝ) :
    diagPhaseMat φ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, diagPhaseMat, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hre : (-Complex.I * (φ a : ℂ)) + starRingEnd ℂ (-Complex.I * (φ a : ℂ)) = 0 := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hre, Complex.exp_zero]
private def twoQubitXYGenMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
private lemma twoQubitXYGenMat_isHermitian : twoQubitXYGenMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoQubitXYGenMat]
private noncomputable def twoQubitXYMat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  NormedSpace.exp (-(Complex.I * (θ : ℂ)) • twoQubitXYGenMat)
private lemma twoQubitXYMat_mem_unitaryGroup (θ : ℝ) :
    twoQubitXYMat θ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [twoQubitXYMat]
  let A : Matrix (Fin 4) (Fin 4) ℂ := -(Complex.I * (θ : ℂ)) • twoQubitXYGenMat
  have hskew : Aᴴ = -A := by
    simp only [A, Matrix.conjTranspose_smul, star_neg, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, twoQubitXYGenMat_isHermitian.eq]
    have hs : (θ : ℂ) * -Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    rw [hs, neg_smul]
  simpa only [one_smul] using Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hskew 1
private def ltPairList (n : ℕ) : List (Fin n × Fin n) :=
  ((Finset.univ.filter fun k : Fin (n * n) ↦
      (finProdFinEquiv.symm k).1 < (finProdFinEquiv.symm k).2).sort (· ≤ ·)).map
    finProdFinEquiv.symm
private lemma ltPairList_spec {n : ℕ} {p : Fin n × Fin n} (hp : p ∈ ltPairList n) : p.1 < p.2 := by
  rw [ltPairList, List.mem_map] at hp; rcases hp with ⟨k, hk, rfl⟩
  exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp hk)).2
private lemma two_mul_ltPairList_length_le (n : ℕ) : 2 * (ltPairList n).length ≤ n * n := by
  rw [ltPairList, List.length_map, Finset.length_sort]
  let s₁ := Finset.univ.filter fun k : Fin (n * n) ↦
    (finProdFinEquiv.symm k).1 < (finProdFinEquiv.symm k).2
  let s₂ := Finset.univ.filter fun k : Fin (n * n) ↦
    (finProdFinEquiv.symm k).2 < (finProdFinEquiv.symm k).1
  have hcard : s₁.card = s₂.card := by
    refine Finset.card_bij (fun k _ ↦ finProdFinEquiv (finProdFinEquiv.symm k).swap)
      (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, by simpa using hk.2⟩
    · have h1 := congrArg finProdFinEquiv.symm h; simp only [Equiv.symm_apply_apply] at h1
      exact finProdFinEquiv.symm.injective (Prod.swap_injective h1)
    · refine ⟨finProdFinEquiv (finProdFinEquiv.symm k).swap, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, ?_⟩
      simp only [Equiv.symm_apply_apply, Prod.swap_swap, Equiv.apply_symm_apply]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun k h₁ h₂ ↦
    lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hunion : (s₁ ∪ s₂).card ≤ n * n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n * n))
  rw [Finset.card_union_of_disjoint hdisj, ← hcard, ← two_mul] at hunion; exact hunion

/-- Single CE--QAOA TSP layer decomposed into 1- and 2-qubit `NISQGate`s. -/
noncomputable def tspLayerGates (I : TSPInstance) (β_r γ_r : ℝ) :
    List (NISQGate (I.n * I.n)) :=
  let oneQ : List (NISQGate (I.n * I.n)) :=
    (List.finRange (I.n * I.n)).map fun q ↦
      let ij := finProdFinEquiv.symm q
      NISQGate.oneQubit q (diagPhaseMat fun a ↦ if a = 0 then 0 else γ_r * I.W ij.1 ij.2)
        (diagPhaseMat_mem_unitaryGroup _)
  let colZZ : List (NISQGate (I.n * I.n)) :=
    (List.finRange I.n).flatMap fun j ↦
      (ltPairList I.n).attach.map fun ⟨⟨i₁, i₂⟩, hp⟩ ↦
        NISQGate.twoQubit (finProdFinEquiv (i₁, j)) (finProdFinEquiv (i₂, j))
          (fun h ↦ (ltPairList_spec hp).ne (congrArg Prod.fst (finProdFinEquiv.injective h)))
          (diagPhaseMat fun a ↦ if a = 3 then γ_r else 0) (diagPhaseMat_mem_unitaryGroup _)
  let blkXY : List (NISQGate (I.n * I.n)) :=
    (List.finRange I.n).flatMap fun b ↦
      (ltPairList I.n).attach.map fun ⟨⟨u, v⟩, hp⟩ ↦
        NISQGate.twoQubit (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v))
          (fun h ↦ (ltPairList_spec hp).ne (congrArg Prod.snd (finProdFinEquiv.injective h)))
          (twoQubitXYMat β_r) (twoQubitXYMat_mem_unitaryGroup _)
  oneQ ++ colZZ ++ blkXY

private lemma tspLayerGates_length_le (I : TSPInstance) (β_r γ_r : ℝ) :
    (tspLayerGates I β_r γ_r).length ≤ I.n ^ 3 + I.n ^ 2 := by
  dsimp [tspLayerGates]
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap,
    List.length_attach, List.map_const', List.sum_replicate, smul_eq_mul]
  have hmul : 2 * (I.n * (ltPairList I.n).length) ≤ I.n ^ 3 := by
    calc 2 * (I.n * (ltPairList I.n).length) = I.n * (2 * (ltPairList I.n).length) := by ring
      _ ≤ I.n * (I.n * I.n) := Nat.mul_le_mul_left I.n (two_mul_ltPairList_length_le I.n)
      _ = I.n ^ 3 := by ring
  nlinarith [sq I.n]

/-- Full `p`-layer CE--QAOA TSP gate sequence as `NISQGate`s on `n^2` qubits. -/
noncomputable def tspCircuitGateList (I : TSPInstance) {p : ℕ}
    (β γ : Fin p → ℝ) : List (NISQGate (I.n * I.n)) :=
  ((List.finRange p).map fun r ↦ tspLayerGates I (β r) (γ r)).flatten

private lemma tspCircuitGateList_length_le (I : TSPInstance) {p : ℕ} (β γ : Fin p → ℝ) :
    (tspCircuitGateList I β γ).length ≤ p * (I.n ^ 3 + I.n ^ 2) := by
  rw [tspCircuitGateList, List.length_flatten, List.map_map]
  have h : ∀ l : List (Fin p),
      (l.map (List.length ∘ fun r ↦ tspLayerGates I (β r) (γ r))).sum ≤
        l.length * (I.n ^ 3 + I.n ^ 2) := by
    intro l; induction l with
    | nil => simp
    | cons r rs ih =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons,
          Nat.succ_mul]
        linarith [tspLayerGates_length_le I (β r) (γ r)]
  simpa using h (List.finRange p)

/-- **NISQ-solvability of CE--QAOA / NP-HQ (`cor:ehqc-in-nisq`, `main.tex:1983-1988`)**: for every
constant depth `p : ℕ`, local depolarizing rate `η ∈ [0, 1]`, confidence `δ ∈ (0, 1)`, and
constants `c > 0`, `k : ℕ`, the CE--QAOA / NP-HQ TSP pipeline fits the Chen--Cotler--Huang--Li
NISQ oracle model on `n^2` one-hot qubits with `≤ p * (n^3 + n^2)` 1- and 2-qubit gates, `≤ p * n`
parallel exchange rounds, `S` oracle queries, and `≤ S * (7 * n^3 + 2 * n^2)` classical
post-processing operations. -/
theorem cor_ehqc_in_nisq (p k : ℕ) (β γ : TSPInstance → Fin p → ℝ)
    {η δ c : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c) :
    let S : TSPInstance → ℕ := fun I ↦ nphqShotBudget c (k : ℝ) I.n δ
    let gatesList : ∀ I : TSPInstance, List (NISQGate (I.n * I.n)) :=
      fun I ↦ tspCircuitGateList I (β I) (γ I)
    let postProc : ∀ I : TSPInstance,
        (Fin (S I) → (Fin (I.n * I.n) → Bool)) → (Fin I.n → Fin I.n) :=
      fun I samples ↦ nphqPick (fun x ↦ decide (x ∈ assignmentFeasible I.n))
        (tspHungarianRepair (n := I.n)) (tspWordCost I.W) id
        (fun s ↦ hungarianRepairWord (reshapeBoolMat (samples s)))
    let P_dev : ∀ I : TSPInstance, (Fin (I.n * I.n) → Bool) → ℝ :=
      fun I ↦ measProbDist (seqSuperop (fun j : Fin (gatesList I).length ↦
        ((gatesList I).get j).noisyChannel η) (zeroStateDensity (I.n * I.n)))
    let hP_dev : ∀ I : TSPInstance, IsProbDist (P_dev I) := fun I ↦
      isProbDist_measProbDist_of_isDensityMatrix (IsCPTP.isDensityMatrix
        (isCPTP_seqSuperop fun j ↦ isCPTP_nisqGate_noisyChannel hη0 hη1 ((gatesList I).get j))
        (isDensityMatrix_zeroStateDensity (I.n * I.n)))
    let outDist : ∀ I : TSPInstance, (Fin I.n → Fin I.n) → ℝ :=
      fun I x ↦ (Measure.pi fun _ : Fin (S I) ↦ (hP_dev I).toPMF.toMeasure).real
        {ω | postProc I ω = x}
    IsNISQSolvableModel tspMinFamily η outDist ∧
    (∀ I : TSPInstance, I.n * I.n ≤ I.n ^ 2) ∧
    (∀ I : TSPInstance, (gatesList I).length ≤ p * (I.n ^ 3 + I.n ^ 2)) ∧
    (∀ I : TSPInstance, ∃ (kCol : ℕ) (col : (⊤ : SimpleGraph (Fin I.n)).EdgeLabeling (Fin kCol)),
      (⊤ : SimpleGraph (Fin I.n)).IsProperEdgeColoring col ∧ kCol ≤ I.n ∧ p * kCol ≤ p * I.n) ∧
    (∀ I : TSPInstance, ∀ samples : Fin (S I) → (Fin (I.n * I.n) → Bool),
      ∑ s : Fin (S I), (I.n ^ 2 + hungarianRepairSteps (reshapeBoolMat (samples s)) + I.n ^ 2) ≤
        S I * (7 * I.n ^ 3 + 2 * I.n ^ 2)) := by
  intro S gatesList postProc P_dev hP_dev outDist
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hS_ub : ∀ I : TSPInstance, (S I : ℝ) ≤
      (max c⁻¹ 1 * (Real.log (1 / δ) + 1)) * ((tspMinFamily.size I : ℝ) + 1) ^ k := fun I ↦ by
    have hb := nphqShotBudget_le hc (Nat.cast_nonneg k) I.n hδ0 hδ1
    simp only [Nat.ceil_natCast] at hb
    refine hb.trans_eq ?_; dsimp [tspMinFamily]; ring
  have hnisq : IsNISQSolvableModel tspMinFamily η outDist := by
    rw [isNISQSolvableModel_iff]
    refine ⟨hη0, hη1, fun I ↦ I.n * I.n, fun I ↦ (gatesList I).length, S,
      fun I ↦ S I * (7 * I.n ^ 3 + 2 * I.n ^ 2), fun I j ↦ (gatesList I).get j, postProc,
      1, (p : ℝ) + 1, max c⁻¹ 1 * (Real.log (1 / δ) + 1), 9, 2, 3, k, 3,
      zero_lt_one, by positivity, by positivity, by norm_num,
      fun I ↦ ?_, fun I ↦ ?_, fun I ↦ ⟨one_le_nphqShotBudget c k I.n δ, hS_ub I⟩,
      fun I ↦ ?_, fun I samples ↦ ?_, fun I ↦ ⟨hP_dev I, rfl⟩⟩
    · push_cast; have hn_nn : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hglen : ((gatesList I).length : ℝ) ≤ (p : ℝ) * ((I.n : ℝ) ^ 3 + (I.n : ℝ) ^ 2) := by
        exact_mod_cast tspCircuitGateList_length_le I (β I) (γ I)
      have hn_nn : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      have hpow : (I.n : ℝ) ^ 3 + (I.n : ℝ) ^ 2 ≤ ((I.n : ℝ) + 1) ^ 3 := by nlinarith
      dsimp [tspMinFamily]; nlinarith
    · push_cast
      have hn_nn : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _
      have h72 : 7 * (I.n : ℝ) ^ 3 + 2 * (I.n : ℝ) ^ 2 ≤ 9 * ((I.n : ℝ) + 1) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_left h72 (Nat.cast_nonneg _)
    · exact of_decide_eq_true (nphqPick_spec (fun x ↦ decide (x ∈ assignmentFeasible I.n))
        (tspHungarianRepair (n := I.n)) (tspWordCost I.W) (one_le_nphqShotBudget c k I.n δ) id _
        (fun b ↦ decide_eq_true (tspHungarianRepair_mem_feasible b))).1
  refine ⟨hnisq, fun I ↦ by rw [sq], fun I ↦ tspCircuitGateList_length_le I (β I) (γ I),
    fun I ↦ ?_, fun I samples ↦ ?_⟩
  · obtain ⟨kCol, col, hcol, hk_le⟩ := exists_parallel_exchange_schedule I.n I.hn
    exact ⟨kCol, col, hcol, hk_le, totalSequentialDepth_le hk_le⟩
  · calc ∑ s : Fin (S I), (I.n ^ 2 + hungarianRepairSteps (reshapeBoolMat (samples s)) + I.n ^ 2)
        ≤ ∑ _ : Fin (S I), (7 * I.n ^ 3 + 2 * I.n ^ 2) := Finset.sum_le_sum fun s _ ↦ by
          have hr := hungarianRepairSteps_le (reshapeBoolMat (samples s)); omega
      _ = S I * (7 * I.n ^ 3 + 2 * I.n ^ 2) := by simp

end NISQModel

end Papers.arxiv_2608_01121
