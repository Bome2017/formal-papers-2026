module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.AsynchronizationExpectation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Multi-Block Geometric Renewal, Erdős–Borwein Analysis, and Brute-Force Complexity

Formalizes Corollaries 3 and 4 of Section IV and the brute-force computational complexity analysis
of Section VI of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed, *Communication Security via Temporal
Dependency* (`arXiv:2607.24578v1`), proved under standard Lean axioms:

1. **Multi-Block Geometric Renewal, Wald Identity, and RLNC Block Process**: for mutually
   independent block pairs `(L b, A b)` with arbitrary intra-block correlation between duration
   `L b` and incidence `A b`, proves geometric survival/hitting probabilities, post-incidence
   shift renewal invariance, Wald's stopping-time identity in `ℝ≥0∞`, divergence to `⊤` at
   `pAsy = 0`, and the generic Bochner specialization `m / pAsy`
   (`integral_elapsedTimeToFirstAsyncReal_eq_div`); then constructs the genuine i.i.d. RLNC
   multi-block product space `rlncMultiBlockMeasure` from `blockProb` and `fAck`
   (`rlncBlockWeight`, `rlncBlockPMF`, `rlncBlockMeasure`) and proves Corollary 3 (`tauAsyExact`)
   with no mean or probability assumptions.
2. **Erdős–Borwein Series & Surrogate Disproof**: proves summability, strict monotonicity,
   `erdosBorweinPartial ⟶ erdosBorweinConst`, geometric tail bounds
   `2⁻ᴺ < E_EB - δ_N ≤ 2 / (2^{N+1} - 1)`, rational bounds `δ_7 < 8/5 < δ_8` and
   `1.602 < E_EB < 1.607`, and `∀ N, δ_N ≠ 8/5` (`tauAsyExact ≠ tauAsyPaper`).
3. **Brute-Force Resynchronization Complexity**: defines `resyncSearchTime`, proves
   `resyncSearchTime / tauAsyExact = tauCmpExact` and
   `resyncSearchTime / tauAsyPaper = tauCmpPaper`, establishes positivity, vanishing, and strict
   monotonicity in `pAsy` and `D ≤ (N + 1) / 2`, and proves `resyncSearchTime 120 20 (10^12) > 10`
   years (`10 * 365 * 86400` s).

## Main declarations

* `noIncidenceBefore`, `firstIncidenceAt`, `elapsedTimeToFirstAsync`, `interIncidenceTimeAfter`,
  `elapsedTimeToFirstAsyncReal`, `measure_noIncidenceBefore`, `measure_firstIncidenceAt`,
  `iIndepFun_shift_after`, `indepFun_firstIncidenceAt_shift_after`,
  `cond_map_interIncidenceTimeAfter_eq_elapsedTimeToFirstAsync`,
  `cond_lintegral_interIncidenceTimeAfter_eq`, `lintegral_elapsedTimeToFirstAsync_wald`,
  `lintegral_elapsedTimeToFirstAsync_eq_div`, `lintegral_elapsedTimeToFirstAsync_eq_top`,
  `integral_elapsedTimeToFirstAsyncReal_eq_div`, `exists_correlated_block_renewal_witness`.
* `rlncBlockWeight`, `rlncBlockPMF`, `rlncBlockMeasure`, `rlncMultiBlockMeasure`,
  `rlncBlockDuration`, `rlncBlockAsync`, `iIndepFun_rlncMultiBlock`,
  `integrable_rlncBlockDuration`, `integral_rlncBlockDuration_eq`, `measure_rlncBlockAsync_eq`,
  `integral_elapsedTimeToFirstAsyncReal_rlncMultiBlock_eq_tauAsyExact`.
* `summable_erdosBorwein`, `strictMono_erdosBorweinPartial`, `erdosBorweinPartial_lt_const`,
  `tendsto_erdosBorweinPartial`, `inv_two_pow_lt_erdosBorwein_tail`,
  `erdosBorwein_tail_le_two_div`, `erdosBorweinPartial_seven_lt`, `erdosBorweinPartial_eight_gt`,
  `erdosBorweinConst_bounds`, `erdosBorweinPartial_ne_eight_fifths`, `tauAsyExact_ne_tauAsyPaper`.
* `resyncSearchTime`, `resyncSearchTime_eq_choose`, `resyncSearchTime_div_tauAsyExact`,
  `resyncSearchTime_div_tauAsyPaper`, `strictMono_tauCmpExact_pAsy`,
  `strictMono_tauCmpPaper_pAsy`, `strictMonoOn_tauCmpExact_dummy`,
  `strictMonoOn_tauCmpPaper_dummy`, `resyncSearchTime_gpu_benchmark`.

## Source correspondence

* Section IV, Corollary 3 (`\label{Theorem:T_asy}`, `\label{eq:T_asy}`):
  `noIncidenceBefore`, `firstIncidenceAt`, `elapsedTimeToFirstAsync`,
  `lintegral_elapsedTimeToFirstAsync_wald`, `lintegral_elapsedTimeToFirstAsync_eq_div`,
  `integral_elapsedTimeToFirstAsyncReal_eq_div`, `rlncBlockPMF`, `rlncMultiBlockMeasure`,
  `integral_rlncBlockDuration_eq`, `measure_rlncBlockAsync_eq`,
  `integral_elapsedTimeToFirstAsyncReal_rlncMultiBlock_eq_tauAsyExact`,
  `erdosBorweinPartial_ne_eight_fifths`, `tauAsyExact_ne_tauAsyPaper`.
* Section IV, Corollary 4 (`\label{Theorem:Computational_power}`,
  `\label{eq:brute_force_computational_power}`) & Section VI:
  `resyncSearchTime`, `resyncSearchTime_div_tauAsyExact`, `resyncSearchTime_div_tauAsyPaper`,
  `strictMono_tauCmpExact_pAsy`, `strictMonoOn_tauCmpExact_dummy`,
  `resyncSearchTime_gpu_benchmark`.

## Formalization notes

* Corollaries 3 and 4 (`\label{eq:T_asy}`, `\label{eq:brute_force_computational_power}`) replace
  $\delta_N = \sum_{k=1}^N \frac{1}{2^k - 1}$ by $1.6 = 8 / 5$; since
  $\delta_7 < 8 / 5 < \delta_8$ and $\delta_N$ is strictly increasing, $\delta_N \neq 8 / 5$ for
  all $N \in \mathbb{N}$ (`erdosBorweinPartial_ne_eight_fifths`, `tauAsyExact_ne_tauAsyPaper`; see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Filter MeasureTheory Set
open ProbabilityTheory (iIndepFun IndepFun IdentDistrib cond cond_apply
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
  indepFun_iff_measure_inter_preimage_eq_mul iIndepFun_iff_measure_inter_preimage_eq_mul)
open scoped BigOperators ENNReal Topology

/-! ### 1. Multi-Block Geometric Renewal and Wald Stopping-Time Identity -/

section PathwiseStopping

variable {Ω : Type*}

/-- Event that no eavesdropper asynchronization incidence occurs strictly before block `b`. -/
def noIncidenceBefore (A : ℕ → Ω → Bool) (b : ℕ) (ω : Ω) : Prop :=
  ∀ j < b, A j ω = false

/-- Unfolding characterization of `noIncidenceBefore`. -/
theorem noIncidenceBefore_def (A : ℕ → Ω → Bool) (b : ℕ) (ω : Ω) :
    noIncidenceBefore A b ω ↔ ∀ j < b, A j ω = false := by rfl

@[simp] theorem noIncidenceBefore_zero (A : ℕ → Ω → Bool) (ω : Ω) :
    noIncidenceBefore A 0 ω := by simp [noIncidenceBefore]

/-- Step decomposition of `noIncidenceBefore` at `b + 1`. -/
theorem noIncidenceBefore_succ (A : ℕ → Ω → Bool) (b : ℕ) (ω : Ω) :
    noIncidenceBefore A (b + 1) ω ↔ noIncidenceBefore A b ω ∧ A b ω = false := by
  simp only [noIncidenceBefore_def, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h ↦ ⟨fun j hj ↦ h j (.inl hj), h b (.inr rfl)⟩,
    fun ⟨hp, hb⟩ j hj ↦ hj.elim (hp j) fun hEq ↦ hEq ▸ hb⟩

/-- Event that the first eavesdropper asynchronization incidence occurs at block `b`. -/
def firstIncidenceAt (A : ℕ → Ω → Bool) (b : ℕ) (ω : Ω) : Prop :=
  noIncidenceBefore A b ω ∧ A b ω = true

/-- Unfolding characterization of `firstIncidenceAt`. -/
theorem firstIncidenceAt_def (A : ℕ → Ω → Bool) (b : ℕ) (ω : Ω) :
    firstIncidenceAt A b ω ↔ noIncidenceBefore A b ω ∧ A b ω = true := by rfl

@[simp, grind =] theorem firstIncidenceAt_zero (A : ℕ → Ω → Bool) (ω : Ω) :
    firstIncidenceAt A 0 ω ↔ A 0 ω = true := by simp [firstIncidenceAt]

/-- First-incidence events at distinct block indices `b₁ ≠ b₂` are disjoint. -/
theorem disjoint_firstIncidenceAt (A : ℕ → Ω → Bool) {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint {ω | firstIncidenceAt A b₁ ω} {ω | firstIncidenceAt A b₂ ω} := by
  rw [Set.disjoint_left]; intro ω h₁ h₂
  rcases lt_trichotomy b₁ b₂ with hlt | hEq | hgt
  · exact Bool.false_ne_true ((h₂.1 b₁ hlt).symm.trans h₁.2)
  · exact hne hEq
  · exact Bool.false_ne_true ((h₁.1 b₂ hgt).symm.trans h₂.2)

/-- Total wall-clock time in `ℝ≥0∞` elapsed across blocks up to and including the first block
where `A b ω = true` (and `∑' b, L b ω` when `A` is identically `false`). -/
def elapsedTimeToFirstAsync (L : ℕ → Ω → ℝ≥0∞) (A : ℕ → Ω → Bool) (ω : Ω) : ℝ≥0∞ :=
  ∑' b : ℕ, Set.indicator {ω' | noIncidenceBefore A b ω'} (L b) ω

/-- Definitional unfolding of `elapsedTimeToFirstAsync`. -/
theorem elapsedTimeToFirstAsync_def (L : ℕ → Ω → ℝ≥0∞) (A : ℕ → Ω → Bool) (ω : Ω) :
    elapsedTimeToFirstAsync L A ω =
      ∑' b : ℕ, Set.indicator {ω' | noIncidenceBefore A b ω'} (L b) ω := by rfl

/-- When the first incidence occurs at block `bStar`, `elapsedTimeToFirstAsync` equals the finite
sum of block durations over `0, …, bStar`. -/
theorem elapsedTimeToFirstAsync_of_firstIncidenceAt (L : ℕ → Ω → ℝ≥0∞) (A : ℕ → Ω → Bool)
    {bStar : ℕ} {ω : Ω} (h : firstIncidenceAt A bStar ω) :
    elapsedTimeToFirstAsync L A ω = ∑ b ∈ Finset.range (bStar + 1), L b ω := by
  rw [elapsedTimeToFirstAsync_def, tsum_eq_sum (s := Finset.range (bStar + 1))]
  · refine Finset.sum_congr rfl fun b hb ↦ Set.indicator_of_mem (fun j hj ↦ ?_) (L b)
    exact h.1 j (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))
  · intro b hb
    have hgt : bStar < b := by have := Finset.mem_range.not.mp hb; omega
    exact Set.indicator_of_notMem
      (fun hno ↦ Bool.false_ne_true ((hno bStar hgt).symm.trans h.2)) (L b)

/-- When `A b ω = false` for every block `b`, `elapsedTimeToFirstAsync` equals `∑' b, L b ω`. -/
theorem elapsedTimeToFirstAsync_of_forall_false (L : ℕ → Ω → ℝ≥0∞) (A : ℕ → Ω → Bool) {ω : Ω}
    (h : ∀ b, A b ω = false) : elapsedTimeToFirstAsync L A ω = ∑' b : ℕ, L b ω := by
  rw [elapsedTimeToFirstAsync_def]
  exact tsum_congr fun b ↦ Set.indicator_of_mem (fun j _ ↦ h j) (L b)

/-- Post-incidence inter-arrival time elapsed over blocks `b₀ + 1, b₀ + 2, …` up to the next
asynchronization incidence after block `b₀`. -/
def interIncidenceTimeAfter (L : ℕ → Ω → ℝ≥0∞) (A : ℕ → Ω → Bool) (b₀ : ℕ) (ω : Ω) : ℝ≥0∞ :=
  elapsedTimeToFirstAsync (fun k ↦ L (b₀ + 1 + k)) (fun k ↦ A (b₀ + 1 + k)) ω

/-- Definitional unfolding of `interIncidenceTimeAfter`. -/
theorem interIncidenceTimeAfter_def (L : ℕ → Ω → ℝ≥0∞) (A : ℕ → Ω → Bool) (b₀ : ℕ) (ω : Ω) :
    interIncidenceTimeAfter L A b₀ ω =
      elapsedTimeToFirstAsync (fun k ↦ L (b₀ + 1 + k)) (fun k ↦ A (b₀ + 1 + k)) ω := by rfl

/-- Real-valued elapsed time to first asynchronization across blocks. -/
def elapsedTimeToFirstAsyncReal (Lreal : ℕ → Ω → ℝ) (A : ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  ∑' b : ℕ, Set.indicator {ω' | noIncidenceBefore A b ω'} (Lreal b) ω

/-- Definitional unfolding of `elapsedTimeToFirstAsyncReal`. -/
theorem elapsedTimeToFirstAsyncReal_def (Lreal : ℕ → Ω → ℝ) (A : ℕ → Ω → Bool) (ω : Ω) :
    elapsedTimeToFirstAsyncReal Lreal A ω =
      ∑' b : ℕ, Set.indicator {ω' | noIncidenceBefore A b ω'} (Lreal b) ω := by rfl

end PathwiseStopping

section GeometricRenewal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of `{ω | noIncidenceBefore A b ω}` for measurable incidence indicators `A`. -/
theorem measurableSet_noIncidenceBefore {A : ℕ → Ω → Bool} (hA : ∀ b, Measurable (A b)) (b : ℕ) :
    MeasurableSet {ω | noIncidenceBefore A b ω} := by
  have heq : {ω | noIncidenceBefore A b ω} =
      ⋂ j ∈ Finset.range b, A j ⁻¹' ({false} : Set Bool) := by ext ω; simp [noIncidenceBefore_def]
  rw [heq]; exact Finset.measurableSet_biInter _ fun j _ ↦ (hA j) (measurableSet_singleton false)

/-- Measurability of `{ω | firstIncidenceAt A b ω}` for measurable incidence indicators `A`. -/
theorem measurableSet_firstIncidenceAt {A : ℕ → Ω → Bool} (hA : ∀ b, Measurable (A b)) (b : ℕ) :
    MeasurableSet {ω | firstIncidenceAt A b ω} :=
  (measurableSet_noIncidenceBefore hA b).inter ((hA b) (measurableSet_singleton true))

/-- Measurability of `elapsedTimeToFirstAsync L A` for measurable `L` and `A`. -/
theorem measurable_elapsedTimeToFirstAsync {L : ℕ → Ω → ℝ≥0∞} {A : ℕ → Ω → Bool}
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) :
    Measurable (elapsedTimeToFirstAsync L A) := by
  unfold elapsedTimeToFirstAsync
  exact Measurable.tsum fun b ↦ (hL b).indicator (measurableSet_noIncidenceBefore hA b)

private lemma trajElapsed_measurable :
    Measurable (fun z : ℕ → ℝ≥0∞ × Bool ↦
      elapsedTimeToFirstAsync (fun b u ↦ (u b).1) (fun b u ↦ (u b).2) z) :=
  measurable_elapsedTimeToFirstAsync (fun b ↦ measurable_fst.comp (measurable_pi_apply b))
    (fun b ↦ measurable_snd.comp (measurable_pi_apply b))

private lemma indepFun_prefix_block {ℙ : Measure Ω} {L : ℕ → Ω → ℝ≥0∞} {A : ℕ → Ω → Bool}
    (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) (b : ℕ) :
    IndepFun (fun ω (j : Finset.range b) ↦ (L j ω, A j ω)) (fun ω ↦ (L b ω, A b ω)) ℙ :=
  (hIndep.indepFun_finset (Finset.range b) ({b} : Finset ℕ) (by simp)
    (fun k ↦ (hL k).prodMk (hA k))).comp measurable_id
    (measurable_pi_apply (⟨b, Finset.mem_singleton_self b⟩ : ({b} : Finset ℕ)))

private lemma prefix_inter_block_prob {ℙ : Measure Ω} {L : ℕ → Ω → ℝ≥0∞} {A : ℕ → Ω → Bool}
    (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) (b : ℕ) (val : Bool) :
    ℙ ({ω | noIncidenceBefore A b ω} ∩ {ω | A b ω = val}) =
      ℙ {ω | noIncidenceBefore A b ω} * ℙ {ω | A b ω = val} := by
  let S₁ : Set (Finset.range b → ℝ≥0∞ × Bool) :=
    Set.univ.pi fun _ ↦ Set.univ ×ˢ ({false} : Set Bool)
  let S₂ : Set (ℝ≥0∞ × Bool) := Set.univ ×ˢ ({val} : Set Bool)
  have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp
    (indepFun_prefix_block hIndep hL hA b)) S₁ S₂
    (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ.prod (measurableSet_singleton false))
    (MeasurableSet.univ.prod (measurableSet_singleton val))
  have hp₁ : (fun ω (j : Finset.range b) ↦ (L j ω, A j ω)) ⁻¹' S₁ =
      {ω | noIncidenceBefore A b ω} := by ext ω; simp [S₁, noIncidenceBefore_def]
  have hp₂ : (fun ω ↦ (L b ω, A b ω)) ⁻¹' S₂ = {ω | A b ω = val} := by ext ω; simp [S₂]
  rwa [hp₁, hp₂] at hmul

/-- Post-incidence shift invariance of independence and marginals: for any `b₀ : ℕ`, the shifted
process `k ↦ (L (b₀ + 1 + k), A (b₀ + 1 + k))` is `iIndepFun` with the same marginals `μL` and
`ENNReal.ofReal pAsy`. -/
theorem iIndepFun_shift_after (ℙ : Measure Ω) {L : ℕ → Ω → ℝ≥0∞} {A : ℕ → Ω → Bool}
    {μL : ℝ≥0∞} {pAsy : ℝ} (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = μL)
    (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy) (b₀ : ℕ) :
    iIndepFun (fun k ω ↦ (L (b₀ + 1 + k) ω, A (b₀ + 1 + k) ω)) ℙ ∧
      (∀ k, ∫⁻ ω, L (b₀ + 1 + k) ω ∂ℙ = μL) ∧
      (∀ k, ℙ {ω | A (b₀ + 1 + k) ω = true} = ENNReal.ofReal pAsy) :=
  ⟨hIndep.precomp (fun _ _ h ↦ Nat.add_left_cancel h),
    fun k ↦ hL_mean (b₀ + 1 + k), fun k ↦ hA_prob (b₀ + 1 + k)⟩

/-- Independence of the post-`b₀` block trajectory from the first-incidence indicator at `b₀`. -/
theorem indepFun_firstIncidenceAt_shift_after (ℙ : Measure Ω) {L : ℕ → Ω → ℝ≥0∞}
    {A : ℕ → Ω → Bool} (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) (b₀ : ℕ) :
    IndepFun ({ω | firstIncidenceAt A b₀ ω}.indicator (1 : Ω → ℝ≥0∞))
      (fun ω k ↦ (L (b₀ + 1 + k) ω, A (b₀ + 1 + k) ω)) ℙ := by
  have hST : Disjoint (Set.Iic b₀) (Set.Ici (b₀ + 1)) := Set.disjoint_left.mpr fun j hjS hjT ↦ by
    simp only [Set.mem_Iic, Set.mem_Ici] at hjS hjT; omega
  have hset := hIndep.indepFun_set (Set.Iic b₀) (Set.Ici (b₀ + 1)) hST
    (fun k ↦ (hL k).prodMk (hA k))
  let Epref : Set (Set.Iic b₀ → ℝ≥0∞ × Bool) :=
    (⋂ j : Finset.range b₀,
      (fun u : Set.Iic b₀ → ℝ≥0∞ × Bool ↦
        (u ⟨j.1, Set.mem_Iic.mpr (Nat.le_of_lt (Finset.mem_range.mp j.2))⟩).2) ⁻¹' {false}) ∩
      (fun u : Set.Iic b₀ → ℝ≥0∞ × Bool ↦ (u ⟨b₀, Set.mem_Iic.mpr le_rfl⟩).2) ⁻¹' {true}
  have hEpref : MeasurableSet Epref :=
    (MeasurableSet.iInter fun _ ↦
      (measurable_snd.comp (measurable_pi_apply _)) (measurableSet_singleton false)).inter
      ((measurable_snd.comp (measurable_pi_apply _)) (measurableSet_singleton true))
  let φ : (Set.Iic b₀ → ℝ≥0∞ × Bool) → ℝ≥0∞ := Epref.indicator (fun _ ↦ 1)
  let ψ : (Set.Ici (b₀ + 1) → ℝ≥0∞ × Bool) → (ℕ → ℝ≥0∞ × Bool) :=
    fun v k ↦ v ⟨b₀ + 1 + k, Set.mem_Ici.mpr (Nat.le_add_right (b₀ + 1) k)⟩
  have hφ : Measurable φ := measurable_const.indicator hEpref
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hcomp := hset.comp hφ hψ
  have hleft : φ ∘ (fun ω (i : Set.Iic b₀) ↦ (L i ω, A i ω)) =
      {ω | firstIncidenceAt A b₀ ω}.indicator (1 : Ω → ℝ≥0∞) := by
    ext ω
    have hm : (fun i : Set.Iic b₀ ↦ (L i ω, A i ω)) ∈ Epref ↔ firstIncidenceAt A b₀ ω := by
      simp [Epref, firstIncidenceAt_def, noIncidenceBefore_def]
    by_cases h : firstIncidenceAt A b₀ ω <;> simp [φ, h, hm]
  simpa [hleft, ψ, Function.comp_def] using hcomp

/-- Independence of `interIncidenceTimeAfter L A b₀` from the first-incidence indicator at `b₀`. -/
theorem indepFun_firstIncidenceAt_interIncidenceTimeAfter (ℙ : Measure Ω) {L : ℕ → Ω → ℝ≥0∞}
    {A : ℕ → Ω → Bool} (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) (b₀ : ℕ) :
    IndepFun ({ω | firstIncidenceAt A b₀ ω}.indicator (1 : Ω → ℝ≥0∞))
      (interIncidenceTimeAfter L A b₀) ℙ :=
  (indepFun_firstIncidenceAt_shift_after ℙ hIndep hL hA b₀).comp
    measurable_id trajElapsed_measurable

section ProbProcess

variable (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {L : ℕ → Ω → ℝ≥0∞} {A : ℕ → Ω → Bool}

/-- Exact geometric survival probability across blocks:
`ℙ {ω | noIncidenceBefore A b ω} = ENNReal.ofReal ((1 - pAsy) ^ b)`. -/
theorem measure_noIncidenceBefore (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {pAsy : ℝ}
    (hpAsy : pAsy ∈ Set.Icc 0 1) (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy)
    (b : ℕ) : ℙ {ω | noIncidenceBefore A b ω} = ENNReal.ofReal ((1 - pAsy) ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hinter : {ω | noIncidenceBefore A (b + 1) ω} =
        {ω | noIncidenceBefore A b ω} ∩ {ω | A b ω = false} := Set.ext (noIncidenceBefore_succ A b)
    have hcompl : {ω | A b ω = false} = {ω | A b ω = true}ᶜ := by ext ω; cases A b ω <;> simp
    have hm : MeasurableSet {ω | A b ω = true} := (hA b) (measurableSet_singleton true)
    have hfalse : ℙ {ω | A b ω = false} = ENNReal.ofReal (1 - pAsy) := by
      rw [hcompl, prob_compl_eq_one_sub hm, hA_prob b, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hpAsy.1]
    rw [hinter, prefix_inter_block_prob hIndep hL hA b false, ih, hfalse,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hpAsy.2) b), pow_succ]

/-- Exact geometric first-incidence probability across blocks:
`ℙ {ω | firstIncidenceAt A b ω} = ENNReal.ofReal ((1 - pAsy) ^ b * pAsy)`. -/
theorem measure_firstIncidenceAt (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {pAsy : ℝ}
    (hpAsy : pAsy ∈ Set.Icc 0 1) (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy)
    (b : ℕ) : ℙ {ω | firstIncidenceAt A b ω} = ENNReal.ofReal ((1 - pAsy) ^ b * pAsy) := by
  change ℙ ({ω | noIncidenceBefore A b ω} ∩ {ω | A b ω = true}) = _
  rw [prefix_inter_block_prob hIndep hL hA b true,
    measure_noIncidenceBefore ℙ hIndep hL hA hpAsy hA_prob b, hA_prob b,
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hpAsy.2) b)]

/-- Nonzero hitting probability at block `b₀` whenever `0 < pAsy` and `b₀ = 0 ∨ pAsy < 1`. -/
theorem measure_firstIncidenceAt_ne_zero (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {pAsy : ℝ}
    (hpAsy : pAsy ∈ Set.Icc 0 1) (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy)
    {b₀ : ℕ} (hp_pos : 0 < pAsy) (hb₀ : b₀ = 0 ∨ pAsy < 1) :
    ℙ {ω | firstIncidenceAt A b₀ ω} ≠ 0 := by
  rw [measure_firstIncidenceAt ℙ hIndep hL hA hpAsy hA_prob b₀]
  refine (ENNReal.ofReal_pos.mpr ?_).ne'
  rcases hb₀ with rfl | hlt
  · simpa using hp_pos
  · exact mul_pos (pow_pos (sub_pos.mpr hlt) b₀) hp_pos

/-- Conditional law of `interIncidenceTimeAfter L A b₀` given `firstIncidenceAt A b₀` equals its
unconditional law under `ℙ` whenever the conditioning event has nonzero probability. -/
theorem cond_map_interIncidenceTimeAfter_eq_map (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {b₀ : ℕ}
    (hpos : ℙ {ω | firstIncidenceAt A b₀ ω} ≠ 0) :
    (cond ℙ {ω | firstIncidenceAt A b₀ ω}).map (interIncidenceTimeAfter L A b₀) =
      ℙ.map (interIncidenceTimeAfter L A b₀) := by
  have hmE := measurableSet_firstIncidenceAt hA b₀
  have hmT : Measurable (interIncidenceTimeAfter L A b₀) :=
    measurable_elapsedTimeToFirstAsync (fun k ↦ hL (b₀ + 1 + k)) (fun k ↦ hA (b₀ + 1 + k))
  have hind := indepFun_firstIncidenceAt_interIncidenceTimeAfter ℙ hIndep hL hA b₀
  ext B hB
  have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    ({(1 : ℝ≥0∞)} : Set ℝ≥0∞) B (measurableSet_singleton 1) hB
  have hpre : ({ω | firstIncidenceAt A b₀ ω}.indicator (1 : Ω → ℝ≥0∞)) ⁻¹' {(1 : ℝ≥0∞)} =
      {ω | firstIncidenceAt A b₀ ω} := by ext ω; by_cases h : firstIncidenceAt A b₀ ω <;> simp [h]
  rw [hpre] at hmul
  rw [Measure.map_apply hmT hB, Measure.map_apply hmT hB, cond_apply hmE, hmul, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top ℙ _), one_mul]

private lemma map_traj_eq_infinitePi {X : ℕ → Ω → ℝ≥0∞ × Bool}
    (hIndep : iIndepFun X ℙ) (hX : ∀ k, Measurable (X k)) :
    ℙ.map (fun ω k ↦ X k ω) = Measure.infinitePi (fun k ↦ ℙ.map (X k)) := by
  have : ∀ k, IsProbabilityMeasure (ℙ.map (X k)) :=
    fun k ↦ (Measure.isProbabilityMeasure_map_iff (hX k).aemeasurable).mpr ‹_›
  refine Measure.eq_infinitePi (fun k ↦ ℙ.map (X k)) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr hX)
    (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : (fun ω k ↦ X k ω) ⁻¹' Set.pi s t = ⋂ k ∈ s, X k ⁻¹' t k := by ext ω; simp
  rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIndep) s (fun k _ ↦ ht k)]
  exact Finset.prod_congr rfl fun k _ ↦ (Measure.map_apply (hX k) (ht k)).symm

/-- Full distributional renewal property: for independent and identically distributed block pairs
`(L b, A b)`, the conditional distribution of `interIncidenceTimeAfter L A b₀` given a first
incidence at block `b₀` equals the unconditional distribution of `elapsedTimeToFirstAsync L A`. -/
theorem cond_map_interIncidenceTimeAfter_eq_elapsedTimeToFirstAsync
    (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b))
    (hIdent : ∀ b, IdentDistrib (fun ω ↦ (L b ω, A b ω)) (fun ω ↦ (L 0 ω, A 0 ω)) ℙ ℙ)
    {b₀ : ℕ} (hpos : ℙ {ω | firstIncidenceAt A b₀ ω} ≠ 0) :
    (cond ℙ {ω | firstIncidenceAt A b₀ ω}).map (interIncidenceTimeAfter L A b₀) =
      ℙ.map (elapsedTimeToFirstAsync L A) := by
  rw [cond_map_interIncidenceTimeAfter_eq_map ℙ hIndep hL hA hpos]
  have hm0 : ∀ k, Measurable (fun ω ↦ (L k ω, A k ω)) := fun k ↦ (hL k).prodMk (hA k)
  have hms : ∀ k, Measurable (fun ω ↦ (L (b₀ + 1 + k) ω, A (b₀ + 1 + k) ω)) :=
    fun k ↦ hm0 (b₀ + 1 + k)
  have htraj : ℙ.map (fun ω k ↦ (L (b₀ + 1 + k) ω, A (b₀ + 1 + k) ω)) =
      ℙ.map (fun ω k ↦ (L k ω, A k ω)) := by
    rw [map_traj_eq_infinitePi ℙ (hIndep.precomp fun _ _ h ↦ Nat.add_left_cancel h) hms,
      map_traj_eq_infinitePi ℙ hIndep hm0]
    congr 1; ext k : 1; exact (hIdent (b₀ + 1 + k)).map_eq.trans (hIdent k).map_eq.symm
  have hmap := congrArg (fun ν ↦ ν.map (fun z : ℕ → ℝ≥0∞ × Bool ↦
    elapsedTimeToFirstAsync (fun b u ↦ (u b).1) (fun b u ↦ (u b).2) z)) htraj
  rw [Measure.map_map trajElapsed_measurable (measurable_pi_iff.mpr hms),
    Measure.map_map trajElapsed_measurable (measurable_pi_iff.mpr hm0)] at hmap
  exact hmap

private lemma lintegral_indicator_noIncidenceBefore
    (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b))
    {μL : ℝ≥0∞} (hL_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = μL) {pAsy : ℝ}
    (hpAsy : pAsy ∈ Set.Icc 0 1) (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy)
    (b : ℕ) : ∫⁻ ω, Set.indicator {ω' | noIncidenceBefore A b ω'} (L b) ω ∂ℙ =
      μL * ENNReal.ofReal ((1 - pAsy) ^ b) := by
  let S₁ : Set (Finset.range b → ℝ≥0∞ × Bool) :=
    Set.univ.pi fun _ ↦ Set.univ ×ˢ ({false} : Set Bool)
  have hS₁ : MeasurableSet S₁ :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ.prod (measurableSet_singleton false)
  let φ : (Finset.range b → ℝ≥0∞ × Bool) → ℝ≥0∞ := S₁.indicator (fun _ ↦ 1)
  have hφ : Measurable φ := measurable_const.indicator hS₁
  have hind : IndepFun ({ω' | noIncidenceBefore A b ω'}.indicator (1 : Ω → ℝ≥0∞)) (L b) ℙ := by
    have hc := (indepFun_prefix_block hIndep hL hA b).comp hφ measurable_fst
    have hleft : φ ∘ (fun ω (j : Finset.range b) ↦ (L j ω, A j ω)) =
        {ω' | noIncidenceBefore A b ω'}.indicator (1 : Ω → ℝ≥0∞) := by
      ext ω
      have hm : (fun j : Finset.range b ↦ (L j ω, A j ω)) ∈ S₁ ↔ noIncidenceBefore A b ω := by
        simp [S₁, noIncidenceBefore_def]
      by_cases h : noIncidenceBefore A b ω <;> simp [φ, h, hm]
    simpa [hleft, Function.comp_def] using hc
  have hm_ind : Measurable ({ω' | noIncidenceBefore A b ω'}.indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_noIncidenceBefore hA b)
  have hpt : ∀ ω, Set.indicator {ω' | noIncidenceBefore A b ω'} (L b) ω =
      ({ω' | noIncidenceBefore A b ω'}.indicator (1 : Ω → ℝ≥0∞) ω) * L b ω := by
    intro ω; by_cases h : noIncidenceBefore A b ω <;> simp [h]
  simp_rw [hpt]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hm_ind.aemeasurable
      (hL b).aemeasurable hind,
    lintegral_indicator_one (measurableSet_noIncidenceBefore hA b),
    measure_noIncidenceBefore ℙ hIndep hL hA hpAsy hA_prob b, hL_mean b, mul_comm]

/-- Wald's stopping-time identity in `ℝ≥0∞` for `elapsedTimeToFirstAsync`, allowing arbitrary
correlation between `L b` and `A b` within each block `b`. -/
theorem lintegral_elapsedTimeToFirstAsync_wald (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {μL : ℝ≥0∞}
    (hL_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = μL) {pAsy : ℝ} (hpAsy : pAsy ∈ Set.Icc 0 1)
    (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy) :
    ∫⁻ ω, elapsedTimeToFirstAsync L A ω ∂ℙ =
      μL * ∑' b : ℕ, ENNReal.ofReal ((1 - pAsy) ^ b) := by
  simp_rw [elapsedTimeToFirstAsync_def]
  rw [lintegral_tsum fun b ↦
    ((hL b).indicator (measurableSet_noIncidenceBefore hA b)).aemeasurable]
  simp_rw [lintegral_indicator_noIncidenceBefore ℙ hIndep hL hA hL_mean hpAsy hA_prob,
    ENNReal.tsum_mul_left]

/-- Conditional expectation renewal identity: under identical block duration expectations `μL`
and identical incidence probabilities `pAsy`, the conditional expectation of
`interIncidenceTimeAfter L A b₀` given `firstIncidenceAt A b₀` equals the unconditional
expectation of `elapsedTimeToFirstAsync L A`. -/
theorem cond_lintegral_interIncidenceTimeAfter_eq
    (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {μL : ℝ≥0∞}
    (hL_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = μL) {pAsy : ℝ} (hpAsy : pAsy ∈ Set.Icc 0 1)
    (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy)
    {b₀ : ℕ} (hpos : ℙ {ω | firstIncidenceAt A b₀ ω} ≠ 0) :
    ∫⁻ ω, interIncidenceTimeAfter L A b₀ ω ∂(cond ℙ {ω | firstIncidenceAt A b₀ ω}) =
      ∫⁻ ω, elapsedTimeToFirstAsync L A ω ∂ℙ := by
  have hmT : Measurable (interIncidenceTimeAfter L A b₀) :=
    measurable_elapsedTimeToFirstAsync (fun k ↦ hL (b₀ + 1 + k)) (fun k ↦ hA (b₀ + 1 + k))
  have hshift := iIndepFun_shift_after ℙ hIndep hL_mean hA_prob b₀
  calc ∫⁻ ω, interIncidenceTimeAfter L A b₀ ω ∂(cond ℙ {ω | firstIncidenceAt A b₀ ω})
      = ∫⁻ x, x ∂((cond ℙ {ω | firstIncidenceAt A b₀ ω}).map (interIncidenceTimeAfter L A b₀)) :=
        (lintegral_map measurable_id hmT).symm
    _ = ∫⁻ x, x ∂(ℙ.map (interIncidenceTimeAfter L A b₀)) := by
        rw [cond_map_interIncidenceTimeAfter_eq_map ℙ hIndep hL hA hpos]
    _ = ∫⁻ ω, interIncidenceTimeAfter L A b₀ ω ∂ℙ := lintegral_map measurable_id hmT
    _ = μL * ∑' b : ℕ, ENNReal.ofReal ((1 - pAsy) ^ b) :=
        lintegral_elapsedTimeToFirstAsync_wald ℙ hshift.1
          (fun k ↦ hL (b₀ + 1 + k)) (fun k ↦ hA (b₀ + 1 + k)) hshift.2.1 hpAsy hshift.2.2
    _ = ∫⁻ ω, elapsedTimeToFirstAsync L A ω ∂ℙ :=
        (lintegral_elapsedTimeToFirstAsync_wald ℙ hIndep hL hA hL_mean hpAsy hA_prob).symm

/-- Closed-form geometric renewal expectation in `ℝ≥0∞` when `pAsy ∈ (0, 1]`:
`∫⁻ ω, elapsedTimeToFirstAsync L A ω ∂ℙ = μL / ENNReal.ofReal pAsy`. -/
theorem lintegral_elapsedTimeToFirstAsync_eq_div
    (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {μL : ℝ≥0∞}
    (hL_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = μL) {pAsy : ℝ} (hpAsy : pAsy ∈ Set.Ioc 0 1)
    (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy) :
    ∫⁻ ω, elapsedTimeToFirstAsync L A ω ∂ℙ = μL / ENNReal.ofReal pAsy := by
  rw [lintegral_elapsedTimeToFirstAsync_wald ℙ hIndep hL hA hL_mean ⟨hpAsy.1.le, hpAsy.2⟩ hA_prob]
  simp_rw [ENNReal.ofReal_pow (sub_nonneg.mpr hpAsy.2), ENNReal.tsum_geometric]
  have hsub : 1 - ENNReal.ofReal (1 - pAsy) = ENNReal.ofReal pAsy := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hpAsy.2)]; ring_nf
  rw [hsub, div_eq_mul_inv]

/-- Degenerate zero-incidence divergence in `ℝ≥0∞`: when `pAsy = 0` and `0 < μL`, the expected
time to first asynchronization is `⊤` (guarding totalized real division `x / 0 = 0`). -/
theorem lintegral_elapsedTimeToFirstAsync_eq_top
    (hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ)
    (hL : ∀ b, Measurable (L b)) (hA : ∀ b, Measurable (A b)) {μL : ℝ≥0∞} (hμL : 0 < μL)
    (hL_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = μL)
    (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal 0) :
    ∫⁻ ω, elapsedTimeToFirstAsync L A ω ∂ℙ = ⊤ := by
  rw [lintegral_elapsedTimeToFirstAsync_wald ℙ hIndep hL hA hL_mean ⟨le_rfl, zero_le_one⟩ hA_prob]
  simp only [sub_zero, one_pow, ENNReal.ofReal_one]
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, ENNReal.mul_top hμL.ne']

end ProbProcess

/-- Real-valued Bochner specialization: for mutually independent blocks with nonnegative
integrable durations `Lreal b` of mean `m` and incidence probability `pAsy ∈ (0, 1]`, the expected
real elapsed time to first asynchronization equals `m / pAsy`. -/
theorem integral_elapsedTimeToFirstAsyncReal_eq_div (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {Lreal : ℕ → Ω → ℝ} {A : ℕ → Ω → Bool}
    (hIndep : iIndepFun (fun b ω ↦ (Lreal b ω, A b ω)) ℙ)
    (hL_meas : ∀ b, Measurable (Lreal b)) (hL_int : ∀ b, Integrable (Lreal b) ℙ)
    (hL_nonneg : ∀ b ω, 0 ≤ Lreal b ω) (hA_meas : ∀ b, Measurable (A b))
    {m pAsy : ℝ} (hpAsy : pAsy ∈ Set.Ioc 0 1)
    (hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal pAsy)
    (hL_mean : ∀ b, ∫ ω, Lreal b ω ∂ℙ = m) :
    ∫ ω, elapsedTimeToFirstAsyncReal Lreal A ω ∂ℙ = m / pAsy := by
  let L : ℕ → Ω → ℝ≥0∞ := fun b ω ↦ ENNReal.ofReal (Lreal b ω)
  have hm_nn : 0 ≤ m := by
    rw [← hL_mean 0]
    exact integral_nonneg (hL_nonneg 0)
  have hIndepE : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hIndep ⊢
    exact fun S sets hsets ↦ hIndep S (sets := fun b ↦ (Prod.map ENNReal.ofReal id) ⁻¹' sets b)
      fun b hb ↦ (ENNReal.measurable_ofReal.prodMap measurable_id) (hsets b hb)
  have hLE_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = ENNReal.ofReal m := fun b ↦ by
    dsimp only [L]
    rw [← hL_mean b, ← ofReal_integral_eq_lintegral_ofReal (hL_int b)
      (Filter.Eventually.of_forall (hL_nonneg b))]
  let F : ℕ → Ω → ℝ := fun b ↦ Set.indicator {ω' | noIncidenceBefore A b ω'} (Lreal b)
  have hF_int : ∀ b, Integrable (F b) ℙ :=
    fun b ↦ (hL_int b).indicator (measurableSet_noIncidenceBefore hA_meas b)
  have hF_nn : ∀ b ω, 0 ≤ F b ω := fun b ω ↦ Set.indicator_nonneg (fun ω' _ ↦ hL_nonneg b ω') ω
  have hF_mean : ∀ b, ∫ ω, F b ω ∂ℙ = m * (1 - pAsy) ^ b := fun b ↦ by
    have hofR : ENNReal.ofReal (∫ ω, F b ω ∂ℙ) = ENNReal.ofReal (m * (1 - pAsy) ^ b) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int b) (Filter.Eventually.of_forall (hF_nn b))]
      have hind_eq : ∀ ω, ENNReal.ofReal (F b ω) =
          Set.indicator {ω' | noIncidenceBefore A b ω'} (L b) ω := fun ω ↦ by
        by_cases h : noIncidenceBefore A b ω <;> simp [F, L, h]
      simp_rw [hind_eq]
      rw [lintegral_indicator_noIncidenceBefore ℙ hIndepE
          (fun k ↦ ENNReal.measurable_ofReal.comp (hL_meas k)) hA_meas hLE_mean
          ⟨hpAsy.1.le, hpAsy.2⟩ hA_prob b, ENNReal.ofReal_mul hm_nn]
    have hto := congrArg ENNReal.toReal hofR
    rwa [ENNReal.toReal_ofReal (integral_nonneg (hF_nn b)),
      ENNReal.toReal_ofReal (mul_nonneg hm_nn (pow_nonneg (sub_nonneg.mpr hpAsy.2) b))] at hto
  have hF_norm : ∀ b, (∫ ω, ‖F b ω‖ ∂ℙ) = m * (1 - pAsy) ^ b := fun b ↦ by
    rw [show (fun ω ↦ ‖F b ω‖) = F b from funext fun ω ↦ Real.norm_of_nonneg (hF_nn b ω),
      hF_mean b]
  have hsum : Summable (fun b : ℕ ↦ ∫ ω, ‖F b ω‖ ∂ℙ) := by
    simp_rw [hF_norm]
    exact (summable_geometric_of_lt_one (sub_nonneg.mpr hpAsy.2)
      (by linarith [hpAsy.1])).mul_left m
  simp_rw [elapsedTimeToFirstAsyncReal_def]
  rw [← integral_tsum_of_summable_integral_norm hF_int hsum]
  simp_rw [hF_mean]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sub_nonneg.mpr hpAsy.2) (by linarith [hpAsy.1]),
    show (1 : ℝ) - (1 - pAsy) = pAsy by ring, div_eq_mul_inv]

/-- Concrete non-vacuity check with maximal intra-block correlation: on an infinite product of
fair Bernoulli coins `ℕ → Bool`, setting `L b ω = if ω b then 3 else 1` and `A b ω = ω b` makes
`L b` and `A b` perfectly correlated within each block `b` while satisfying all renewal
hypotheses with `μL = 2`, `pAsy = 1 / 2`, and expected elapsed time `4`. -/
theorem exists_correlated_block_renewal_witness :
    ∃ (ℙ : Measure (ℕ → Bool)) (L : ℕ → (ℕ → Bool) → ℝ≥0∞) (A : ℕ → (ℕ → Bool) → Bool),
      IsProbabilityMeasure ℙ ∧ iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ ∧
      (∀ b, L b ≠ fun _ ↦ L b (fun _ ↦ false)) ∧ (∀ b, ∫⁻ ω, L b ω ∂ℙ = 2) ∧
      (∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal (1 / 2)) ∧
      ∫⁻ ω, elapsedTimeToFirstAsync L A ω ∂ℙ = 4 := by
  let ν : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  have : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  let ℙ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let h : Bool → ℝ≥0∞ := fun x ↦ if x then 3 else 1
  let L : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun b ω ↦ h (ω b)
  let A : ℕ → (ℕ → Bool) → Bool := fun b ω ↦ ω b
  have hνt : ν {true} = 2⁻¹ := by simp [ν]
  have hνf : ν {false} = 2⁻¹ := by simp [ν]
  have hIndep : iIndepFun (fun b ω ↦ (L b ω, A b ω)) ℙ := by
    let g : Bool → ℝ≥0∞ × Bool := fun x ↦ (h x, x)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have heq : (⋂ b ∈ S, (fun ω : ℕ → Bool ↦ g (ω b)) ⁻¹' sets b) =
        Set.pi S (fun b ↦ g ⁻¹' sets b) := by ext ω; simp
    rw [heq, Measure.infinitePi_pi _ (fun b hb ↦ measurable_of_finite g (hsets b hb))]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) b,
      Measure.map_apply (measurable_pi_apply b) (measurable_of_finite g (hsets b hb))]
    rfl
  have hLm : ∀ b, Measurable (L b) := fun b ↦ (measurable_of_finite h).comp (measurable_pi_apply b)
  have hAm : ∀ b, Measurable (A b) := fun b ↦ measurable_pi_apply b
  have hL_mean : ∀ b, ∫⁻ ω, L b ω ∂ℙ = 2 := fun b ↦ by
    have hmap := (lintegral_map (μ := ℙ) (measurable_of_finite h) (measurable_pi_apply b)).symm
    rw [show (fun ω : ℕ → Bool ↦ h (ω b)) = L b from rfl] at hmap
    rw [hmap, Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) b, lintegral_fintype]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, Bool.false_eq_true,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, h, ↓reduceIte]
    have h4 : (3 : ℝ≥0∞) + 1 = 2 * 2 := by norm_num
    rw [hνt, hνf, ← add_mul, h4, mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have hA_prob : ∀ b, ℙ {ω | A b ω = true} = ENNReal.ofReal (1 / 2) := fun b ↦ by
    change ℙ ((fun ω : ℕ → Bool ↦ ω b) ⁻¹' {true}) = _
    rw [← Measure.map_apply (measurable_pi_apply b) (measurableSet_singleton true),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) b, hνt, ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  refine ⟨ℙ, L, A, inferInstance, hIndep, fun b hc ↦ ?_, hL_mean, hA_prob, ?_⟩
  · have hv := congrFun hc (fun _ ↦ true); simp [L, h] at hv
  · rw [lintegral_elapsedTimeToFirstAsync_eq_div ℙ hIndep hLm hAm hL_mean
        ⟨by norm_num, by norm_num⟩ hA_prob,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div,
      div_eq_mul_inv, inv_inv]
    norm_num

end GeometricRenewal

section RLNCBlockRenewal

/-- Single-block joint probability weight on `(d, T, M, a) : ℕ × ℕ × ℕ × Bool`: ACK delay `d`
with law `fAck`, Bob's full-rank decoding slot `T` and received packet count `M ∈ [N, T]`, and
Eve's asynchronization indicator `a` evaluated in `blockProb N (T + d) pB pE`. -/
def rlncBlockWeight (N : ℕ) (pB pE : ℝ) (fAck : ℕ → ℝ) (s : Fin N → ZMod 2)
    (x : ℕ × ℕ × ℕ × Bool) : ℝ :=
  if N ≤ x.2.1 ∧ x.2.2.1 ∈ Finset.Icc N x.2.1 then
    fAck x.1 * blockProb N (x.2.1 + x.1) pB pE
      {ω | bobDecodeEvent x.2.1 x.2.2.1 ω.1 ω.2.2 ∧
        (if x.2.2.2 then s ∉ eveRowSpace ω.2.1 ω.2.2 else s ∈ eveRowSpace ω.2.1 ω.2.2)}
  else 0

/-- Definitional unfolding of `rlncBlockWeight`. -/
theorem rlncBlockWeight_def (N : ℕ) (pB pE : ℝ) (fAck : ℕ → ℝ) (s : Fin N → ZMod 2)
    (x : ℕ × ℕ × ℕ × Bool) :
    rlncBlockWeight N pB pE fAck s x =
      if N ≤ x.2.1 ∧ x.2.2.1 ∈ Finset.Icc N x.2.1 then
        fAck x.1 * blockProb N (x.2.1 + x.1) pB pE
          {ω | bobDecodeEvent x.2.1 x.2.2.1 ω.1 ω.2.2 ∧
            (if x.2.2.2 then s ∉ eveRowSpace ω.2.1 ω.2.2 else s ∈ eveRowSpace ω.2.1 ω.2.2)}
      else 0 := by rfl

/-- Nonnegativity of `rlncBlockWeight` for `pB, pE ∈ [0, 1]` and nonnegative `fAck`. -/
theorem rlncBlockWeight_nonneg {N : ℕ} {pB pE : ℝ} (hpB : pB ∈ Set.Icc 0 1)
    (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (s : Fin N → ZMod 2) (x : ℕ × ℕ × ℕ × Bool) :
    0 ≤ rlncBlockWeight N pB pE fAck s x := by
  rw [rlncBlockWeight_def]
  by_cases hx : N ≤ x.2.1 ∧ x.2.2.1 ∈ Finset.Icc N x.2.1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]
    exact mul_nonneg (hfAck0 x.1) (blockProb_nonneg hpB hpE _)
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]

/-- Single-block RLNC delay-rank-asynchronization probability mass function on `ℕ × ℕ × ℕ × Bool`,
constructed directly from `blockProb` and `fAck` via `hasSum_delay_rank_blockProb_one`. -/
def rlncBlockPMF (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) : PMF (ℕ × ℕ × ℕ × Bool) :=
  ⟨fun x ↦ ENNReal.ofReal (rlncBlockWeight N pB pE fAck s x), by
    have hhas : HasSum (rlncBlockWeight N pB pE fAck s) 1 :=
      (hasSum_delay_rank_blockProb_one hN hpB hpE hfAck0 hfAck1 s).congr_fun fun x ↦
        (rlncBlockWeight_def N pB pE fAck s x).symm
    have hnn : ∀ x, 0 ≤ rlncBlockWeight N pB pE fAck s x :=
      rlncBlockWeight_nonneg ⟨hpB.1.le, hpB.2⟩ hpE hfAck0 s
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable, hhas.tsum_eq, ENNReal.ofReal_one]⟩

/-- Pointwise probability mass evaluation of `rlncBlockPMF`. -/
@[simp] theorem rlncBlockPMF_apply (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) (x : ℕ × ℕ × ℕ × Bool) :
    rlncBlockPMF N hN hpB hpE hfAck0 hfAck1 s x =
      ENNReal.ofReal (rlncBlockWeight N pB pE fAck s x) := by rfl

/-- Single-block probability measure on `ℕ × ℕ × ℕ × Bool` induced by `rlncBlockPMF`. -/
def rlncBlockMeasure (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) : Measure (ℕ × ℕ × ℕ × Bool) :=
  (rlncBlockPMF N hN hpB hpE hfAck0 hfAck1 s).toMeasure

/-- Definitional unfolding of `rlncBlockMeasure`. -/
theorem rlncBlockMeasure_def (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) :
    rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s =
      (rlncBlockPMF N hN hpB hpE hfAck0 hfAck1 s).toMeasure := by rfl

/-- `rlncBlockMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRlncBlockMeasure (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) :
    IsProbabilityMeasure (rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) := by
  rw [rlncBlockMeasure_def]
  infer_instance

/-- I.i.d. multi-block RLNC product probability measure on `ℕ → ℕ × ℕ × ℕ × Bool`. -/
def rlncMultiBlockMeasure (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) :
    Measure (ℕ → ℕ × ℕ × ℕ × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s)

/-- Definitional unfolding of `rlncMultiBlockMeasure`. -/
theorem rlncMultiBlockMeasure_def (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) :
    rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s =
      Measure.infinitePi (fun _ : ℕ ↦ rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) := by rfl

/-- `rlncMultiBlockMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRlncMultiBlockMeasure (N : ℕ) (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) :
    IsProbabilityMeasure (rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) := by
  rw [rlncMultiBlockMeasure_def]
  infer_instance

/-- Wall-clock duration `τq * (T + d)` of block `b` under multi-block trajectory `ω`, where
`T = (ω b).2.1` is Bob's decoding slot and `d = (ω b).1` is the ACK delay. -/
def rlncBlockDuration (τq : ℝ) (b : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × Bool) : ℝ :=
  τq * (((ω b).2.1 + (ω b).1 : ℕ) : ℝ)

/-- Definitional unfolding of `rlncBlockDuration`. -/
theorem rlncBlockDuration_def (τq : ℝ) (b : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × Bool) :
    rlncBlockDuration τq b ω = τq * (((ω b).2.1 + (ω b).1 : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `rlncBlockDuration` whenever `0 ≤ τq`. -/
theorem rlncBlockDuration_nonneg {τq : ℝ} (hτq : 0 ≤ τq) (b : ℕ)
    (ω : ℕ → ℕ × ℕ × ℕ × Bool) : 0 ≤ rlncBlockDuration τq b ω := by
  rw [rlncBlockDuration_def]
  exact mul_nonneg hτq (Nat.cast_nonneg _)

/-- Measurability of `rlncBlockDuration τq b`. -/
theorem measurable_rlncBlockDuration (τq : ℝ) (b : ℕ) :
    Measurable (rlncBlockDuration τq b) := by
  have h : rlncBlockDuration τq b =
      (fun x : ℕ × ℕ × ℕ × Bool ↦ τq * (((x.2.1 + x.1 : ℕ) : ℝ))) ∘ (fun ω ↦ ω b) :=
    funext fun ω ↦ rlncBlockDuration_def τq b ω
  rw [h]
  exact (measurable_of_countable _).comp (measurable_pi_apply b)

/-- Eavesdropper asynchronization indicator of block `b` under multi-block trajectory `ω`. -/
def rlncBlockAsync (b : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × Bool) : Bool :=
  (ω b).2.2.2

/-- Definitional unfolding of `rlncBlockAsync`. -/
theorem rlncBlockAsync_def (b : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × Bool) :
    rlncBlockAsync b ω = (ω b).2.2.2 := by rfl

/-- Measurability of `rlncBlockAsync b`. -/
theorem measurable_rlncBlockAsync (b : ℕ) : Measurable (rlncBlockAsync b) := by
  have h : rlncBlockAsync b = (fun x : ℕ × ℕ × ℕ × Bool ↦ x.2.2.2) ∘ (fun ω ↦ ω b) :=
    funext fun ω ↦ rlncBlockAsync_def b ω
  rw [h]
  exact (measurable_of_countable _).comp (measurable_pi_apply b)

/-- Mutual independence across blocks `b : ℕ` of the coupled block pairs
`(rlncBlockDuration τq b, rlncBlockAsync b)` under `rlncMultiBlockMeasure`. -/
theorem iIndepFun_rlncMultiBlock {N : ℕ} (hN : 1 ≤ N) (τq : ℝ) {pB pE : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) :
    iIndepFun (fun b ω ↦ (rlncBlockDuration τq b ω, rlncBlockAsync b ω))
      (rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) := by
  rw [rlncMultiBlockMeasure_def]
  have hfn : (fun b ω ↦ (rlncBlockDuration τq b ω, rlncBlockAsync b ω)) =
      fun b (ω : ℕ → ℕ × ℕ × ℕ × Bool) ↦
        (τq * (((ω b).2.1 + (ω b).1 : ℕ) : ℝ), (ω b).2.2.2) := by
    ext b ω <;> simp [rlncBlockDuration_def, rlncBlockAsync_def]
  rw [hfn]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (X := fun _ (x : ℕ × ℕ × ℕ × Bool) ↦ (τq * (((x.2.1 + x.1 : ℕ) : ℝ)), x.2.2.2))
    (fun _ ↦ measurable_of_countable _)

private lemma sum_bobJointRankPmf_eq_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) (pB : ℝ)
    {T : ℕ} (hNT : N ≤ T) :
    ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M = bobAckTimePmf N pB T := by
  rw [bobAckTimePmf_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hN, hNT⟩)]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  exact (bobF1Exact_mul_bobF2_mul_bobF3 (le_trans hN (Finset.mem_Icc.mp hM).1) N T pB).symm

private lemma lintegral_ofReal_rlncBlockDur_eq {N : ℕ} (hN : 1 ≤ N) {τq pB pE : ℝ}
    (hτq : 0 ≤ τq) (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1)
    (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d)) (s : Fin N → ZMod 2) :
    ∫⁻ x : ℕ × ℕ × ℕ × Bool, ENNReal.ofReal (τq * (((x.2.1 + x.1 : ℕ) : ℝ)))
        ∂(rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) =
      ENNReal.ofReal
        (τq * (((N : ℝ) + erdosBorweinPartial N) / pB + ∑' d : ℕ, (d : ℝ) * fAck d)) := by
  have hpB_Icc : pB ∈ Set.Icc 0 1 := ⟨hpB.1.le, hpB.2⟩
  let dur : ℕ × ℕ × ℕ × Bool → ℝ := fun x ↦ τq * (((x.2.1 + x.1 : ℕ) : ℝ))
  have hdur_nn : ∀ x, 0 ≤ dur x := fun x ↦ mul_nonneg hτq (Nat.cast_nonneg _)
  let e : ((ℕ × ℕ) × ℕ) × Bool ≃ ℕ × ℕ × ℕ × Bool :=
    { toFun := fun p ↦ (p.1.1.1, p.1.1.2, p.1.2, p.2)
      invFun := fun q ↦ (((q.1, q.2.1), q.2.2.1), q.2.2.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hterm : ∀ x : ℕ × ℕ × ℕ × Bool,
      ENNReal.ofReal (dur x) * rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s {x} =
        ENNReal.ofReal (dur x * rlncBlockWeight N pB pE fAck s x) := fun x ↦ by
    rw [rlncBlockMeasure_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      rlncBlockPMF_apply, ← ENNReal.ofReal_mul (hdur_nn x)]
  have hbool : ∀ y : (ℕ × ℕ) × ℕ,
      (∑' a : Bool, ENNReal.ofReal
          (dur (e (y, a)) * rlncBlockWeight N pB pE fAck s (e (y, a)))) =
        ENNReal.ofReal (if N ≤ y.1.2 ∧ y.2 ∈ Finset.Icc N y.1.2 then
          τq * (((y.1.2 + y.1.1 : ℕ) : ℝ)) * fAck y.1.1 * bobJointRankPmf N pB y.1.2 y.2
        else 0) := by
    intro y
    rw [tsum_fintype, Fintype.sum_bool]
    dsimp only [e, Equiv.coe_fn_mk, dur]
    by_cases hy : N ≤ y.1.2 ∧ y.2 ∈ Finset.Icc N y.1.2
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy), rlncBlockWeight_def,
        rlncBlockWeight_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hy),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hdt_nn : 0 ≤ τq * (((y.1.2 + y.1.1 : ℕ) : ℝ)) := mul_nonneg hτq (Nat.cast_nonneg _)
      rw [← ENNReal.ofReal_add
          (mul_nonneg hdt_nn (mul_nonneg (hfAck0 y.1.1) (blockProb_nonneg hpB_Icc hpE _)))
          (mul_nonneg hdt_nn (mul_nonneg (hfAck0 y.1.1) (blockProb_nonneg hpB_Icc hpE _))),
        ← mul_add, ← mul_add, ← mul_assoc,
        blockProb_bobDecodeEvent_and_mem_add_notMem hN hy.1 (Nat.le_add_right y.1.2 y.1.1)
          pB pE hy.2 s]
    · simp only [hy, ↓reduceIte, rlncBlockWeight_def, mul_zero, ENNReal.ofReal_zero, add_zero]
  have hM_sum : ∀ p : ℕ × ℕ,
      (∑' M : ℕ, ENNReal.ofReal (if N ≤ p.2 ∧ M ∈ Finset.Icc N p.2 then
          τq * (((p.2 + p.1 : ℕ) : ℝ)) * fAck p.1 * bobJointRankPmf N pB p.2 M else 0)) =
        ENNReal.ofReal (τq * (((p.2 + p.1 : ℕ) : ℝ)) * fAck p.1 * bobAckTimePmf N pB p.2) := by
    intro p
    by_cases hNT : N ≤ p.2
    · rw [tsum_eq_sum (s := Finset.Icc N p.2) fun M hM ↦ by
        have hnot : ¬ (N ≤ p.2 ∧ M ∈ Finset.Icc N p.2) := fun hp ↦ hM hp.2
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), ENNReal.ofReal_zero]]
      have hcongr :
          (∑ M ∈ Finset.Icc N p.2, ENNReal.ofReal (if N ≤ p.2 ∧ M ∈ Finset.Icc N p.2 then
              τq * (((p.2 + p.1 : ℕ) : ℝ)) * fAck p.1 * bobJointRankPmf N pB p.2 M else 0)) =
            ∑ M ∈ Finset.Icc N p.2, ENNReal.ofReal
              (τq * (((p.2 + p.1 : ℕ) : ℝ)) * fAck p.1 * bobJointRankPmf N pB p.2 M) :=
        Finset.sum_congr rfl fun M hM ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hNT, hM⟩)]
      rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun M _ ↦ mul_nonneg
            (mul_nonneg (mul_nonneg hτq (Nat.cast_nonneg _)) (hfAck0 p.1))
            (bobJointRankPmf_nonneg N p.2 M hpB_Icc),
        ← Finset.mul_sum, sum_bobJointRankPmf_eq_bobAckTimePmf hN pB hNT]
    · have hz : ∀ M : ℕ, ENNReal.ofReal (if N ≤ p.2 ∧ M ∈ Finset.Icc N p.2 then
          τq * (((p.2 + p.1 : ℕ) : ℝ)) * fAck p.1 * bobJointRankPmf N pB p.2 M else 0) = 0 :=
        fun M ↦ by
          have hnot : ¬ (N ≤ p.2 ∧ M ∈ Finset.Icc N p.2) := fun hp ↦ hNT hp.1
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), ENNReal.ofReal_zero]
      simp_rw [hz, tsum_zero]
      rw [bobAckTimePmf_of_lt pB (Nat.not_le.mp hNT), mul_zero, ENNReal.ofReal_zero]
  have hg₁ : HasSum (fun p : ℕ × ℕ ↦ fAck p.1 * ((p.2 : ℝ) * bobAckTimePmf N pB p.2))
      (((N : ℝ) + erdosBorweinPartial N) / pB) := by
    have h := hfAck1.mul (hasSum_mul_bobAckTimePmf hN hpB)
      (hfAck1.summable.mul_of_nonneg (summable_mul_bobAckTimePmf hN hpB) hfAck0
        fun T ↦ mul_nonneg (Nat.cast_nonneg T) (bobAckTimePmf_nonneg N T hpB_Icc))
    simpa only [one_mul] using h
  have hg₂ : HasSum (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * fAck p.1) * bobAckTimePmf N pB p.2)
      (∑' d : ℕ, (d : ℝ) * fAck d) := by
    have h := hfAck_sum.hasSum.mul (hasSum_bobAckTimePmf hN hpB)
      (hfAck_sum.mul_of_nonneg (summable_bobAckTimePmf hN hpB)
        (fun d ↦ mul_nonneg (Nat.cast_nonneg d) (hfAck0 d))
        fun T ↦ bobAckTimePmf_nonneg N T hpB_Icc)
    simpa only [mul_one] using h
  have hg : HasSum
      (fun p : ℕ × ℕ ↦ τq * (((p.2 + p.1 : ℕ) : ℝ)) * fAck p.1 * bobAckTimePmf N pB p.2)
      (τq * (((N : ℝ) + erdosBorweinPartial N) / pB + ∑' d : ℕ, (d : ℝ) * fAck d)) :=
    ((hg₁.add hg₂).mul_left τq).congr_fun fun p ↦ by push_cast; ring
  have hg_nn : ∀ p : ℕ × ℕ,
      0 ≤ τq * (((p.2 + p.1 : ℕ) : ℝ)) * fAck p.1 * bobAckTimePmf N pB p.2 := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg hτq (Nat.cast_nonneg _)) (hfAck0 p.1))
      (bobAckTimePmf_nonneg N p.2 hpB_Icc)
  change ∫⁻ x : ℕ × ℕ × ℕ × Bool, ENNReal.ofReal (dur x)
      ∂(rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) = _
  rw [MeasureTheory.lintegral_countable']
  simp_rw [hterm]
  rw [← Equiv.tsum_eq e, tsum_prod']
  simp_rw [hbool]
  rw [tsum_prod']
  simp_rw [hM_sum]
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg.summable, hg.tsum_eq]

/-- Integrability of the single-block wall-clock duration `rlncBlockDuration τq b` under
`rlncMultiBlockMeasure` whenever `0 ≤ τq` and `fAck` has finite first moment. -/
theorem integrable_rlncBlockDuration {N : ℕ} (hN : 1 ≤ N) {τq pB pE : ℝ} (hτq : 0 ≤ τq)
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1)
    (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d)) (s : Fin N → ZMod 2) (b : ℕ) :
    Integrable (rlncBlockDuration τq b) (rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) := by
  let dur : ℕ × ℕ × ℕ × Bool → ℝ := fun x ↦ τq * (((x.2.1 + x.1 : ℕ) : ℝ))
  have hdur_int : Integrable dur (rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) := by
    refine ⟨(measurable_of_countable dur).aestronglyMeasurable, ?_⟩
    have hen : (fun x ↦ ‖dur x‖ₑ) = fun x ↦ ENNReal.ofReal (dur x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hτq (Nat.cast_nonneg _))]
    rw [HasFiniteIntegral, hen,
      lintegral_ofReal_rlncBlockDur_eq hN hτq hpB hpE hfAck0 hfAck1 hfAck_sum s]
    exact ENNReal.ofReal_lt_top
  have hmap : (rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s).map (fun ω ↦ ω b) =
      rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s := by
    rw [rlncMultiBlockMeasure_def, Measure.infinitePi_map_eval]
  rw [← hmap] at hdur_int
  have heq : rlncBlockDuration τq b = fun ω ↦ dur (ω b) :=
    funext fun ω ↦ rlncBlockDuration_def τq b ω
  rw [heq]
  exact (integrable_map_measure (measurable_of_countable dur).aestronglyMeasurable
    (measurable_pi_apply b).aemeasurable).mp hdur_int

/-- Exact expected single-block duration under `rlncMultiBlockMeasure`:
`∫ ω, rlncBlockDuration τq b ω ∂(rlncMultiBlockMeasure ...) = τq * ((N + δ_N) / pB + μAck)`. -/
theorem integral_rlncBlockDuration_eq {N : ℕ} (hN : 1 ≤ N) {τq pB pE : ℝ} (hτq : 0 ≤ τq)
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1)
    (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d)) (s : Fin N → ZMod 2) (b : ℕ) :
    ∫ ω, rlncBlockDuration τq b ω ∂(rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s) =
      τq * (((N : ℝ) + erdosBorweinPartial N) / pB + ∑' d : ℕ, (d : ℝ) * fAck d) := by
  let dur : ℕ × ℕ × ℕ × Bool → ℝ := fun x ↦ τq * (((x.2.1 + x.1 : ℕ) : ℝ))
  have hmap : (rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s).map (fun ω ↦ ω b) =
      rlncBlockMeasure N hN hpB hpE hfAck0 hfAck1 s := by
    rw [rlncMultiBlockMeasure_def, Measure.infinitePi_map_eval]
  have heq : rlncBlockDuration τq b = fun ω ↦ dur (ω b) :=
    funext fun ω ↦ rlncBlockDuration_def τq b ω
  rw [heq, ← integral_map (measurable_pi_apply b).aemeasurable
      (measurable_of_countable dur).aestronglyMeasurable,
    hmap, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg hτq (Nat.cast_nonneg _))
      (measurable_of_countable dur).aestronglyMeasurable,
    lintegral_ofReal_rlncBlockDur_eq hN hτq hpB hpE hfAck0 hfAck1 hfAck_sum s]
  exact ENNReal.toReal_ofReal (mul_nonneg hτq (add_nonneg
    (div_nonneg (add_nonneg (Nat.cast_nonneg N) (erdosBorweinPartial_nonneg N)) hpB.1.le)
    (tsum_nonneg fun d ↦ mul_nonneg (Nat.cast_nonneg d) (hfAck0 d))))

/-- Exact per-block asynchronization probability under `rlncMultiBlockMeasure`: for every
nonzero state `s ≠ 0` and every block `b : ℕ`,
`(rlncMultiBlockMeasure ...) {ω | rlncBlockAsync b ω = true} =`
`ENNReal.ofReal (asyncProbExact N pB pE fAck)`. -/
theorem measure_rlncBlockAsync_eq {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) {s : Fin N → ZMod 2}
    (hs : s ≠ 0) (b : ℕ) :
    rlncMultiBlockMeasure N hN hpB hpE hfAck0 hfAck1 s
        {ω | rlncBlockAsync b ω = true} =
      ENNReal.ofReal (asyncProbExact N pB pE fAck) := by
  let S : Set (ℕ × ℕ × ℕ × Bool) := {x | x.2.2.2 = true}
  have hS : MeasurableSet S :=
    (measurable_of_countable (fun x : ℕ × ℕ × ℕ × Bool ↦ x.2.2.2)) (measurableSet_singleton true)
  have hpre : {ω | rlncBlockAsync b ω = true} = (fun ω ↦ ω b) ⁻¹' S :=
    Set.ext fun ω ↦ by simp [S, rlncBlockAsync_def]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply b) hS, rlncMultiBlockMeasure_def,
    Measure.infinitePi_map_eval, rlncBlockMeasure_def, PMF.toMeasure_apply _ hS]
  let e : (ℕ × ℕ × ℕ) × Bool ≃ ℕ × ℕ × ℕ × Bool :=
    { toFun := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2)
      invFun := fun q ↦ ((q.1, q.2.1, q.2.2.1), q.2.2.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let F : ℕ × ℕ × ℕ → ℝ := fun y ↦
    if N ≤ y.2.1 ∧ y.2.2 ∈ Finset.Icc N y.2.1 then
      fAck y.1 * blockProb N (y.2.1 + y.1) pB pE
        {ω | bobDecodeEvent y.2.1 y.2.2 ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2}
    else 0
  have hinner : ∀ y : ℕ × ℕ × ℕ,
      (∑' a : Bool, S.indicator (rlncBlockPMF N hN hpB hpE hfAck0 hfAck1 s) (e (y, a))) =
        ENNReal.ofReal (F y) := fun y ↦ by
    rw [tsum_fintype, Fintype.sum_bool]
    have hmem : e (y, true) ∈ S := rfl
    have hnot : e (y, false) ∉ S := by simp [S, e]
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero, rlncBlockPMF_apply]
    dsimp only [e, Equiv.coe_fn_mk, F]
    rw [rlncBlockWeight_def]
    simp
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (hfAck0 y.1) (blockProb_nonneg ⟨hpB.1.le, hpB.2⟩ hpE _)
    · exact le_rfl
  have hF_sum : Summable F := by
    have hinj : Function.Injective (fun y : ℕ × ℕ × ℕ ↦ (y.1, y.2.1, y.2.2, true)) :=
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa using h
    have hhas : HasSum (rlncBlockWeight N pB pE fAck s) 1 :=
      (hasSum_delay_rank_blockProb_one hN hpB hpE hfAck0 hfAck1 s).congr_fun fun x ↦
        (rlncBlockWeight_def N pB pE fAck s x).symm
    exact (hhas.summable.comp_injective hinj).congr fun y ↦ by
      dsimp only [Function.comp_apply, F]
      rw [rlncBlockWeight_def]
      simp
  rw [← Equiv.tsum_eq e, tsum_prod']
  simp_rw [hinner]
  rw [← ENNReal.ofReal_tsum_of_nonneg hF0 hF_sum,
    tsum_delay_rank_blockProb_eq_asyncProbExact hN hpB hpE hfAck0 hfAck1 hs]

/-- Corollary 3 (`\label{Theorem:T_asy}`, `\label{eq:T_asy}`): under the genuine i.i.d. RLNC
multi-block product measure `rlncMultiBlockMeasure` constructed directly from `blockProb` and
`fAck` (with no mean or probability assumptions), the expected elapsed wall-clock time to the
first eavesdropper asynchronization incidence equals `tauAsyExact`. -/
theorem integral_elapsedTimeToFirstAsyncReal_rlncMultiBlock_eq_tauAsyExact
    {N : ℕ} (hN : 1 ≤ N) {τq pB pE : ℝ} (hτq : 0 ≤ τq) (hpB : pB ∈ Set.Ioc 0 1)
    (hpE : pE ∈ Set.Ico 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d))
    (hpos : ∃ d, 0 < fAck d) {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    ∫ ω, elapsedTimeToFirstAsyncReal (rlncBlockDuration τq) rlncBlockAsync ω
        ∂(rlncMultiBlockMeasure N hN hpB ⟨hpE.1, hpE.2.le⟩ hfAck0 hfAck1 s) =
      tauAsyExact N τq pB (∑' d : ℕ, (d : ℝ) * fAck d) (asyncProbExact N pB pE fAck) := by
  have hpE_Icc : pE ∈ Set.Icc 0 1 := ⟨hpE.1, hpE.2.le⟩
  let ℙ := rlncMultiBlockMeasure N hN hpB hpE_Icc hfAck0 hfAck1 s
  have hpAsy : asyncProbExact N pB pE fAck ∈ Set.Ioc 0 1 :=
    ⟨asyncProbExact_pos hN hpB hpE hfAck0 hfAck1 hpos,
      asyncProbExact_le_one hN ⟨hpB.1.le, hpB.2⟩ hpE_Icc hfAck0 hfAck1⟩
  rw [integral_elapsedTimeToFirstAsyncReal_eq_div ℙ
      (iIndepFun_rlncMultiBlock hN τq hpB hpE_Icc hfAck0 hfAck1 s)
      (measurable_rlncBlockDuration τq)
      (integrable_rlncBlockDuration hN hτq hpB hpE_Icc hfAck0 hfAck1 hfAck_sum s)
      (rlncBlockDuration_nonneg hτq)
      measurable_rlncBlockAsync
      hpAsy
      (measure_rlncBlockAsync_eq hN hpB hpE_Icc hfAck0 hfAck1 hs)
      (integral_rlncBlockDuration_eq hN hτq hpB hpE_Icc hfAck0 hfAck1 hfAck_sum s),
    tauAsyExact_def]
  ring

end RLNCBlockRenewal

/-! ### 2. Erdős–Borwein Constant and Surrogate Disproof -/

section ErdosBorwein

private lemma two_pow_succ_sub_one_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
  have hle : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
  linarith

private lemma erdosBorweinPartial_eq_sum_range (N : ℕ) :
    erdosBorweinPartial N = ∑ k ∈ Finset.range N, 1 / ((2 : ℝ) ^ (k + 1) - 1) := by
  rw [erdosBorweinPartial_def]
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]

/-- Step recurrence `erdosBorweinPartial (N + 1) = erdosBorweinPartial N + 1 / (2^{N+1} - 1)`. -/
theorem erdosBorweinPartial_succ (N : ℕ) :
    erdosBorweinPartial (N + 1) = erdosBorweinPartial N + 1 / ((2 : ℝ) ^ (N + 1) - 1) := by
  rw [erdosBorweinPartial_eq_sum_range, erdosBorweinPartial_eq_sum_range, Finset.sum_range_succ]

/-- Summability of the Erdős–Borwein series `∑_{k=0}^∞ 1 / (2^{k+1} - 1)`. -/
theorem summable_erdosBorwein : Summable (fun k : ℕ ↦ 1 / ((2 : ℝ) ^ (k + 1) - 1)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg zero_le_one (two_pow_succ_sub_one_pos k).le)
    (fun k ↦ ?_) summable_geometric_two
  rw [one_div_pow]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Strict monotonicity of the finite coupon-collector overhead `erdosBorweinPartial`. -/
theorem strictMono_erdosBorweinPartial : StrictMono erdosBorweinPartial :=
  strictMono_nat_of_lt_succ fun N ↦ by
    rw [erdosBorweinPartial_succ]; linarith [div_pos zero_lt_one (two_pow_succ_sub_one_pos N)]

/-- Convergence of `erdosBorweinPartial N` to `erdosBorweinConst` as `N → ∞`. -/
theorem tendsto_erdosBorweinPartial :
    Tendsto erdosBorweinPartial atTop (𝓝 erdosBorweinConst) := by
  rw [show erdosBorweinPartial = fun N ↦ ∑ k ∈ Finset.range N, 1 / ((2 : ℝ) ^ (k + 1) - 1) from
    funext erdosBorweinPartial_eq_sum_range, erdosBorweinConst_def]
  exact summable_erdosBorwein.hasSum.tendsto_sum_nat

private lemma erdosBorwein_tail_eq_tsum (N : ℕ) :
    erdosBorweinConst - erdosBorweinPartial N =
      ∑' j : ℕ, 1 / ((2 : ℝ) ^ (N + 1 + j) - 1) := by
  rw [erdosBorweinConst_def, erdosBorweinPartial_eq_sum_range,
    ← Summable.sum_add_tsum_nat_add N summable_erdosBorwein, add_sub_cancel_left]
  exact tsum_congr fun j ↦ by rw [show j + N + 1 = N + 1 + j by omega]

private lemma summable_erdosBorwein_tail (N : ℕ) :
    Summable (fun j : ℕ ↦ 1 / ((2 : ℝ) ^ (N + 1 + j) - 1)) :=
  ((summable_nat_add_iff N).mpr summable_erdosBorwein).congr fun j ↦ by
    rw [show j + N + 1 = N + 1 + j by omega]

/-- Sharp lower geometric tail bound: for every `N : ℕ`,
`((2 : ℝ) ^ N)⁻¹ < erdosBorweinConst - erdosBorweinPartial N`. -/
theorem inv_two_pow_lt_erdosBorwein_tail (N : ℕ) :
    ((2 : ℝ) ^ N)⁻¹ < erdosBorweinConst - erdosBorweinPartial N := by
  rw [erdosBorwein_tail_eq_tsum N]
  let g : ℕ → ℝ := fun j ↦ (((2 : ℝ) ^ N)⁻¹ * 2⁻¹) * (2⁻¹ : ℝ) ^ j
  have hg_sum : Summable g :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg_tsum : (∑' j : ℕ, g j) = ((2 : ℝ) ^ N)⁻¹ := by
    simp only [g]; rw [tsum_mul_left, tsum_geometric_inv_two]; ring
  rw [← hg_tsum]
  refine Summable.tsum_lt_tsum (i := 0) (fun j ↦ ?_) ?_ hg_sum (summable_erdosBorwein_tail N)
  · have hpow_eq : g j = 1 / (2 : ℝ) ^ (N + 1 + j) := by
      simp only [g, one_div, pow_add, pow_one, inv_pow, mul_inv]
    have heq_exp : N + 1 + j = (N + j) + 1 := by omega
    rw [hpow_eq, heq_exp]
    exact ((one_div_lt_one_div (by positivity) (two_pow_succ_sub_one_pos (N + j))).mpr
      (by linarith)).le
  · simp only [g, pow_zero, mul_one, add_zero]
    have hpow_eq : ((2 : ℝ) ^ N)⁻¹ * 2⁻¹ = 1 / (2 : ℝ) ^ (N + 1) := by
      rw [one_div, pow_succ, mul_inv]
    rw [hpow_eq]
    exact (one_div_lt_one_div (by positivity) (two_pow_succ_sub_one_pos N)).mpr (by linarith)

/-- Every finite overhead sum `erdosBorweinPartial N` is strictly below `erdosBorweinConst`. -/
theorem erdosBorweinPartial_lt_const (N : ℕ) : erdosBorweinPartial N < erdosBorweinConst := by
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
  linarith [inv_two_pow_lt_erdosBorwein_tail N]

/-- Sharp upper geometric tail bound: for every `N : ℕ`,
`erdosBorweinConst - erdosBorweinPartial N ≤ 2 / ((2 : ℝ) ^ (N + 1) - 1)`. -/
theorem erdosBorwein_tail_le_two_div (N : ℕ) :
    erdosBorweinConst - erdosBorweinPartial N ≤ 2 / ((2 : ℝ) ^ (N + 1) - 1) := by
  rw [erdosBorwein_tail_eq_tsum N]
  let u : ℕ → ℝ := fun j ↦ (1 / ((2 : ℝ) ^ (N + 1) - 1)) * (2⁻¹ : ℝ) ^ j
  have hu_sum : Summable u := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hu_tsum : (∑' j : ℕ, u j) = 2 / ((2 : ℝ) ^ (N + 1) - 1) := by
    simp only [u]; rw [tsum_mul_left, tsum_geometric_inv_two]; ring
  rw [← hu_tsum]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_erdosBorwein_tail N) hu_sum
  have h1j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (N + 1 + j) = (2 : ℝ) ^ j * (2 : ℝ) ^ (N + 1) := by
    rw [pow_add, mul_comm]
  have hrew : u j = 1 / ((2 : ℝ) ^ j * ((2 : ℝ) ^ (N + 1) - 1)) := by
    simp only [u, one_div, inv_pow]; rw [mul_inv, mul_comm]
  rw [hrew]
  exact one_div_le_one_div_of_le (mul_pos (by positivity) (two_pow_succ_sub_one_pos N))
    (by linarith)

/-- Rational upper bound at `N = 7`: `erdosBorweinPartial 7 < 8 / 5`. -/
theorem erdosBorweinPartial_seven_lt : erdosBorweinPartial 7 < 8 / 5 := by
  rw [erdosBorweinPartial_eq_sum_range]; norm_num [Finset.sum_range_succ]

/-- Rational lower bound at `N = 8`: `8 / 5 < erdosBorweinPartial 8`. -/
theorem erdosBorweinPartial_eight_gt : 8 / 5 < erdosBorweinPartial 8 := by
  rw [erdosBorweinPartial_eq_sum_range]; norm_num [Finset.sum_range_succ]

/-- Sharp rational enclosure `1602 / 1000 < erdosBorweinConst < 1607 / 1000`. -/
theorem erdosBorweinConst_bounds :
    1602 / 1000 < erdosBorweinConst ∧ erdosBorweinConst < 1607 / 1000 := by
  have hlo : 1602 / 1000 < erdosBorweinPartial 8 := by
    rw [erdosBorweinPartial_eq_sum_range]; norm_num [Finset.sum_range_succ]
  have hhi : erdosBorweinPartial 8 + 2 / ((2 : ℝ) ^ (8 + 1) - 1) < 1607 / 1000 := by
    rw [erdosBorweinPartial_eq_sum_range]; norm_num [Finset.sum_range_succ]
  exact ⟨hlo.trans (erdosBorweinPartial_lt_const 8), by linarith [erdosBorwein_tail_le_two_div 8]⟩

/-- For all `N ≤ 7`, `erdosBorweinPartial N < 8 / 5`. -/
theorem erdosBorweinPartial_lt_eight_fifths_of_le {N : ℕ} (hN : N ≤ 7) :
    erdosBorweinPartial N < 8 / 5 :=
  (strictMono_erdosBorweinPartial.monotone hN).trans_lt erdosBorweinPartial_seven_lt

/-- For all `8 ≤ N`, `8 / 5 < erdosBorweinPartial N`. -/
theorem eight_fifths_lt_erdosBorweinPartial_of_ge {N : ℕ} (hN : 8 ≤ N) :
    8 / 5 < erdosBorweinPartial N :=
  erdosBorweinPartial_eight_gt.trans_le (strictMono_erdosBorweinPartial.monotone hN)

/-- Exact finite-block overhead never equals `8 / 5`: `∀ N : ℕ, erdosBorweinPartial N ≠ 8 / 5`. -/
theorem erdosBorweinPartial_ne_eight_fifths (N : ℕ) : erdosBorweinPartial N ≠ 8 / 5 := by
  rcases le_or_gt N 7 with hle | hgt
  · exact (erdosBorweinPartial_lt_eight_fifths_of_le hle).ne
  · exact (eight_fifths_lt_erdosBorweinPartial_of_ge hgt).ne'

/-- Strict underestimate for small blocks `N ≤ 7`: `tauAsyExact < tauAsyPaper` for all positive
`τq`, `pB`, `pAsy` and any `μAck`. -/
theorem tauAsyExact_lt_tauAsyPaper_of_le {N : ℕ} (hN : N ≤ 7) {τq pB : ℝ} (μAck : ℝ) {pAsy : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) (hpAsy : 0 < pAsy) :
    tauAsyExact N τq pB μAck pAsy < tauAsyPaper N τq pB μAck pAsy := by
  rw [tauAsyExact_def, tauAsyPaper_def]
  have hd : (τq / pAsy) * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) -
      (τq / pAsy) * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) =
      (τq / (pAsy * pB)) * ((8 / 5 : ℝ) - erdosBorweinPartial N) := by
    field_simp [hpB.ne', hpAsy.ne']; ring
  linarith [mul_pos (div_pos hτq (mul_pos hpAsy hpB))
    (sub_pos.mpr (erdosBorweinPartial_lt_eight_fifths_of_le hN))]

/-- Strict overestimate for blocks `8 ≤ N`: `tauAsyPaper < tauAsyExact` for all positive
`τq`, `pB`, `pAsy` and any `μAck`. -/
theorem tauAsyPaper_lt_tauAsyExact_of_ge {N : ℕ} (hN : 8 ≤ N) {τq pB : ℝ} (μAck : ℝ) {pAsy : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) (hpAsy : 0 < pAsy) :
    tauAsyPaper N τq pB μAck pAsy < tauAsyExact N τq pB μAck pAsy := by
  rw [tauAsyExact_def, tauAsyPaper_def]
  have hd : (τq / pAsy) * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) -
      (τq / pAsy) * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) =
      (τq / (pAsy * pB)) * (erdosBorweinPartial N - (8 / 5 : ℝ)) := by
    field_simp [hpB.ne', hpAsy.ne']; ring
  linarith [mul_pos (div_pos hτq (mul_pos hpAsy hpB))
    (sub_pos.mpr (eight_fifths_lt_erdosBorweinPartial_of_ge hN))]

/-- For every `N : ℕ`, any `μAck : ℝ`, and strictly positive `τq`, `pB`, `pAsy`,
`tauAsyExact N τq pB μAck pAsy ≠ tauAsyPaper N τq pB μAck pAsy`. -/
theorem tauAsyExact_ne_tauAsyPaper (N : ℕ) {τq pB : ℝ} (μAck : ℝ) {pAsy : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) (hpAsy : 0 < pAsy) :
    tauAsyExact N τq pB μAck pAsy ≠ tauAsyPaper N τq pB μAck pAsy := by
  rcases le_or_gt N 7 with hle | hgt
  · exact (tauAsyExact_lt_tauAsyPaper_of_le hle μAck hτq hpB hpAsy).ne
  · exact (tauAsyPaper_lt_tauAsyExact_of_ge hgt μAck hτq hpB hpAsy).ne'

end ErdosBorwein

/-! ### 3. Brute-Force Resynchronization Complexity and GPU Benchmark -/

section BruteForceComplexity

/-- Single-block exhaustive brute-force resynchronization search time
`(|weightShell (Fin N) (ZMod 2) D| · D) · cE⁻¹` required to test all weight-`D` candidate
synchronization states at `D` packet additions per candidate and capacity `cE` evaluations/s. -/
def resyncSearchTime (N D : ℕ) (cE : ℝ) : ℝ :=
  ((TauCeti.weightShell (Fin N) (ZMod 2) D).card : ℝ) * (D : ℝ) * cE⁻¹

/-- Definitional unfolding of `resyncSearchTime`. -/
theorem resyncSearchTime_def (N D : ℕ) (cE : ℝ) :
    resyncSearchTime N D cE =
      ((TauCeti.weightShell (Fin N) (ZMod 2) D).card : ℝ) * (D : ℝ) * cE⁻¹ := by rfl

/-- Binomial evaluation of `resyncSearchTime` via `card_weightShell_zmod_two`. -/
@[simp, grind =] theorem resyncSearchTime_eq_choose (N D : ℕ) (cE : ℝ) :
    resyncSearchTime N D cE = (N.choose D : ℝ) * (D : ℝ) * cE⁻¹ := by
  rw [resyncSearchTime_def, card_weightShell_zmod_two]

/-- Zero-dummy specialization of `resyncSearchTime`. -/
theorem resyncSearchTime_zero_dummy (N : ℕ) (cE : ℝ) :
    resyncSearchTime N 0 cE = 0 := by simp [resyncSearchTime_eq_choose]

/-- Nonnegativity of `resyncSearchTime` for nonnegative `cE`. -/
theorem resyncSearchTime_nonneg (N D : ℕ) {cE : ℝ} (hcE : 0 ≤ cE) :
    0 ≤ resyncSearchTime N D cE := by
  rw [resyncSearchTime_eq_choose]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (inv_nonneg.mpr hcE)

/-- Strict positivity of `resyncSearchTime` when `1 ≤ D ≤ N` and `0 < cE`. -/
theorem resyncSearchTime_pos {N D : ℕ} {cE : ℝ} (hD : 1 ≤ D) (hDN : D ≤ N) (hcE : 0 < cE) :
    0 < resyncSearchTime N D cE := by
  rw [resyncSearchTime_eq_choose]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hDN)) (Nat.cast_pos.mpr hD))
    (inv_pos.mpr hcE)

/-- Exact renewal-rate identity: dividing single-block search time `resyncSearchTime N D cE` by
`tauAsyExact N τq pB μAck pAsy` yields `tauCmpExact N D τq pB μAck pAsy cE`. -/
theorem resyncSearchTime_div_tauAsyExact {N : ℕ} (D : ℕ) {τq pB μAck pAsy : ℝ} (cE : ℝ)
    (hN : 1 ≤ N) (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) (hpAsy : 0 < pAsy) :
    resyncSearchTime N D cE / tauAsyExact N τq pB μAck pAsy =
      tauCmpExact N D τq pB μAck pAsy cE := by
  rw [resyncSearchTime_eq_choose, tauAsyExact_def, tauCmpExact_def]
  have hden : (N : ℝ) + erdosBorweinPartial N + pB * μAck ≠ 0 :=
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hN) (erdosBorweinPartial_nonneg N))
      (mul_nonneg hpB.le hμAck)).ne'
  field_simp [hτq.ne', hpB.ne', hpAsy.ne', hden]

/-- Surrogate renewal-rate identity: dividing single-block search time `resyncSearchTime N D cE`
by `tauAsyPaper N τq pB μAck pAsy` yields `tauCmpPaper N D τq pB μAck pAsy cE`. -/
theorem resyncSearchTime_div_tauAsyPaper (N D : ℕ) {τq pB μAck pAsy : ℝ} (cE : ℝ)
    (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) (hpAsy : 0 < pAsy) :
    resyncSearchTime N D cE / tauAsyPaper N τq pB μAck pAsy =
      tauCmpPaper N D τq pB μAck pAsy cE := by
  rw [resyncSearchTime_eq_choose, tauAsyPaper_def, tauCmpPaper_def]
  have hden : (N : ℝ) + (8 / 5 : ℝ) + pB * μAck ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (by norm_num))
      (mul_nonneg hpB.le hμAck)).ne'
  field_simp [hτq.ne', hpB.ne', hpAsy.ne', hden]

/-- Nonnegativity of `tauCmpExact` for nonnegative physical parameters. -/
theorem tauCmpExact_nonneg (N D : ℕ) {τq pB μAck pAsy cE : ℝ}
    (hτq : 0 ≤ τq) (hpB : 0 ≤ pB) (hμAck : 0 ≤ μAck) (hpAsy : 0 ≤ pAsy) (hcE : 0 ≤ cE) :
    0 ≤ tauCmpExact N D τq pB μAck pAsy cE := by
  rw [tauCmpExact_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hpB) hpAsy) (inv_nonneg.mpr hcE)))
    (mul_nonneg hτq (add_nonneg (add_nonneg (Nat.cast_nonneg _) (erdosBorweinPartial_nonneg N))
      (mul_nonneg hpB hμAck)))

/-- Nonnegativity of `tauCmpPaper` for nonnegative physical parameters. -/
theorem tauCmpPaper_nonneg (N D : ℕ) {τq pB μAck pAsy cE : ℝ}
    (hτq : 0 ≤ τq) (hpB : 0 ≤ pB) (hμAck : 0 ≤ μAck) (hpAsy : 0 ≤ pAsy) (hcE : 0 ≤ cE) :
    0 ≤ tauCmpPaper N D τq pB μAck pAsy cE := by
  rw [tauCmpPaper_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hpB) hpAsy) (inv_nonneg.mpr hcE)))
    (mul_nonneg hτq (add_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num))
      (mul_nonneg hpB hμAck)))

@[simp, grind =] theorem tauCmpExact_zero_pAsy (N D : ℕ) (τq pB μAck cE : ℝ) :
    tauCmpExact N D τq pB μAck 0 cE = 0 := by rw [tauCmpExact_def]; simp

@[simp, grind =] theorem tauCmpPaper_zero_pAsy (N D : ℕ) (τq pB μAck cE : ℝ) :
    tauCmpPaper N D τq pB μAck 0 cE = 0 := by rw [tauCmpPaper_def]; simp

@[simp, grind =] theorem tauCmpExact_zero_dummy (N : ℕ) (τq pB μAck pAsy cE : ℝ) :
    tauCmpExact N 0 τq pB μAck pAsy cE = 0 := by rw [tauCmpExact_def]; simp

@[simp, grind =] theorem tauCmpPaper_zero_dummy (N : ℕ) (τq pB μAck pAsy cE : ℝ) :
    tauCmpPaper N 0 τq pB μAck pAsy cE = 0 := by rw [tauCmpPaper_def]; simp

/-- Strict monotonicity of `tauCmpExact` in `pAsy` when `1 ≤ D ≤ N` and `τq, pB, cE > 0`,
`0 ≤ μAck`. -/
theorem strictMono_tauCmpExact_pAsy {N D : ℕ} {τq pB μAck cE : ℝ}
    (hD : 1 ≤ D) (hDN : D ≤ N) (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck)
    (hcE : 0 < cE) : StrictMono (fun pAsy ↦ tauCmpExact N D τq pB μAck pAsy cE) := by
  intro p₁ p₂ hp; dsimp only; rw [tauCmpExact_def, tauCmpExact_def]
  have hden : 0 < τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (le_trans hD hDN)) (erdosBorweinPartial_nonneg N))
      (mul_nonneg hpB.le hμAck))
  have hcoef : 0 < (N.choose D : ℝ) * (D : ℝ) * pB * cE⁻¹ :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hDN)) (Nat.cast_pos.mpr hD)) hpB)
      (inv_pos.mpr hcE)
  have hr : ∀ p : ℝ, (N.choose D : ℝ) * ((D : ℝ) * pB * p * cE⁻¹) /
      (τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck)) =
      ((N.choose D : ℝ) * (D : ℝ) * pB * cE⁻¹ /
        (τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck))) * p := fun _ ↦ by ring
  rw [hr p₁, hr p₂]; exact mul_lt_mul_of_pos_left hp (div_pos hcoef hden)

/-- Strict monotonicity of `tauCmpPaper` in `pAsy` when `1 ≤ D ≤ N` and `τq, pB, cE > 0`,
`0 ≤ μAck`. -/
theorem strictMono_tauCmpPaper_pAsy {N D : ℕ} {τq pB μAck cE : ℝ}
    (hD : 1 ≤ D) (hDN : D ≤ N) (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck)
    (hcE : 0 < cE) : StrictMono (fun pAsy ↦ tauCmpPaper N D τq pB μAck pAsy cE) := by
  intro p₁ p₂ hp; dsimp only; rw [tauCmpPaper_def, tauCmpPaper_def]
  have hden : 0 < τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (by norm_num)) (mul_nonneg hpB.le hμAck))
  have hcoef : 0 < (N.choose D : ℝ) * (D : ℝ) * pB * cE⁻¹ :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hDN)) (Nat.cast_pos.mpr hD)) hpB)
      (inv_pos.mpr hcE)
  have hr : ∀ p : ℝ, (N.choose D : ℝ) * ((D : ℝ) * pB * p * cE⁻¹) /
      (τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck)) =
      ((N.choose D : ℝ) * (D : ℝ) * pB * cE⁻¹ /
        (τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck))) * p := fun _ ↦ by ring
  rw [hr p₁, hr p₂]; exact mul_lt_mul_of_pos_left hp (div_pos hcoef hden)

/-- Combinatorial search-cost step inequality: `N.choose D * D < N.choose (D + 1) * (D + 1)`
whenever `D + 1 ≤ (N + 1) / 2` (equivalently `2 * D < N`). -/
private lemma choose_mul_lt_choose_succ_mul_succ {N D : ℕ} (hD : D + 1 ≤ (N + 1) / 2) :
    N.choose D * D < N.choose (D + 1) * (D + 1) := by
  rw [Nat.choose_succ_right_eq N D]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

/-- Weak combinatorial search-cost step inequality on `2 * D ≤ N` (with equality at `2 * D = N`). -/
private lemma choose_mul_le_choose_succ_mul_succ {N D : ℕ} (hD : 2 * D ≤ N) :
    N.choose D * D ≤ N.choose (D + 1) * (D + 1) := by
  rw [Nat.choose_succ_right_eq N D]; exact Nat.mul_le_mul_left _ (by omega)

private lemma strictMonoOn_choose_mul_self (N : ℕ) :
    StrictMonoOn (fun D : ℕ ↦ ((N.choose D : ℝ) * (D : ℝ))) (Set.Iic ((N + 1) / 2)) := by
  intro D₁ hD₁ D₂ hD₂ hlt; dsimp only
  simp only [Set.mem_Iic] at hD₁ hD₂
  have hnat : N.choose D₁ * D₁ < N.choose D₂ * D₂ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    clear hD₁ hlt
    induction k with
    | zero => simpa using choose_mul_lt_choose_succ_mul_succ (by omega : D₁ + 1 ≤ (N + 1) / 2)
    | succ k ih =>
      have hs := choose_mul_lt_choose_succ_mul_succ (N := N) (D := D₁ + k + 1) (by omega)
      exact (ih (by omega)).trans
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs)
  exact_mod_cast hnat

/-- Strict monotonicity of `tauCmpExact` in `D` on `Set.Iic ((N + 1) / 2)`. -/
theorem strictMonoOn_tauCmpExact_dummy {N : ℕ} {τq pB μAck pAsy cE : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) (hpAsy : 0 < pAsy) (hcE : 0 < cE) :
    StrictMonoOn (fun D ↦ tauCmpExact N D τq pB μAck pAsy cE) (Set.Iic ((N + 1) / 2)) := by
  intro D₁ hD₁ D₂ hD₂ hlt; dsimp only; rw [tauCmpExact_def, tauCmpExact_def]
  have hN1 : 1 ≤ N := by simp only [Set.mem_Iic] at hD₂; omega
  have hden : 0 < τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hN1) (erdosBorweinPartial_nonneg N))
      (mul_nonneg hpB.le hμAck))
  have hr : ∀ D : ℕ, (N.choose D : ℝ) * ((D : ℝ) * pB * pAsy * cE⁻¹) /
      (τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck)) = ((N.choose D : ℝ) * (D : ℝ)) *
      (pB * pAsy * cE⁻¹ / (τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck))) := by
    intro _; ring
  rw [hr D₁, hr D₂]
  exact mul_lt_mul_of_pos_right (strictMonoOn_choose_mul_self N hD₁ hD₂ hlt)
    (div_pos (mul_pos (mul_pos hpB hpAsy) (inv_pos.mpr hcE)) hden)

/-- Strict monotonicity of `tauCmpPaper` in `D` on `Set.Iic ((N + 1) / 2)`. -/
theorem strictMonoOn_tauCmpPaper_dummy {N : ℕ} {τq pB μAck pAsy cE : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) (hpAsy : 0 < pAsy) (hcE : 0 < cE) :
    StrictMonoOn (fun D ↦ tauCmpPaper N D τq pB μAck pAsy cE) (Set.Iic ((N + 1) / 2)) := by
  intro D₁ hD₁ D₂ hD₂ hlt; dsimp only; rw [tauCmpPaper_def, tauCmpPaper_def]
  have hden : 0 < τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (by norm_num)) (mul_nonneg hpB.le hμAck))
  have hr : ∀ D : ℕ, (N.choose D : ℝ) * ((D : ℝ) * pB * pAsy * cE⁻¹) /
      (τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck)) = ((N.choose D : ℝ) * (D : ℝ)) *
      (pB * pAsy * cE⁻¹ / (τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck))) := by
    intro _; ring
  rw [hr D₁, hr D₂]
  exact mul_lt_mul_of_pos_right (strictMonoOn_choose_mul_self N hD₁ hD₂ hlt)
    (div_pos (mul_pos (mul_pos hpB hpAsy) (inv_pos.mpr hcE)) hden)

private lemma pow_le_choose_mul_factorial (m k : ℕ) :
    (m + 1) ^ k ≤ (m + k).choose k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (Nat.add_one_mul_choose_eq (m + k) k).symm
    calc (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := pow_succ' (m + 1) k
      _ ≤ (m + k + 1) * ((m + k).choose k * k.factorial) := Nat.mul_le_mul (by omega) ih
      _ = ((m + k + 1).choose (k + 1) * (k + 1)) * k.factorial := by rw [← mul_assoc, ← hstep]
      _ = (m + (k + 1)).choose (k + 1) * (k + 1).factorial := by
          rw [Nat.factorial_succ, Nat.add_assoc]; ring

/-- Concrete GPU-cluster benchmark (`N = 120`, `D = 20`, `cE = 10 ^ 12` evaluations/s):
a single brute-force resynchronization attempt requires strictly more than ten years
(`10 * 365 * 86400` seconds). -/
theorem resyncSearchTime_gpu_benchmark :
    resyncSearchTime 120 20 ((10 : ℝ) ^ 12) > 10 * 365 * 86400 := by
  rw [resyncSearchTime_eq_choose]
  have hpow_nat : 100 ^ 20 ≤ (120).choose 20 * (20).factorial :=
    (Nat.pow_le_pow_left (by decide : 100 ≤ 101) 20).trans (pow_le_choose_mul_factorial 100 20)
  have hfac_lt : ((20).factorial : ℝ) < 3 * (10 : ℝ) ^ 18 := by norm_num [Nat.factorial]
  have hpow_real : (10 : ℝ) ^ 40 ≤ ((120).choose 20 : ℝ) * ((20).factorial : ℝ) := by
    have hc : ((100 ^ 20 : ℕ) : ℝ) ≤ (((120).choose 20 * (20).factorial : ℕ) : ℝ) :=
      Nat.cast_le.mpr hpow_nat
    push_cast at hc
    linarith [show ((100 : ℝ) ^ 20) = (10 : ℝ) ^ 40 by norm_num]
  have hchoose_gt : (3 * (10 : ℝ) ^ 21 : ℝ) < ((120).choose 20 : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((120).choose 20 : ℝ) := Nat.cast_nonneg _
    have hmul : ((120).choose 20 : ℝ) * ((20).factorial : ℝ) ≤
        ((120).choose 20 : ℝ) * (3 * (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left hfac_lt.le hnn
    linarith
  linarith

end BruteForceComplexity

end Papers.arxiv_2607_24578

end
