module

/- Source paper attribution (adapted work):
Title: Asymptotically optimal sequential change detection for bounded means
Authors: Ashwin Ram, Aaditya Ramdas
Source: arXiv:2602.05272 (v1), https://arxiv.org/abs/2602.05272
Copyright: Copyright (c) 2026 Ashwin Ram, Aaditya Ramdas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2602_05272.RandomWalkLemmas
public import Papers.arxiv_2602_05272.SequentialModel

import PaperLib.Probability.CoveringHittingTimes.MeanHitting

/-!
# Universal Pointwise and Minimax CADD Lower Bounds

This module formalizes the universal asymptotic lower bounds on Pollak's conditional average delay
to detection (CADD) under composite pre-change average run length (ARL) constraints from
`arXiv:2602.05272v1`:

1. **ARL block decomposition**: partitioning positive observation times into contiguous blocks
   `C_r = {(r - 1) f + 1, …, r f}` of length `f ≥ 1`, relating the block alarm masses
   `arlBlockMass P T f r` and block survival probabilities `arlBlockSurvival P T f r` to
   `expectedRunLength P T`, and proving the unconditional existence of a block (and start time
   `k ≥ 1`) with positive pre-change survival probability and conditional false-alarm probability
   at most `f / γ` whenever `ENNReal.ofReal γ ≤ expectedRunLength P T`, together with a defective
   stopping-time counterexample on `Bool` showing that the block-mass sum equals `1` only under
   almost-sure finiteness.
2. **Universal pointwise CADD lower bound**: combining near-minimizing pre-change selection in
   `klInf Q 𝓜`, the ARL low-false-alarm window, stopped Radon–Nikodym change of measure, prefix
   independence, and the maximal strong law of large numbers to establish the asymptotic single-law
   window delay lower bound and the universal `liminf` lower bound
   `(klInf Q 𝓜)⁻¹ ≤ liminf_{γ → ∞} compositeCADD 𝓜 Q (T γ) / log γ` whenever `0 < klInf Q 𝓜 < ⊤`.
3. **Minimax CADD lower bound**: deducing the worst-case normalized delay lower bound
   `1 ≤ liminf_{γ → ∞} sup_{Q ∈ 𝒬} klInf Q 𝓜 * compositeCADD 𝓜 Q (T γ) / log γ` whenever `𝒬`
   contains at least one probability measure `Q` with `0 < klInf Q 𝓜 < ⊤`, along with quantitative
   eventual, `liminf`, and `Tendsto` lower bounds in both `ℝ≥0∞` and `ℝ`.

## Main declarations

* `Papers.arxiv_2602_05272.arlBlockStart`, `Papers.arxiv_2602_05272.arlBlockEvent`,
  `Papers.arxiv_2602_05272.arlBlockMass`, `Papers.arxiv_2602_05272.arlBlockSurvival`,
  `Papers.arxiv_2602_05272.tsum_arlBlockMass`,
  `Papers.arxiv_2602_05272.tsum_arlBlockMass_eq_one`,
  `Papers.arxiv_2602_05272.exists_counterexample_arl_block_mass_sum_ne_one`,
  `Papers.arxiv_2602_05272.div_le_tsum_arlBlockSurvival`,
  `Papers.arxiv_2602_05272.exists_arl_low_mass_block`,
  `Papers.arxiv_2602_05272.exists_arl_low_cond_window`.
* `Papers.arxiv_2602_05272.exists_condDelay_ge_blockLenParam_mul_one_sub`,
  `Papers.arxiv_2602_05272.eventually_le_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.inv_klInf_le_liminf_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.one_div_toReal_klInf_le_liminf_toReal_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.le_of_tendsto_compositeCADD_div_log`.
* `Papers.arxiv_2602_05272.eventually_le_iSup_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.one_le_liminf_iSup_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.eventually_le_sSup_toReal_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.one_le_liminf_sSup_toReal_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.le_of_tendsto_sSup_toReal_klInf_mul_compositeCADD_div_log`.

## Source correspondence

From `arXiv:2602.05272v1` (`colt/intro_relatedwork.tex`, `colt2026-MAIN.tex`, and
`colt_appendix/omitted_proofs.tex`):

* `\label{lem:arl-block}`, `\label{eq:null-cond}`: `Papers.arxiv_2602_05272.arlBlockStart`,
  `Papers.arxiv_2602_05272.arlBlockEvent`, `Papers.arxiv_2602_05272.arlBlockMass`,
  `Papers.arxiv_2602_05272.arlBlockSurvival`, `Papers.arxiv_2602_05272.tsum_arlBlockMass`,
  `Papers.arxiv_2602_05272.tsum_arlBlockMass_le_one`,
  `Papers.arxiv_2602_05272.tsum_arlBlockMass_eq_one`,
  `Papers.arxiv_2602_05272.tsum_toReal_arlBlockMass_eq_one`,
  `Papers.arxiv_2602_05272.div_le_tsum_arlBlockSurvival`,
  `Papers.arxiv_2602_05272.ofReal_div_le_tsum_arlBlockSurvival`,
  `Papers.arxiv_2602_05272.exists_arl_low_mass_block`,
  `Papers.arxiv_2602_05272.exists_arl_low_cond_window`,
  `Papers.arxiv_2602_05272.exists_arl_low_cond_window_real`.
* `\label{eq:eps-delta}`:
  `Papers.arxiv_2602_05272.exists_condDelay_ge_blockLenParam_mul_one_sub`.
* `\label{thm:cadd}`, `\label{eq:mainlb}`:
  `Papers.arxiv_2602_05272.eventually_le_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.inv_klInf_le_liminf_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.one_div_toReal_klInf_le_liminf_toReal_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.le_of_tendsto_compositeCADD_div_log`.
* `\label{cor:minimax-cadd-lb}`:
  `Papers.arxiv_2602_05272.eventually_le_iSup_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.one_le_liminf_iSup_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.eventually_le_sSup_toReal_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.one_le_liminf_sSup_toReal_klInf_mul_compositeCADD_div_log`,
  `Papers.arxiv_2602_05272.le_of_tendsto_sSup_toReal_klInf_mul_compositeCADD_div_log`.

## Formalization Notes

In `arXiv:2602.05272v1`, `\label{lem:arl-block}` writes $\sum_{r \ge 1} x_r = 1$ for any stopping
time $T$ satisfying $\mathbb{E}_\infty[T] \ge \gamma$. In general,
$\sum_{r \ge 1} \mathbb{P}_\infty(T \in C_r) = \mathbb{P}_\infty(1 \le T < \infty) \le 1$:
equality with $1$ holds when $1 \le T < \infty$ $\mathbb{P}_\infty$-almost surely
(`Papers.arxiv_2602_05272.tsum_arlBlockMass_eq_one`), whereas a defective stopping time taking
the value $\infty$ with positive probability satisfies $\mathbb{E}_\infty[T] = \infty \ge \gamma$
while having $\sum_{r \ge 1} x_r < 1$
(`Papers.arxiv_2602_05272.exists_counterexample_arl_block_mass_sum_ne_one`). Using
$\sum_{r \ge 1} x_r \le 1$ in place of $\sum_{r \ge 1} x_r = 1$, the concluding block-ratio and
conditional false-alarm bounds $x_{r^\star} / y_{r^\star} \le f / \gamma$ and
$\mathbb{P}_\infty(A_{k^\star} \mid T \ge k^\star) \le f / \gamma$ hold unconditionally for all
stopping times (`Papers.arxiv_2602_05272.exists_arl_low_mass_block`,
`Papers.arxiv_2602_05272.exists_arl_low_cond_window`), including defective ones; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_05272

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

/-! ### 1. ARL Block Decomposition and Defective Stopping-Time Counterexample -/

section ARLBlock

/-- Left endpoint `(r - 1) * f + 1` of the `r`-th 1-indexed time block
`C_r = {(r - 1) f + 1, …, r f}` of length `f`. -/
def arlBlockStart (f r : ℕ) : ℕ := (r - 1) * f + 1
/-- Definitional formula for `arlBlockStart`. -/
theorem arlBlockStart_def (f r : ℕ) : arlBlockStart f r = (r - 1) * f + 1 := by rfl
@[simp, grind =]
theorem arlBlockStart_one (f : ℕ) : arlBlockStart f 1 = 1 := by simp [arlBlockStart]
/-- For `r + 1`, `arlBlockStart f (r + 1)` evaluates to `r * f + 1`. -/
theorem arlBlockStart_succ (f r : ℕ) : arlBlockStart f (r + 1) = r * f + 1 := by
  simp [arlBlockStart]
/-- Every block start index is at least `1`. -/
theorem one_le_arlBlockStart (f r : ℕ) : 1 ≤ arlBlockStart f r := Nat.le_add_left 1 _

/-- Detection-window event `A_k = {ω | k ≤ T ω ∧ T ω ≤ k + f - 1}` of stopping within `f` steps
starting at observation `k`. -/
def arlBlockEvent {𝓧 : Type*} (T : (ℕ → 𝓧) → WithTop ℕ) (k f : ℕ) : Set (ℕ → 𝓧) :=
  {ω | (k : WithTop ℕ) ≤ T ω ∧ T ω ≤ ((k + f - 1 : ℕ) : WithTop ℕ)}
/-- Definitional formula for `arlBlockEvent`. -/
theorem arlBlockEvent_def {𝓧 : Type*} (T : (ℕ → 𝓧) → WithTop ℕ) (k f : ℕ) :
    arlBlockEvent T k f =
      {ω | (k : WithTop ℕ) ≤ T ω ∧ T ω ≤ ((k + f - 1 : ℕ) : WithTop ℕ)} := by rfl
@[simp, grind =]
theorem mem_arlBlockEvent_iff {𝓧 : Type*} {T : (ℕ → 𝓧) → WithTop ℕ} {k f : ℕ} {ω : ℕ → 𝓧} :
    ω ∈ arlBlockEvent T k f ↔
      (k : WithTop ℕ) ≤ T ω ∧ T ω ≤ ((k + f - 1 : ℕ) : WithTop ℕ) := by rfl
/-- Every path in `arlBlockEvent T k f` satisfies `(k : WithTop ℕ) ≤ T ω`. -/
theorem arlBlockEvent_subset_le {𝓧 : Type*} (T : (ℕ → 𝓧) → WithTop ℕ) (k f : ℕ) :
    arlBlockEvent T k f ⊆ {ω | (k : WithTop ℕ) ≤ T ω} := fun _ hω ↦ hω.1
/-- Every path in `arlBlockEvent T k f` stops at a finite time `T ω ≠ ⊤`. -/
theorem arlBlockEvent_subset_ne_top {𝓧 : Type*} (T : (ℕ → 𝓧) → WithTop ℕ) (k f : ℕ) :
    arlBlockEvent T k f ⊆ {ω | T ω ≠ ⊤} := fun _ hω ↦
  ne_top_of_le_ne_top WithTop.coe_ne_top hω.2
@[simp, grind =]
theorem arlBlockEvent_inter_le_eq {𝓧 : Type*} (T : (ℕ → 𝓧) → WithTop ℕ) (k f : ℕ) :
    arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω} = arlBlockEvent T k f :=
  Set.inter_eq_self_of_subset_left (arlBlockEvent_subset_le T k f)

private lemma pairwise_disjoint_arlBlockEvent {𝓧 : Type*} (T : (ℕ → 𝓧) → WithTop ℕ) {f : ℕ}
    (hf : 1 ≤ f) :
    Pairwise (Disjoint on fun r : ℕ ↦ arlBlockEvent T (arlBlockStart f (r + 1)) f) := by
  intro r₁ r₂ hne
  refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
  rw [mem_arlBlockEvent_iff, arlBlockStart_succ] at h₁ h₂
  have hend₁ : r₁ * f + 1 + f - 1 = (r₁ + 1) * f := by
    rw [Nat.add_right_comm, add_mul, one_mul]; omega
  have hend₂ : r₂ * f + 1 + f - 1 = (r₂ + 1) * f := by
    rw [Nat.add_right_comm, add_mul, one_mul]; omega
  have h₁_hi : T ω ≤ (((r₁ + 1) * f : ℕ) : WithTop ℕ) := hend₁ ▸ h₁.2
  have h₂_hi : T ω ≤ (((r₂ + 1) * f : ℕ) : WithTop ℕ) := hend₂ ▸ h₂.2
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hnat : (r₁ + 1) * f ≤ r₂ * f := Nat.mul_le_mul_right f (Nat.succ_le_of_lt hlt)
    exact not_le_of_gt (Nat.lt_succ_of_le hnat) (Nat.cast_le.mp (h₂.1.trans h₁_hi))
  · exact hne rfl
  · have hnat : (r₂ + 1) * f ≤ r₁ * f := Nat.mul_le_mul_right f (Nat.succ_le_of_lt hgt)
    exact not_le_of_gt (Nat.lt_succ_of_le hnat) (Nat.cast_le.mp (h₁.1.trans h₂_hi))

private lemma iUnion_arlBlockEvent_eq {𝓧 : Type*} (T : (ℕ → 𝓧) → WithTop ℕ) {f : ℕ}
    (hf : 1 ≤ f) :
    (⋃ r : ℕ, arlBlockEvent T (arlBlockStart f (r + 1)) f) =
      {ω | (1 : WithTop ℕ) ≤ T ω ∧ T ω ≠ ⊤} := by
  ext ω
  simp only [mem_iUnion, mem_arlBlockEvent_iff, arlBlockStart_succ, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hlo, hhi⟩
    exact ⟨(Nat.cast_le.mpr (Nat.le_add_left 1 (r * f))).trans hlo,
      ne_top_of_le_ne_top WithTop.coe_ne_top hhi⟩
  · rintro ⟨h1, htop⟩
    lift T ω to ℕ using htop with n hn
    have hTeq : (n : WithTop ℕ) = WithTop.some n := natCast_eq_some n
    rw [← hTeq] at h1 ⊢
    have hn1 : 1 ≤ n := Nat.one_le_cast.mp h1
    refine ⟨(n - 1) / f, Nat.cast_le.mpr ?_, Nat.cast_le.mpr ?_⟩
    · have hdiv := Nat.div_mul_le_self (n - 1) f; omega
    · have hmod : (n - 1) % f < f := Nat.mod_lt (n - 1) (by omega)
      have hdiv := Nat.div_add_mod (n - 1) f
      have hmul : f * ((n - 1) / f) = (n - 1) / f * f := Nat.mul_comm _ _
      omega

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- For an `obsFiltration 𝓧`-stopping time `T`, `arlBlockEvent T k f` belongs to the stopped
σ-algebra `hT.measurableSpace`. -/
theorem measurableSet_arlBlockEvent {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (k f : ℕ) :
    MeasurableSet[hT.measurableSpace] (arlBlockEvent T k f) :=
  measurableSet_stoppingTime_mem_window hT k f

/-- Pre-change probability mass `x_r = P^∞(T ∈ C_r)` of stopping in the `r`-th block of length
`f`. -/
noncomputable def arlBlockMass (P : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) (f r : ℕ) : ℝ≥0∞ :=
  noChangeLaw P (arlBlockEvent T (arlBlockStart f r) f)
/-- Definitional formula for `arlBlockMass`. -/
theorem arlBlockMass_def (P : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) (f r : ℕ) :
    arlBlockMass P T f r = noChangeLaw P (arlBlockEvent T (arlBlockStart f r) f) := by rfl

/-- Pre-change survival probability `y_r = P^∞(T ≥ (r - 1) f + 1)` at the start of the `r`-th
block of length `f`. -/
noncomputable def arlBlockSurvival (P : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) (f r : ℕ) : ℝ≥0∞ :=
  noChangeLaw P {ω | ((arlBlockStart f r : ℕ) : WithTop ℕ) ≤ T ω}
/-- Definitional formula for `arlBlockSurvival`. -/
theorem arlBlockSurvival_def (P : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) (f r : ℕ) :
    arlBlockSurvival P T f r =
      noChangeLaw P {ω | ((arlBlockStart f r : ℕ) : WithTop ℕ) ≤ T ω} := by rfl
/-- In every block `r`, `arlBlockMass P T f r` is bounded above by `arlBlockSurvival P T f r`. -/
theorem arlBlockMass_le_arlBlockSurvival (P : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) (f r : ℕ) :
    arlBlockMass P T f r ≤ arlBlockSurvival P T f r :=
  measure_mono (arlBlockEvent_subset_le T (arlBlockStart f r) f)

/-- **General ARL block-mass sum.** For any `obsFiltration 𝓧`-stopping time `T` and positive block
length `1 ≤ f`, the sum of block masses over `r ≥ 1` equals
`noChangeLaw P {ω | 1 ≤ T ω ∧ T ω ≠ ⊤}`. -/
theorem tsum_arlBlockMass (P : Measure 𝓧) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f) :
    ∑' r : ℕ, arlBlockMass P T f (r + 1) =
      noChangeLaw P {ω | (1 : WithTop ℕ) ≤ T ω ∧ T ω ≠ ⊤} := by
  simp_rw [arlBlockMass_def]
  rw [← measure_iUnion (pairwise_disjoint_arlBlockEvent T hf)
    (fun r ↦ hT.measurableSpace_le _ (measurableSet_arlBlockEvent hT _ f)),
    iUnion_arlBlockEvent_eq T hf]

/-- When `P` is a probability measure, `∑' r : ℕ, arlBlockMass P T f (r + 1) ≤ 1` for every
`obsFiltration 𝓧`-stopping time `T` and positive block length `1 ≤ f`. -/
theorem tsum_arlBlockMass_le_one (P : Measure 𝓧) [IsProbabilityMeasure P]
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f) :
    ∑' r : ℕ, arlBlockMass P T f (r + 1) ≤ 1 := by
  rw [tsum_arlBlockMass P hT hf]; exact prob_le_one

/-- **Non-defective ARL block-mass sum (`ℝ≥0∞` form).** Under `[IsProbabilityMeasure P]`, if
`1 ≤ T ω` and `T ω ≠ ⊤` hold `noChangeLaw P`-almost everywhere, then
`∑' r : ℕ, arlBlockMass P T f (r + 1) = 1`. -/
theorem tsum_arlBlockMass_eq_one (P : Measure 𝓧) [IsProbabilityMeasure P]
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f)
    (hae : ∀ᵐ ω ∂noChangeLaw P, (1 : WithTop ℕ) ≤ T ω ∧ T ω ≠ ⊤) :
    ∑' r : ℕ, arlBlockMass P T f (r + 1) = 1 := by
  rw [tsum_arlBlockMass P hT hf]; exact (measure_congr (ae_eq_univ.mpr hae)).trans measure_univ

/-- **Non-defective ARL block-mass sum (`ℝ` form).** Under `[IsProbabilityMeasure P]`, if
`1 ≤ T ω` and `T ω ≠ ⊤` hold `noChangeLaw P`-almost everywhere, then
`∑' r : ℕ, (arlBlockMass P T f (r + 1)).toReal = 1`. -/
theorem tsum_toReal_arlBlockMass_eq_one (P : Measure 𝓧) [IsProbabilityMeasure P]
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f)
    (hae : ∀ᵐ ω ∂noChangeLaw P, (1 : WithTop ℕ) ≤ T ω ∧ T ω ≠ ⊤) :
    ∑' r : ℕ, (arlBlockMass P T f (r + 1)).toReal = 1 := by
  have hsum := tsum_arlBlockMass_eq_one P hT hf hae
  have hfn : ∀ r : ℕ, arlBlockMass P T f (r + 1) ≠ ⊤ := fun _ ↦ measure_ne_top (noChangeLaw P) _
  rw [← ENNReal.tsum_toReal_eq hfn, hsum, ENNReal.toReal_one]

/-- **Sharpness counterexample for the block-mass sum on defective stopping times.** On `Bool` with
the fair coin probability measure `P = 2⁻¹ • dirac true + 2⁻¹ • dirac false`, for every `γ : ℝ`
and every block length `1 ≤ f`, there exists a non-constant `obsFiltration Bool`-stopping time `T`
satisfying `1 ≤ T ω` everywhere and `ENNReal.ofReal γ ≤ expectedRunLength P T` whose block-mass sum
satisfies `∑' r : ℕ, arlBlockMass P T f (r + 1) = 2⁻¹ ≠ 1`. -/
theorem exists_counterexample_arl_block_mass_sum_ne_one (γ : ℝ) {f : ℕ} (hf : 1 ≤ f) :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    IsProbabilityMeasure P ∧
      ∃ T : (ℕ → Bool) → WithTop ℕ,
        IsStoppingTime (obsFiltration Bool) T ∧
        (∀ ω, (1 : WithTop ℕ) ≤ T ω) ∧
        (∃ ω₁ ω₂, T ω₁ ≠ T ω₂) ∧
        ENNReal.ofReal γ ≤ expectedRunLength P T ∧
        ∑' r : ℕ, arlBlockMass P T f (r + 1) = 2⁻¹ ∧
        ∑' r : ℕ, arlBlockMass P T f (r + 1) ≠ 1 := by
  intro P
  have _ : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let T : (ℕ → Bool) → WithTop ℕ :=
    fun ω ↦ if ω 0 = true then ((⌈γ⌉₊ + 1 : ℕ) : WithTop ℕ) else ⊤
  have hT_one : ∀ ω, (1 : WithTop ℕ) ≤ T ω := fun ω ↦ by
    dsimp [T]; split_ifs
    · exact_mod_cast Nat.le_add_left 1 ⌈γ⌉₊
    · exact le_top
  have hT_stop : IsStoppingTime (obsFiltration Bool) T := fun n ↦ by
    cases n with
    | zero =>
      have hemp : {ω : ℕ → Bool | T ω ≤ (0 : ℕ)} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (by decide : ((0 : ℕ) : WithTop ℕ) < 1) (hT_one ω)
      change MeasurableSet[obsFiltration Bool 0] {ω : ℕ → Bool | T ω ≤ (0 : ℕ)}
      rw [hemp]; exact @MeasurableSet.empty _ (obsFiltration Bool 0)
    | succ m =>
      have h0 : Measurable[obsFiltration Bool (m + 1)] (fun ω : ℕ → Bool ↦ ω 0) :=
        measurable_obsFiltration_of_lt (Nat.succ_pos m)
      have hmeas_T : Measurable[obsFiltration Bool (m + 1)] T :=
        Measurable.ite (h0 (measurableSet_singleton true)) measurable_const measurable_const
      exact hmeas_T measurableSet_Iic
  have hT_nonconst : ∃ ω₁ ω₂ : ℕ → Bool, T ω₁ ≠ T ω₂ := ⟨fun _ ↦ true, fun _ ↦ false, by simp [T]⟩
  have hfalse_meas_set : MeasurableSet {ω : ℕ → Bool | ω 0 = false} := by
    change MeasurableSet ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {false})
    exact measurable_pi_apply 0 (measurableSet_singleton false)
  have hfalse_meas : noChangeLaw P {ω : ℕ → Bool | ω 0 = false} = 2⁻¹ := by
    change noChangeLaw P ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {false}) = 2⁻¹
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
      map_coord_noChangeLaw P 0]; simp [P]
  have htrue_meas : noChangeLaw P {ω : ℕ → Bool | ω 0 = true} = 2⁻¹ := by
    change noChangeLaw P ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {true}) = 2⁻¹
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      map_coord_noChangeLaw P 0]; simp [P]
  have hT_arl : ENNReal.ofReal γ ≤ expectedRunLength P T := by
    rw [expectedRunLength_def]
    have htop_arl : ∫⁻ ω, ENat.toENNReal (T ω) ∂noChangeLaw P = ⊤ := by
      rw [← top_le_iff]
      calc (⊤ : ℝ≥0∞)
          = ⊤ * 2⁻¹ := (ENNReal.top_mul (by simp)).symm
        _ = ∫⁻ _ in {ω : ℕ → Bool | ω 0 = false}, (⊤ : ℝ≥0∞) ∂noChangeLaw P := by
            rw [setLIntegral_const, hfalse_meas]
        _ ≤ ∫⁻ ω in {ω : ℕ → Bool | ω 0 = false}, ENat.toENNReal (T ω) ∂noChangeLaw P := by
            refine setLIntegral_mono' hfalse_meas_set fun ω hω ↦ ?_
            have hTw : T ω = ⊤ := by simp [T, mem_ofPred.mp hω]
            exact ((congrArg ENat.toENNReal hTw).trans ENat.toENNReal_top).ge
        _ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂noChangeLaw P := setLIntegral_le_lintegral _ _
    rw [htop_arl]; exact le_top
  have hsum : ∑' r : ℕ, arlBlockMass P T f (r + 1) = 2⁻¹ := by
    rw [tsum_arlBlockMass P hT_stop hf]
    have hset : {ω : ℕ → Bool | (1 : WithTop ℕ) ≤ T ω ∧ T ω ≠ ⊤} = {ω | ω 0 = true} := by
      ext ω; simp only [mem_ofPred_eq, hT_one ω, true_and]; dsimp [T]
      by_cases h0 : ω 0 = true <;> simp [h0]
    rw [hset, htrue_meas]
  exact ⟨inferInstance, T, hT_stop, hT_one, hT_nonconst, hT_arl, hsum, hsum ▸ by norm_num⟩

/-- **Unconditional ARL survival-sum lower bound.** For any `obsFiltration 𝓧`-stopping time `T`
and positive block length `1 ≤ f`, `expectedRunLength P T / f` is bounded above by
`∑' r : ℕ, arlBlockSurvival P T f (r + 1)`. -/
theorem div_le_tsum_arlBlockSurvival (P : Measure 𝓧) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f) :
    expectedRunLength P T / (f : ℝ≥0∞) ≤ ∑' r : ℕ, arlBlockSurvival P T f (r + 1) := by
  have hf_pos : 0 < f := hf
  have hmul : expectedRunLength P T ≤
      (f : ℝ≥0∞) * ∑' r : ℕ, arlBlockSurvival P T f (r + 1) := by
    rw [expectedRunLength_def,
      lintegral_toENNReal_eq_tsum_measure_ge_succ (noChangeLaw P) hT.measurable']
    let e : ℕ × Fin f ≃ ℕ :=
      { toFun := fun p ↦ p.1 * f + p.2.1
        invFun := fun n ↦ (n / f, ⟨n % f, Nat.mod_lt n hf_pos⟩)
        left_inv := fun ⟨r, j, hj⟩ ↦ by
          have hcomm : r * f + j = j + f * r := by rw [Nat.mul_comm, Nat.add_comm]
          ext
          · simp [hcomm, Nat.add_mul_div_left _ _ hf_pos, Nat.div_eq_of_lt hj]
          · simp [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
        right_inv := fun n ↦ by simpa [Nat.mul_comm] using Nat.div_add_mod n f }
    rw [← e.tsum_eq (f := fun n ↦ noChangeLaw P {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω}),
      tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r ↦ ?_
    rw [tsum_fintype, arlBlockSurvival_def, arlBlockStart_succ]
    calc ∑ j : Fin f, noChangeLaw P {ω | ((e (r, j) + 1 : ℕ) : WithTop ℕ) ≤ T ω}
        ≤ ∑ _j : Fin f, noChangeLaw P {ω | ((r * f + 1 : ℕ) : WithTop ℕ) ≤ T ω} :=
          Finset.sum_le_sum fun j _ ↦ measure_mono fun ω hω ↦ by
            have he : r * f + 1 ≤ e (r, j) + 1 := by change r * f + 1 ≤ r * f + j.1 + 1; omega
            exact (WithTop.coe_le_coe.mpr he).trans (mem_ofPred.mp hω)
      _ = (f : ℝ≥0∞) * noChangeLaw P {ω | ((r * f + 1 : ℕ) : WithTop ℕ) ≤ T ω} := by simp
  rw [ENNReal.div_le_iff_le_mul (.inl (Nat.cast_ne_zero.mpr (by omega)))
    (.inl (ENNReal.natCast_ne_top f)), mul_comm]
  exact hmul

/-- Under the ARL constraint `ENNReal.ofReal γ ≤ expectedRunLength P T` and `1 ≤ f`,
`ENNReal.ofReal γ / f ≤ ∑' r : ℕ, arlBlockSurvival P T f (r + 1)`. -/
theorem ofReal_div_le_tsum_arlBlockSurvival (P : Measure 𝓧) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f) {γ : ℝ}
    (harl : ENNReal.ofReal γ ≤ expectedRunLength P T) :
    ENNReal.ofReal γ / (f : ℝ≥0∞) ≤ ∑' r : ℕ, arlBlockSurvival P T f (r + 1) :=
  (ENNReal.div_le_div_right harl (f : ℝ≥0∞)).trans (div_le_tsum_arlBlockSurvival P hT hf)

/-- **Unconditional existence of a low-false-alarm ARL block.** For any probability measure `P`,
`obsFiltration 𝓧`-stopping time `T`, block length `1 ≤ f`, and `0 < γ` with
`ENNReal.ofReal γ ≤ expectedRunLength P T` (including possibly defective stopping times), there
exists a block index `r ≥ 1` with positive survival probability `arlBlockSurvival P T f r ≠ 0`
satisfying `arlBlockMass P T f r / arlBlockSurvival P T f r ≤ ENNReal.ofReal (f / γ)`. -/
theorem exists_arl_low_mass_block (P : Measure 𝓧) [IsProbabilityMeasure P]
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f)
    {γ : ℝ} (hγ : 0 < γ) (harl : ENNReal.ofReal γ ≤ expectedRunLength P T) :
    ∃ r : ℕ, 1 ≤ r ∧ arlBlockSurvival P T f r ≠ 0 ∧
      arlBlockMass P T f r / arlBlockSurvival P T f r ≤ ENNReal.ofReal ((f : ℝ) / γ) ∧
      arlBlockMass P T f r / arlBlockSurvival P T f r ≤ (f : ℝ≥0∞) / ENNReal.ofReal γ := by
  have hc_eq : ENNReal.ofReal ((f : ℝ) / γ) = (f : ℝ≥0∞) / ENNReal.ofReal γ := by
    rw [ENNReal.ofReal_div_of_pos hγ, ENNReal.ofReal_natCast]
  suffices h : ∃ r : ℕ, 1 ≤ r ∧ arlBlockSurvival P T f r ≠ 0 ∧
      arlBlockMass P T f r / arlBlockSurvival P T f r ≤ (f : ℝ≥0∞) / ENNReal.ofReal γ by
    obtain ⟨r, hr1, hy, hle⟩ := h; exact ⟨r, hr1, hy, hc_eq ▸ hle, hle⟩
  by_contra! hbad
  let c : ℝ≥0∞ := (f : ℝ≥0∞) / ENNReal.ofReal γ
  have hf0 : (f : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hftop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hγtop : ENNReal.ofReal γ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hf0, hγtop⟩
  have hctop : c ≠ ⊤ := ENNReal.div_ne_top hftop hγ0
  let x : ℕ → ℝ≥0∞ := fun r ↦ arlBlockMass P T f (r + 1)
  let y : ℕ → ℝ≥0∞ := fun r ↦ arlBlockSurvival P T f (r + 1)
  have hy_low : ENNReal.ofReal γ / (f : ℝ≥0∞) ≤ ∑' r : ℕ, y r :=
    ofReal_div_le_tsum_arlBlockSurvival P hT hf harl
  have hx_high : ∑' r : ℕ, x r ≤ 1 := tsum_arlBlockMass_le_one P hT hf
  have hy_sum_ne_zero : ∑' r : ℕ, y r ≠ 0 :=
    ((ENNReal.div_ne_zero.mpr ⟨hγ0, hftop⟩).bot_lt.trans_le hy_low).ne'
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, y r₀ ≠ 0 := by
    by_contra! hall; exact hy_sum_ne_zero (by simp [hall])
  have hle_all : ∀ r : ℕ, c * y r ≤ x r := fun r ↦ by
    by_cases hyr : y r = 0
    · simp [hyr]
    · exact ((ENNReal.lt_div_iff_mul_lt (.inl hyr)
        (.inl (measure_ne_top (noChangeLaw P) _))).mp
        (hbad (r + 1) (Nat.le_add_left 1 r) hyr)).le
  have hlt_r₀ : c * y r₀ < x r₀ :=
    (ENNReal.lt_div_iff_mul_lt (.inl hr₀) (.inl (measure_ne_top (noChangeLaw P) _))).mp
      (hbad (r₀ + 1) (Nat.le_add_left 1 r₀) hr₀)
  by_cases htop : ∑' r : ℕ, y r = ⊤
  · have htop_le : (⊤ : ℝ≥0∞) ≤ 1 := by
      calc (⊤ : ℝ≥0∞)
          = c * ⊤ := (ENNReal.mul_top hc0).symm
        _ = c * ∑' r : ℕ, y r := by rw [htop]
        _ = ∑' r : ℕ, c * y r := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' r : ℕ, x r := tsum_le_tsum hle_all
        _ ≤ 1 := hx_high
    exact absurd htop_le (by simp)
  · have hcy_ne_top : ∑' r : ℕ, c * y r ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top hctop htop
    have hstrict : ∑' r : ℕ, c * y r < ∑' r : ℕ, x r := by
      rw [tsum_eq_add_tsum_ite r₀ (f := fun r ↦ c * y r), tsum_eq_add_tsum_ite r₀ (f := x)]
      refine lt_of_lt_of_le (ENNReal.add_lt_add_right ?_ hlt_r₀)
        (add_le_add le_rfl (tsum_le_tsum fun r ↦ ?_))
      · refine ne_top_of_le_ne_top hcy_ne_top (tsum_le_tsum fun r ↦ ?_)
        split_ifs <;> simp
      · split_ifs; exacts [le_rfl, hle_all r]
    have hmul_one : c * (ENNReal.ofReal γ / (f : ℝ≥0∞)) = 1 := by
      rw [(ENNReal.inv_div (.inl hγtop) (.inl hγ0)).symm]
      exact ENNReal.mul_inv_cancel hc0 hctop
    have hone_lt : (1 : ℝ≥0∞) < 1 := by
      calc (1 : ℝ≥0∞)
          = c * (ENNReal.ofReal γ / (f : ℝ≥0∞)) := hmul_one.symm
        _ ≤ c * ∑' r : ℕ, y r := by gcongr
        _ = ∑' r : ℕ, c * y r := ENNReal.tsum_mul_left.symm
        _ < ∑' r : ℕ, x r := hstrict
        _ ≤ 1 := hx_high
    exact lt_irrefl 1 hone_lt

/-- **Window form of the ARL low-false-alarm bound (`ℝ≥0∞`).** Under `[IsProbabilityMeasure P]`,
`1 ≤ f`, `0 < γ`, and `ENNReal.ofReal γ ≤ expectedRunLength P T`, there exists a change-point index
`k ≥ 1` with `noChangeLaw P {ω | k ≤ T ω} ≠ 0` such that the conditional pre-change alarm
probability in `arlBlockEvent T k f` is at most `f / ENNReal.ofReal γ = ENNReal.ofReal (f / γ)`. -/
theorem exists_arl_low_cond_window (P : Measure 𝓧) [IsProbabilityMeasure P]
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f)
    {γ : ℝ} (hγ : 0 < γ) (harl : ENNReal.ofReal γ ≤ expectedRunLength P T) :
    ∃ k : ℕ, 1 ≤ k ∧ noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0 ∧
      noChangeLaw P (arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
          noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω} ≤ (f : ℝ≥0∞) / ENNReal.ofReal γ ∧
      noChangeLaw P (arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
          noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω} ≤ ENNReal.ofReal ((f : ℝ) / γ) := by
  obtain ⟨r, _, hy, hle_real, hle_enn⟩ := exists_arl_low_mass_block P hT hf hγ harl
  refine ⟨arlBlockStart f r, one_le_arlBlockStart f r, hy, ?_, ?_⟩
  · simpa only [arlBlockEvent_inter_le_eq, ← arlBlockMass_def, ← arlBlockSurvival_def]
      using hle_enn
  · simpa only [arlBlockEvent_inter_le_eq, ← arlBlockMass_def, ← arlBlockSurvival_def]
      using hle_real

/-- **Real-probability window form of the ARL low-false-alarm bound (`Measure.real`).** -/
theorem exists_arl_low_cond_window_real (P : Measure 𝓧) [IsProbabilityMeasure P]
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {f : ℕ} (hf : 1 ≤ f)
    {γ : ℝ} (hγ : 0 < γ) (harl : ENNReal.ofReal γ ≤ expectedRunLength P T) :
    ∃ k : ℕ, 1 ≤ k ∧ (noChangeLaw P).real {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0 ∧
      (noChangeLaw P).real (arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
          (noChangeLaw P).real {ω | (k : WithTop ℕ) ≤ T ω} ≤ (f : ℝ) / γ := by
  obtain ⟨k, hk1, hy, _, hle⟩ := exists_arl_low_cond_window P hT hf hγ harl
  have hy_real : (noChangeLaw P).real {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨hy, measure_ne_top (noChangeLaw P) _⟩
  refine ⟨k, hk1, hy_real, ?_⟩
  simp only [measureReal_def, ← ENNReal.toReal_div]
  calc (noChangeLaw P (arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
          noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω}).toReal
      ≤ (ENNReal.ofReal ((f : ℝ) / γ)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = (f : ℝ) / γ := ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg f) hγ.le)

end ARLBlock

/-! ### 2. Universal Pointwise CADD Lower Bound -/

section PointwiseLowerBound

private lemma exists_calibration_triple {c I₀ : ℝ} (hc_pos : 0 < c) (hI₀_pos : 0 < I₀)
    (hc : c < 1 / I₀) :
    ∃ δ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      c < ((1 - ε) / (I₀ + δ)) * (1 - θ) := by
  have hcI₀ : c * I₀ < 1 := (lt_div_iff₀ hI₀_pos).mp hc
  let δ : ℝ := min (1 / 2) ((1 - c * I₀) / (2 * c))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hcδ : c * δ ≤ (1 - c * I₀) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) ((1 - c * I₀) / (2 * c))) hc_pos.le
    have hsimp : c * ((1 - c * I₀) / (2 * c)) = (1 - c * I₀) / 2 := by field_simp [hc_pos.ne']
    linarith
  let I_δ : ℝ := I₀ + δ
  have hI_δ_pos : 0 < I_δ := add_pos hI₀_pos hδ_pos
  let s : ℝ := c * I_δ
  have hs_pos : 0 < s := mul_pos hc_pos hI_δ_pos
  have hs_lt : s < 1 := by change c * (I₀ + δ) < 1; linarith
  let ε : ℝ := (1 - s) / 3
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_mem.2
  let t : ℝ := s / (1 - ε)
  have ht_pos : 0 < t := div_pos hs_pos h1ε_pos
  have ht_lt : t < 1 := (div_lt_one h1ε_pos).mpr (by dsimp [ε]; linarith)
  let θ : ℝ := (1 - t) / 2
  refine ⟨δ, hδ_pos, ε, hε_mem, θ, ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩, ?_⟩
  calc c = s / I_δ := by dsimp [s]; exact (mul_div_cancel_right₀ c hI_δ_pos.ne').symm
    _ = ((1 - ε) / I_δ) * t := by dsimp [t]; field_simp [h1ε_pos.ne', hI_δ_pos.ne']
    _ < ((1 - ε) / I_δ) * (1 - θ) :=
        mul_lt_mul_of_pos_left (by dsimp [θ]; linarith) (div_pos h1ε_pos hI_δ_pos)

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private lemma ae_all_finset {P Q : Measure 𝓧} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) {k : ℕ} (hk : 1 ≤ k) (s : Finset ℕ) :
    ∀ᵐ ω ∂changeLaw P Q k, ∀ n ∈ s,
      cumLogLR Q P k n ω = ((∑ i ∈ Finset.Icc k n, llr Q P (ω (i - 1)) : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    filter_upwards [ae_cumLogLR_eq_sum_llr hQP hk a, ih] with ω ha ht n hn
    exact (Finset.mem_cons.mp hn).elim (fun h ↦ h ▸ ha) (ht n)

private lemma measurableSet_gt_maxPartialSum_postChangeWindowSigma (Q P : Measure 𝓧)
    {k f : ℕ} (hf : 1 ≤ f) (c : ℝ) :
    MeasurableSet[postChangeWindowSigma 𝓧 k (f - 1)]
      {ω : ℕ → 𝓧 | c < maxPartialSum (fun j ω' ↦ llr Q P (ω' (k - 1 + j))) f ω} := by
  let Y : ℕ → (ℕ → 𝓧) → ℝ := fun j ω ↦ llr Q P (ω (k - 1 + j))
  have hY : ∀ j ≤ f - 1, Measurable[postChangeWindowSigma 𝓧 k (f - 1)] (Y j) := fun j hj ↦
    (measurable_llr Q P).comp (measurable_postChangeWindowSigma_of_le hj)
  have hS : ∀ m ∈ Finset.Icc 1 f,
      Measurable[postChangeWindowSigma 𝓧 k (f - 1)] (partialSumProcess Y m) := fun m hm ↦ by
    rw [partialSumProcess_def]
    refine Finset.measurable_sum (Finset.range m) fun j hj ↦ hY j ?_
    have hm_hi : m ≤ f := (Finset.mem_Icc.mp hm).2
    have hj_lt : j < m := Finset.mem_range.mp hj
    omega
  have hM : Measurable[postChangeWindowSigma 𝓧 k (f - 1)] (maxPartialSum Y f) := by
    have heq : maxPartialSum Y f =
        (Finset.Icc 1 f).sup' (Finset.nonempty_Icc.mpr hf) (partialSumProcess Y) := by
      ext ω; rw [maxPartialSum_of_one_le Y hf, Finset.sup'_apply]
    rw [heq]
    let _ : MeasurableSpace (ℕ → 𝓧) := postChangeWindowSigma 𝓧 k (f - 1)
    exact Finset.measurable_sup' (Finset.nonempty_Icc.mpr hf) hS
  exact hM measurableSet_Ioi

private lemma cond_changeLaw_arlBlockEvent_le {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {k f : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hy : noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0) (c : ℝ) :
    changeLaw P Q k (arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≤
      ENNReal.ofReal (Real.exp c) *
        (noChangeLaw P (arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
          noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω}) +
        noChangeLaw Q {ω | c < maxPartialSum (fun j ω' ↦ llr Q P (ω' j)) f ω} := by
  let G : Set (ℕ → 𝓧) := {ω | (k : WithTop ℕ) ≤ T ω}
  let A : Set (ℕ → 𝓧) := arlBlockEvent T k f
  let A_lo : Set (ℕ → 𝓧) := A ∩ {ω | stoppedCumLogLR Q P k T ω ≤ (c : EReal)}
  let A_hi : Set (ℕ → 𝓧) := A ∩ {ω | (c : EReal) < stoppedCumLogLR Q P k T ω}
  have hpos_Q : changeLaw P Q k G ≠ 0 := by rwa [changeLaw_le_stoppingTime_eq_noChangeLaw P Q hT k]
  have hsplit : A ∩ G ⊆ (A_lo ∩ G) ∪ (A_hi ∩ G) := fun ω ⟨hA, hG⟩ ↦
    (le_or_gt (stoppedCumLogLR Q P k T ω) (c : EReal)).elim
      (fun hle ↦ Or.inl ⟨⟨hA, hle⟩, hG⟩) (fun hgt ↦ Or.inr ⟨⟨hA, hgt⟩, hG⟩)
  have h_union : changeLaw P Q k (A ∩ G) / changeLaw P Q k G ≤
      changeLaw P Q k (A_lo ∩ G) / changeLaw P Q k G +
        changeLaw P Q k (A_hi ∩ G) / changeLaw P Q k G := by
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right ((measure_mono hsplit).trans (measure_union_le _ _)) _
  have hA_lo_meas : MeasurableSet[hT.measurableSpace] A_lo :=
    (measurableSet_arlBlockEvent hT k f).inter (measurableSet_stoppedCumLogLR_le Q P k hT c)
  have hA_lo_amb : MeasurableSet (A_lo ∩ G) :=
    hT.measurableSpace_le _ (hA_lo_meas.inter (measurableSet_le_stoppingTime_stopped hT k))
  have hterm1 : changeLaw P Q k (A_lo ∩ G) / changeLaw P Q k G ≤
      ENNReal.ofReal (Real.exp c) * (noChangeLaw P (A ∩ G) / noChangeLaw P G) := by
    rw [cond_changeLaw_eq_div_noChangeLaw hk hQP hT hA_lo_meas
      (fun _ hω ↦ arlBlockEvent_subset_ne_top T k f hω.1), ← mul_div_assoc]
    gcongr
    calc ∫⁻ ω in A_lo ∩ G, EReal.exp (stoppedCumLogLR Q P k T ω) ∂noChangeLaw P
        ≤ ∫⁻ _ in A_lo ∩ G, ENNReal.ofReal (Real.exp c) ∂noChangeLaw P := by
          refine setLIntegral_mono' hA_lo_amb fun ω hω ↦ ?_
          rw [← EReal.exp_coe]; exact EReal.exp_monotone hω.1.2
      _ = ENNReal.ofReal (Real.exp c) * noChangeLaw P (A_lo ∩ G) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp c) * noChangeLaw P (A ∩ G) := by
          gcongr; exact Set.inter_subset_left
  let Y_k : ℕ → (ℕ → 𝓧) → ℝ := fun j ω ↦ llr Q P (ω (k - 1 + j))
  let Y_0 : ℕ → (ℕ → 𝓧) → ℝ := fun j ω ↦ llr Q P (ω j)
  let M_k : Set (ℕ → 𝓧) := {ω | c < maxPartialSum Y_k f ω}
  let M_0 : Set (ℕ → 𝓧) := {ω | c < maxPartialSum Y_0 f ω}
  have hae_sub : ∀ᵐ ω ∂changeLaw P Q k, ω ∈ A_hi ∩ G → ω ∈ M_k ∩ G := by
    filter_upwards [ae_all_finset hQP hk (Finset.Icc k (k + f - 1))] with ω hω ⟨⟨hA_mem, hgt⟩, hG⟩
    refine ⟨?_, hG⟩
    rw [mem_arlBlockEvent_iff] at hA_mem
    have htop : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hA_mem.2
    lift T ω to ℕ using htop with n hn
    have hTeq : T ω = (n : WithTop ℕ) := by rw [← hn, natCast_eq_some]
    rw [← natCast_eq_some n] at hA_mem
    have hn_mem : n ∈ Finset.Icc k (k + f - 1) :=
      Finset.mem_Icc.mpr ⟨Nat.cast_le.mp hA_mem.1, Nat.cast_le.mp hA_mem.2⟩
    rw [mem_ofPred_eq, stoppedCumLogLR_of_eq_coe Q P k hTeq, hω n hn_mem] at hgt
    have hgt_real : c < ∑ i ∈ Finset.Icc k n, llr Q P (ω (i - 1)) := EReal.coe_lt_coe_iff.mp hgt
    have hkn : k ≤ n := (Finset.mem_Icc.mp hn_mem).1
    have hnhi : n ≤ k + f - 1 := (Finset.mem_Icc.mp hn_mem).2
    let m : ℕ := n - k + 1
    have hsum_eq : (∑ i ∈ Finset.Icc k n, llr Q P (ω (i - 1))) = partialSumProcess Y_k m ω := by
      rw [congrFun (partialSumProcess_def Y_k m) ω]
      refine (Finset.sum_bij (fun j _ ↦ k + j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - k, ?_, by have := (Finset.mem_Icc.mp hi).1; omega⟩) (fun j _ ↦ ?_)).symm
      · have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi; exact Finset.mem_range.mpr (by omega)
      · have hidx : k + j - 1 = k - 1 + j := by omega
        simp [Y_k, hidx]
    rw [hsum_eq] at hgt_real
    exact hgt_real.trans_le (partialSumProcess_le_maxPartialSum Y_k (by omega) (by omega) ω)
  have hMk_meas : MeasurableSet[postChangeWindowSigma 𝓧 k (f - 1)] M_k :=
    measurableSet_gt_maxPartialSum_postChangeWindowSigma Q P hf c
  have hM0_meas : MeasurableSet M_0 :=
    (measurable_maxPartialSum (fun j ↦ (measurable_llr Q P).comp (measurable_pi_apply j)) f)
      measurableSet_Ioi
  let shift_k : (ℕ → 𝓧) → ℕ → 𝓧 := fun ω j ↦ ω (k - 1 + j)
  have hshift_meas : Measurable shift_k :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k - 1 + j)
  have hpre : shift_k ⁻¹' M_0 = M_k := by
    ext ω; simp only [mem_preimage, M_0, M_k, mem_ofPred_eq]
    have hS : ∀ m, partialSumProcess Y_0 m (shift_k ω) = partialSumProcess Y_k m ω := fun m ↦ by
      rw [congrFun (partialSumProcess_def Y_0 m) (shift_k ω),
        congrFun (partialSumProcess_def Y_k m) ω]
    rw [maxPartialSum_of_one_le Y_0 hf, maxPartialSum_of_one_le Y_k hf]; simp_rw [hS]
  have hterm2 : changeLaw P Q k (A_hi ∩ G) / changeLaw P Q k G ≤ noChangeLaw Q M_0 := by
    calc changeLaw P Q k (A_hi ∩ G) / changeLaw P Q k G
        ≤ changeLaw P Q k (M_k ∩ G) / changeLaw P Q k G :=
          ENNReal.div_le_div_right (measure_mono_ae hae_sub) _
      _ = changeLaw P Q k M_k :=
          cond_changeLaw_eq_of_measurableSet_postChangeWindowSigma hT hMk_meas hpos_Q
      _ = noChangeLaw Q M_0 := by
          rw [← map_shift_changeLaw P Q k, Measure.map_apply hshift_meas hM0_meas, hpre]
  exact h_union.trans (add_le_add hterm1 hterm2)

private lemma mul_one_sub_le_condDelay_of_arlBlockEvent_le {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {k f : ℕ} (hf : 1 ≤ f)
    (hpos : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0) {u : ℝ≥0∞}
    (hu : changeLaw P Q k (arlBlockEvent T k f ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≤ u) :
    (f : ℝ≥0∞) * (1 - u) ≤ condDelay P Q T k := by
  let G : Set (ℕ → 𝓧) := {ω | (k : WithTop ℕ) ≤ T ω}
  let A : Set (ℕ → 𝓧) := arlBlockEvent T k f
  let S : Set (ℕ → 𝓧) := {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω}
  have hdisj : Disjoint A S := Set.disjoint_left.mpr fun ω hA hS ↦ by
    have hnat : k + f ≤ k + f - 1 :=
      WithTop.coe_le_coe.mp (hS.trans (mem_arlBlockEvent_iff.mp hA).2)
    omega
  have hunion : A ∪ S = G := by
    ext ω; simp only [mem_union, A, S, G, mem_arlBlockEvent_iff, mem_ofPred_eq]
    cases T ω with
    | top => simp
    | coe n => rw [← natCast_eq_some]; simp only [Nat.cast_le]; omega
  have hS_meas : MeasurableSet S := (obsFiltration 𝓧).le (k + f) _ (hT.measurableSet_ge (k + f))
  have hsum_one : changeLaw P Q k A / changeLaw P Q k G +
      changeLaw P Q k S / changeLaw P Q k G = 1 := by
    rw [← ENNReal.add_div, ← measure_union hdisj hS_meas, hunion]
    exact ENNReal.div_self hpos (measure_ne_top (changeLaw P Q k) G)
  have hsub_le : 1 - u ≤ changeLaw P Q k S / changeLaw P Q k G := by
    have hA_le : changeLaw P Q k A / changeLaw P Q k G ≤ u := by
      simpa only [A, G, arlBlockEvent_inter_le_eq] using hu
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞)
        = changeLaw P Q k S / changeLaw P Q k G + changeLaw P Q k A / changeLaw P Q k G := by
          rw [add_comm, hsum_one]
      _ ≤ changeLaw P Q k S / changeLaw P Q k G + u := by gcongr
  calc (f : ℝ≥0∞) * (1 - u)
      ≤ (f : ℝ≥0∞) * (changeLaw P Q k S / changeLaw P Q k G) := by gcongr
    _ ≤ condDelay P Q T k := mul_div_le_condDelay hT k f

/-- **Asymptotic single-law conditional delay lower bound on a low-false-alarm ARL window.** For
any pre-change probability measure `P`, post-change probability measure `Q` with `Q ≪ P` and
`Integrable (llr Q P) Q`, calibration parameters `ε ∈ (0, 1)` and `0 < I_δ` with
`(klDiv Q P).toReal ≤ I_δ`, and stopping-time family `T` satisfying
`ENNReal.ofReal γ ≤ expectedRunLength P (T γ)` for all `γ > 0`, there exists a remainder
`u : ℝ → ℝ≥0∞` tending to `0` as `γ → ∞` such that eventually there is a change time `k ≥ 1` with
nonzero post-change survival probability satisfying
`blockLenParam ε I_δ γ * (1 - u γ) ≤ condDelay P Q (T γ) k`. -/
theorem exists_condDelay_ge_blockLenParam_mul_one_sub {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hint : Integrable (llr Q P) Q)
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ expectedRunLength P (T γ))
    {ε I_δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I_δ)
    (hμ_le : (InformationTheory.klDiv Q P).toReal ≤ I_δ) :
    ∃ u : ℝ → ℝ≥0∞, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ γ : ℝ in atTop, ∃ k : ℕ, 1 ≤ k ∧
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T γ ω} ≠ 0 ∧
        ((blockLenParam ε I_δ γ : ℕ) : ℝ≥0∞) * (1 - u γ) ≤ condDelay P Q (T γ) k := by
  let μ_δ : ℝ := (InformationTheory.klDiv Q P).toReal
  have hμ_nonneg : 0 ≤ μ_δ := ENNReal.toReal_nonneg
  obtain ⟨b, hb_lo, hb_hi⟩ := exists_param_b hε hI hμ_le
  have hb_pos : 0 < b :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (sub_pos.mpr hε.2).le hμ_nonneg) hI.le) hb_lo
  let Y_0 : ℕ → (ℕ → 𝓧) → ℝ := fun j ω ↦ llr Q P (ω j)
  let u : ℝ → ℝ≥0∞ := fun γ ↦
    ENNReal.ofReal (Real.exp (logThresholdParam b γ) * (blockLenParam ε I_δ γ : ℝ) / γ) +
      noChangeLaw Q {ω | logThresholdParam b γ < maxPartialSum Y_0 (blockLenParam ε I_δ γ) ω}
  have hu1 : Tendsto
      (fun γ : ℝ ↦
        ENNReal.ofReal (Real.exp (logThresholdParam b γ) * (blockLenParam ε I_δ γ : ℝ) / γ))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_exp_logThresholdParam_mul_div_zero hε hI hb_hi)
  have hiid := postChange_llr_iid (P := P) (Q := Q) 1 hQP hint
  have hY0_indep : iIndepFun Y_0 (noChangeLaw Q) := by
    simpa only [changeLaw_one, Nat.sub_self, zero_add] using hiid.1
  have hY0_ident : ∀ j, IdentDistrib (Y_0 j) (Y_0 0) (noChangeLaw Q) (noChangeLaw Q) := fun j ↦ by
    simpa only [changeLaw_one, Nat.sub_self, zero_add] using hiid.2.2.1 j
  have hY0_int : Integrable (Y_0 0) (noChangeLaw Q) := by
    simpa only [changeLaw_one, Nat.sub_self, zero_add] using hiid.2.2.2.1 0
  have hY0_mean : ∫ ω, Y_0 0 ω ∂noChangeLaw Q = μ_δ := by
    simpa only [changeLaw_one, Nat.sub_self, zero_add] using hiid.2.2.2.2 0
  let L : ℝ := (b / (1 - ε)) * I_δ
  have hL_gt : μ_δ < L := mu_lt_div_mul_I hε hI hb_lo
  let b_seq : ℕ → ℝ := fun n ↦ L * (n : ℝ)
  have hb_seq_lim : Tendsto
      (fun n : ℕ ↦ noChangeLaw Q {ω | b_seq n < maxPartialSum Y_0 n ω}) atTop (𝓝 0) := by
    refine tendsto_measure_maxPartialSum_gt_of_eventually_div_ge
      (fun _ _ hij ↦ hY0_indep.indepFun hij) hY0_ident hY0_int
      (hY0_mean ▸ hμ_nonneg) (sub_pos.mpr hL_gt) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hY0_mean]; dsimp [b_seq]; rw [mul_div_cancel_right₀ L hn_ne]; linarith
  have hu2 : Tendsto
      (fun γ : ℝ ↦
        noChangeLaw Q {ω | logThresholdParam b γ < maxPartialSum Y_0 (blockLenParam ε I_δ γ) ω})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hb_seq_lim.comp (tendsto_blockLenParam_atTop hε hI))
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_gt_atTop 1] with γ hγ
    refine measure_mono fun ω hω ↦ lt_of_le_of_lt ?_ (mem_ofPred.mp hω)
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
    have hfloor_le : (blockLenParam ε I_δ γ : ℝ) ≤ (1 - ε) * Real.log γ / I_δ := by
      rw [blockLenParam_def]
      exact Nat.floor_le (div_nonneg (mul_nonneg h1ε.le (Real.log_pos hγ).le) hI.le)
    have hL_pos : 0 < L := mul_pos (div_pos hb_pos h1ε) hI
    calc b_seq (blockLenParam ε I_δ γ)
        ≤ L * ((1 - ε) * Real.log γ / I_δ) := mul_le_mul_of_nonneg_left hfloor_le hL_pos.le
      _ = logThresholdParam b γ := by
          rw [logThresholdParam_def]; dsimp [L]; field_simp [h1ε.ne', hI.ne']
  refine ⟨u, by simpa using hu1.add hu2, ?_⟩
  have hf_ev : ∀ᶠ γ : ℝ in atTop, 1 ≤ blockLenParam ε I_δ γ :=
    (tendsto_blockLenParam_atTop hε hI).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hf_ev] with γ hγ1 hf1
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hTγ := hT_stop γ hγ_pos
  obtain ⟨k, hk1, hy, _, hnull_le⟩ :=
    exists_arl_low_cond_window P hTγ hf1 hγ_pos (hT_arl γ hγ_pos)
  have hpos_Q : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T γ ω} ≠ 0 := by
    rwa [changeLaw_le_stoppingTime_eq_noChangeLaw P Q hTγ k]
  refine ⟨k, hk1, hpos_Q, mul_one_sub_le_condDelay_of_arlBlockEvent_le hTγ hf1 hpos_Q ?_⟩
  refine (cond_changeLaw_arlBlockEvent_le hQP hTγ hk1 hf1 hy (logThresholdParam b γ)).trans ?_
  dsimp only [u]; gcongr
  calc ENNReal.ofReal (Real.exp (logThresholdParam b γ)) *
          (noChangeLaw P (arlBlockEvent (T γ) k (blockLenParam ε I_δ γ) ∩
              {ω | (k : WithTop ℕ) ≤ T γ ω}) /
            noChangeLaw P {ω | (k : WithTop ℕ) ≤ T γ ω})
      ≤ ENNReal.ofReal (Real.exp (logThresholdParam b γ)) *
          ENNReal.ofReal ((blockLenParam ε I_δ γ : ℝ) / γ) := by gcongr
    _ = ENNReal.ofReal
          (Real.exp (logThresholdParam b γ) * (blockLenParam ε I_δ γ : ℝ) / γ) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_div_assoc]

/-- **Quantitative eventual pointwise CADD lower bound.** Under an ARL-calibrated stopping-time
family `T` (`ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ)` for all `γ > 0`) over a class `𝓜` of
probability measures and a post-change probability measure `Q` with `0 < klInf Q 𝓜 < ⊤`, for every
`c < 1 / (klInf Q 𝓜).toReal` one has eventually
`ENNReal.ofReal c ≤ compositeCADD 𝓜 Q (T γ) / ENNReal.ofReal (Real.log γ)`. -/
theorem eventually_le_compositeCADD_div_log {𝓜 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ)) {Q : Measure 𝓧}
    [IsProbabilityMeasure Q] (hI_pos : 0 < klInf Q 𝓜) (hI_fin : klInf Q 𝓜 < ⊤) {c : ℝ}
    (hc : c < 1 / (klInf Q 𝓜).toReal) :
    ∀ᶠ γ : ℝ in atTop,
      ENNReal.ofReal c ≤ compositeCADD 𝓜 Q (T γ) / ENNReal.ofReal (Real.log γ) := by
  by_cases hc_pos : c ≤ 0
  · exact Eventually.of_forall fun _ ↦ by simp [ENNReal.ofReal_eq_zero.mpr hc_pos]
  push Not at hc_pos
  let I₀ : ℝ := (klInf Q 𝓜).toReal
  have hI₀_pos : 0 < I₀ := ENNReal.toReal_pos hI_pos.ne' hI_fin.ne
  obtain ⟨δ, hδ_pos, ε, hε_mem, θ, hθ_mem, hc_lt_prod⟩ :=
    exists_calibration_triple hc_pos hI₀_pos hc
  let I_δ : ℝ := I₀ + δ
  have hI_δ_pos : 0 < I_δ := add_pos hI₀_pos hδ_pos
  obtain ⟨P_δ, hP_mem, _, hkl_le, _, hQP, hint, _⟩ :=
    exists_near_minimizer_klInf h𝓜 hI_pos hI_fin hδ_pos
  let _ : IsProbabilityMeasure P_δ := h𝓜 P_δ hP_mem
  have hμ_le : (InformationTheory.klDiv Q P_δ).toReal ≤ I_δ := by
    have htop : klInf Q 𝓜 + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hI_fin.ne, ENNReal.ofReal_ne_top⟩
    calc (InformationTheory.klDiv Q P_δ).toReal
        ≤ (klInf Q 𝓜 + ENNReal.ofReal δ).toReal := ENNReal.toReal_mono htop hkl_le
      _ = I₀ + δ := by
          rw [ENNReal.toReal_add hI_fin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ_pos.le]
  have hP_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ expectedRunLength P_δ (T γ) := fun γ hγ ↦
    (hT_arl γ hγ).trans (worstCaseARL_le_expectedRunLength hP_mem (T γ))
  obtain ⟨u, hu_lim, hu_ev⟩ :=
    exists_condDelay_ge_blockLenParam_mul_one_sub hQP hint hT_stop hP_arl hε_mem hI_δ_pos hμ_le
  have hu_small : ∀ᶠ γ : ℝ in atTop, u γ ≤ ENNReal.ofReal θ :=
    hu_lim.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hθ_mem.1))
  have hf_ratio : ∀ᶠ γ : ℝ in atTop,
      c ≤ ((blockLenParam ε I_δ γ : ℝ) / Real.log γ) * (1 - θ) :=
    ((tendsto_blockLenParam_div_log hε_mem hI_δ_pos).mul tendsto_const_nhds).eventually
      (Ici_mem_nhds hc_lt_prod)
  filter_upwards [eventually_gt_atTop 1, hu_ev, hu_small, hf_ratio]
    with γ hγ1 ⟨k, hk1, hpos_k, hcond_le⟩ hu_le hf_le
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hsub_θ : ENNReal.ofReal (1 - θ) ≤ 1 - u γ := by
    calc ENNReal.ofReal (1 - θ)
        = 1 - ENNReal.ofReal θ := by rw [ENNReal.ofReal_sub 1 hθ_mem.1.le, ENNReal.ofReal_one]
      _ ≤ 1 - u γ := tsub_le_tsub_left hu_le 1
  have hcadd_ge : ((blockLenParam ε I_δ γ : ℕ) : ℝ≥0∞) * (1 - u γ) ≤ compositeCADD 𝓜 Q (T γ) :=
    hcond_le.trans ((condDelay_le_pollakCADD hk1 hpos_k).trans
      (pollakCADD_le_compositeCADD hP_mem (T γ)))
  calc ENNReal.ofReal c
      ≤ ENNReal.ofReal (((blockLenParam ε I_δ γ : ℝ) / Real.log γ) * (1 - θ)) :=
        ENNReal.ofReal_le_ofReal hf_le
    _ = (((blockLenParam ε I_δ γ : ℕ) : ℝ≥0∞) / ENNReal.ofReal (Real.log γ)) *
          ENNReal.ofReal (1 - θ) := by
        rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hlog_pos.le),
          ENNReal.ofReal_div_of_pos hlog_pos, ENNReal.ofReal_natCast]
    _ = (((blockLenParam ε I_δ γ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - θ)) /
          ENNReal.ofReal (Real.log γ) := by
        rw [mul_comm, ← mul_div_assoc, mul_comm (ENNReal.ofReal (1 - θ))]
    _ ≤ (((blockLenParam ε I_δ γ : ℕ) : ℝ≥0∞) * (1 - u γ)) / ENNReal.ofReal (Real.log γ) := by
        gcongr
    _ ≤ compositeCADD 𝓜 Q (T γ) / ENNReal.ofReal (Real.log γ) := by gcongr

/-- **Universal pointwise CADD lower bound (`ℝ≥0∞` `liminf` form).** For any ARL-calibrated
stopping-time family `T` (`ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ)` for all `γ > 0`) over a class
`𝓜` of probability measures and any post-change probability measure `Q` with
`0 < klInf Q 𝓜 < ⊤`,
`(klInf Q 𝓜)⁻¹ ≤ liminf_{γ → ∞} compositeCADD 𝓜 Q (T γ) / ENNReal.ofReal (Real.log γ)`. -/
theorem inv_klInf_le_liminf_compositeCADD_div_log {𝓜 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ)) {Q : Measure 𝓧}
    [IsProbabilityMeasure Q] (hI_pos : 0 < klInf Q 𝓜) (hI_fin : klInf Q 𝓜 < ⊤) :
    (klInf Q 𝓜)⁻¹ ≤ Filter.liminf
      (fun γ : ℝ ↦ compositeCADD 𝓜 Q (T γ) / ENNReal.ofReal (Real.log γ)) atTop := by
  let I₀ : ℝ := (klInf Q 𝓜).toReal
  have hI₀_pos : 0 < I₀ := ENNReal.toReal_pos hI_pos.ne' hI_fin.ne
  rw [← ENNReal.ofReal_toReal hI_fin.ne, ← ENNReal.ofReal_inv_of_pos hI₀_pos, ← one_div]
  have hseq_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / I₀ - 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal (1 / I₀))) := by
    simpa only [Function.comp_def, sub_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  refine le_of_tendsto hseq_lim (Eventually.of_forall fun n ↦ Filter.le_liminf_of_le (h := ?_))
  exact eventually_le_compositeCADD_div_log h𝓜 hT_stop hT_arl hI_pos hI_fin
    (sub_lt_self _ (by positivity))

/-- **Universal pointwise CADD lower bound (`ℝ` `liminf` form).** When `compositeCADD 𝓜 Q (T γ)`
is eventually finite and `(compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ` is cobounded under
`(· ≥ ·)` along `atTop` (automatic whenever the normalized delay is eventually bounded above), the
real-valued `liminf` is at least `1 / (klInf Q 𝓜).toReal`. -/
theorem one_div_toReal_klInf_le_liminf_toReal_compositeCADD_div_log {𝓜 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ)) {Q : Measure 𝓧}
    [IsProbabilityMeasure Q] (hI_pos : 0 < klInf Q 𝓜) (hI_fin : klInf Q 𝓜 < ⊤)
    (hfin : ∀ᶠ γ : ℝ in atTop, compositeCADD 𝓜 Q (T γ) ≠ ⊤)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun γ : ℝ ↦ (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ)) :
    1 / (klInf Q 𝓜).toReal ≤ Filter.liminf
      (fun γ : ℝ ↦ (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ Filter.le_liminf_of_le hcobdd ?_
  by_cases hc0 : c ≤ 0
  · filter_upwards [eventually_gt_atTop 1] with γ hγ1
    exact hc0.trans (div_nonneg ENNReal.toReal_nonneg (Real.log_pos hγ1).le)
  · push Not at hc0
    filter_upwards [eventually_gt_atTop 1, hfin,
      eventually_le_compositeCADD_div_log h𝓜 hT_stop hT_arl hI_pos hI_fin hc]
      with γ hγ1 htop hle
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    have hrhs_top : compositeCADD 𝓜 Q (T γ) / ENNReal.ofReal (Real.log γ) ≠ ⊤ :=
      ENNReal.div_ne_top htop (ENNReal.ofReal_pos.mpr hlog_pos).ne'
    have hto := ENNReal.toReal_mono hrhs_top hle
    rwa [ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hlog_pos.le] at hto

/-- **Universal pointwise CADD lower bound (`Tendsto` specialization in `ℝ`).** If
`compositeCADD 𝓜 Q (T γ)` is eventually finite and
`(compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ → L` as `γ → ∞`, then
`1 / (klInf Q 𝓜).toReal ≤ L`. -/
theorem le_of_tendsto_compositeCADD_div_log {𝓜 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ)) {Q : Measure 𝓧}
    [IsProbabilityMeasure Q] (hI_pos : 0 < klInf Q 𝓜) (hI_fin : klInf Q 𝓜 < ⊤)
    (hfin : ∀ᶠ γ : ℝ in atTop, compositeCADD 𝓜 Q (T γ) ≠ ⊤) {L : ℝ}
    (hlim : Tendsto (fun γ : ℝ ↦ (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) atTop (𝓝 L)) :
    1 / (klInf Q 𝓜).toReal ≤ L := by
  rw [← hlim.liminf_eq]
  exact one_div_toReal_klInf_le_liminf_toReal_compositeCADD_div_log h𝓜 hT_stop hT_arl hI_pos
    hI_fin hfin hlim.isCoboundedUnder_ge

end PointwiseLowerBound

/-! ### 3. Minimax CADD Lower Bound -/

section MinimaxLowerBound

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Quantitative eventual minimax CADD lower bound (`ℝ≥0∞` form).** Whenever `𝒬` contains at
least one probability measure `Q` with `0 < klInf Q 𝓜 < ⊤`, for every `c < 1` one has eventually
`ENNReal.ofReal c ≤ ⨆ Q ∈ 𝒬, (klInf Q 𝓜 * compositeCADD 𝓜 Q (T γ)) / ofReal (log γ)`. -/
theorem eventually_le_iSup_klInf_mul_compositeCADD_div_log {𝓜 𝒬 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ))
    (h𝒬 : ∃ Q ∈ 𝒬, IsProbabilityMeasure Q ∧ 0 < klInf Q 𝓜 ∧ klInf Q 𝓜 < ⊤) {c : ℝ}
    (hc : c < 1) :
    ∀ᶠ γ : ℝ in atTop, ENNReal.ofReal c ≤
      ⨆ Q ∈ 𝒬, (klInf Q 𝓜 * compositeCADD 𝓜 Q (T γ)) / ENNReal.ofReal (Real.log γ) := by
  by_cases hc_pos : c ≤ 0
  · exact Eventually.of_forall fun _ ↦ by simp [ENNReal.ofReal_eq_zero.mpr hc_pos]
  push Not at hc_pos
  obtain ⟨Q₀, hQ₀_mem, hQ₀_prob, hI_pos, hI_fin⟩ := h𝒬
  let _ : IsProbabilityMeasure Q₀ := hQ₀_prob
  let I₀ : ℝ := (klInf Q₀ 𝓜).toReal
  have hI₀_pos : 0 < I₀ := ENNReal.toReal_pos hI_pos.ne' hI_fin.ne
  have hc_div : c / I₀ < 1 / I₀ := div_lt_div_of_pos_right hc hI₀_pos
  filter_upwards [eventually_le_compositeCADD_div_log h𝓜 hT_stop hT_arl hI_pos hI_fin hc_div]
    with γ hγ
  have hkl_eq : klInf Q₀ 𝓜 = ENNReal.ofReal I₀ := (ENNReal.ofReal_toReal hI_fin.ne).symm
  calc ENNReal.ofReal c
      = ENNReal.ofReal (I₀ * (c / I₀)) := by rw [mul_div_cancel₀ c hI₀_pos.ne']
    _ = klInf Q₀ 𝓜 * ENNReal.ofReal (c / I₀) := by rw [hkl_eq, ENNReal.ofReal_mul hI₀_pos.le]
    _ ≤ klInf Q₀ 𝓜 * (compositeCADD 𝓜 Q₀ (T γ) / ENNReal.ofReal (Real.log γ)) := by gcongr
    _ = (klInf Q₀ 𝓜 * compositeCADD 𝓜 Q₀ (T γ)) / ENNReal.ofReal (Real.log γ) :=
          (mul_div_assoc _ _ _).symm
    _ ≤ ⨆ Q ∈ 𝒬, (klInf Q 𝓜 * compositeCADD 𝓜 Q (T γ)) / ENNReal.ofReal (Real.log γ) :=
          le_biSup (fun Q ↦ (klInf Q 𝓜 * compositeCADD 𝓜 Q (T γ)) / ENNReal.ofReal (Real.log γ))
            hQ₀_mem

/-- **Minimax CADD lower bound (`ℝ≥0∞` `liminf` form).** For any ARL-calibrated stopping-time
family `T` (`ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ)` for all `γ > 0`) over a class `𝓜` of
probability measures and any post-change class `𝒬` containing at least one probability measure `Q`
with `0 < klInf Q 𝓜 < ⊤`, the `liminf` as `γ → ∞` of
`⨆ Q ∈ 𝒬, (klInf Q 𝓜 * compositeCADD 𝓜 Q (T γ)) / ENNReal.ofReal (Real.log γ)` is at least `1`. -/
theorem one_le_liminf_iSup_klInf_mul_compositeCADD_div_log {𝓜 𝒬 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ))
    (h𝒬 : ∃ Q ∈ 𝒬, IsProbabilityMeasure Q ∧ 0 < klInf Q 𝓜 ∧ klInf Q 𝓜 < ⊤) :
    (1 : ℝ≥0∞) ≤ Filter.liminf
      (fun γ : ℝ ↦
        ⨆ Q ∈ 𝒬, (klInf Q 𝓜 * compositeCADD 𝓜 Q (T γ)) / ENNReal.ofReal (Real.log γ))
      atTop := by
  have hseq_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one, Function.comp_def, sub_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  refine le_of_tendsto hseq_lim (Eventually.of_forall fun n ↦ Filter.le_liminf_of_le (h := ?_))
  exact eventually_le_iSup_klInf_mul_compositeCADD_div_log h𝓜 hT_stop hT_arl h𝒬
    (sub_lt_self 1 (by positivity))

/-- **Quantitative eventual minimax CADD lower bound (`ℝ` `sSup` form).** If `𝒬` contains a
probability measure `Q₀` with `0 < klInf Q₀ 𝓜 < ⊤` and eventually `compositeCADD 𝓜 Q₀ (T γ) ≠ ⊤`,
and the normalized delay image over `𝒬` is eventually `BddAbove`, then for every `c < 1` (in
particular `c = 1 - ε` for `ε > 0`), `c` eventually bounds
`sSup ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬)` from
below. -/
theorem eventually_le_sSup_toReal_klInf_mul_compositeCADD_div_log {𝓜 𝒬 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ))
    (h𝒬 : ∃ Q₀ ∈ 𝒬, IsProbabilityMeasure Q₀ ∧ 0 < klInf Q₀ 𝓜 ∧ klInf Q₀ 𝓜 < ⊤ ∧
      ∀ᶠ γ : ℝ in atTop, compositeCADD 𝓜 Q₀ (T γ) ≠ ⊤)
    (hbdd : ∀ᶠ γ : ℝ in atTop, BddAbove
      ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬))
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ γ : ℝ in atTop, c ≤ sSup
      ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬) := by
  obtain ⟨Q₀, hQ₀_mem, hQ₀_prob, hI_pos, hI_fin, hQ₀_fin⟩ := h𝒬
  let _ : IsProbabilityMeasure Q₀ := hQ₀_prob
  let I₀ : ℝ := (klInf Q₀ 𝓜).toReal
  have hI₀_pos : 0 < I₀ := ENNReal.toReal_pos hI_pos.ne' hI_fin.ne
  by_cases hc0 : c ≤ 0
  · filter_upwards [eventually_gt_atTop 1, hbdd] with γ hγ1 hbdd_γ
    have h0_le : 0 ≤ I₀ * (compositeCADD 𝓜 Q₀ (T γ)).toReal / Real.log γ :=
      div_nonneg (mul_nonneg hI₀_pos.le ENNReal.toReal_nonneg) (Real.log_pos hγ1).le
    exact hc0.trans (h0_le.trans (le_csSup hbdd_γ (mem_image_of_mem _ hQ₀_mem)))
  · push Not at hc0
    have hc_div : c / I₀ < 1 / I₀ := div_lt_div_of_pos_right hc hI₀_pos
    filter_upwards [eventually_gt_atTop 1, hQ₀_fin, hbdd,
      eventually_le_compositeCADD_div_log h𝓜 hT_stop hT_arl hI_pos hI_fin hc_div]
      with γ hγ1 htop hbdd_γ hle
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    have hrhs_top : compositeCADD 𝓜 Q₀ (T γ) / ENNReal.ofReal (Real.log γ) ≠ ⊤ :=
      ENNReal.div_ne_top htop (ENNReal.ofReal_pos.mpr hlog_pos).ne'
    have hto := ENNReal.toReal_mono hrhs_top hle
    rw [ENNReal.toReal_ofReal (div_pos hc0 hI₀_pos).le, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hlog_pos.le] at hto
    have hmul : c ≤ I₀ * (compositeCADD 𝓜 Q₀ (T γ)).toReal / Real.log γ := by
      have h1 := mul_le_mul_of_nonneg_left hto hI₀_pos.le
      rwa [mul_div_cancel₀ c hI₀_pos.ne', ← mul_div_assoc] at h1
    exact hmul.trans (le_csSup hbdd_γ (mem_image_of_mem _ hQ₀_mem))

/-- **Minimax CADD lower bound (`ℝ` `sSup` `liminf` form).** Under eventual boundedness above of
the normalized delay image over `𝒬`, eventual finiteness at a separated witness `Q₀ ∈ 𝒬`, and
coboundedness under `(· ≥ ·)` along `atTop`, the real `liminf` of the `sSup` over `𝒬` is at least
`1`. -/
theorem one_le_liminf_sSup_toReal_klInf_mul_compositeCADD_div_log {𝓜 𝒬 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ))
    (h𝒬 : ∃ Q₀ ∈ 𝒬, IsProbabilityMeasure Q₀ ∧ 0 < klInf Q₀ 𝓜 ∧ klInf Q₀ 𝓜 < ⊤ ∧
      ∀ᶠ γ : ℝ in atTop, compositeCADD 𝓜 Q₀ (T γ) ≠ ⊤)
    (hbdd : ∀ᶠ γ : ℝ in atTop, BddAbove
      ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬))
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun γ : ℝ ↦ sSup
      ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬))) :
    1 ≤ Filter.liminf (fun γ : ℝ ↦ sSup
      ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬))
      atTop :=
  le_of_forall_lt_imp_le_of_dense fun _ hc ↦ Filter.le_liminf_of_le hcobdd
    (eventually_le_sSup_toReal_klInf_mul_compositeCADD_div_log h𝓜 hT_stop hT_arl h𝒬 hbdd hc)

/-- **Minimax CADD lower bound (`Tendsto` specialization for `sSup` in `ℝ`).** If `𝒬` contains a
probability measure `Q₀` with `0 < klInf Q₀ 𝓜 < ⊤` and eventually `compositeCADD 𝓜 Q₀ (T γ) ≠ ⊤`,
the normalized delay image over `𝒬` is eventually `BddAbove`, and its `sSup` converges to `L` as
`γ → ∞`, then `1 ≤ L`. -/
theorem le_of_tendsto_sSup_toReal_klInf_mul_compositeCADD_div_log {𝓜 𝒬 : Set (Measure 𝓧)}
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration 𝓧) (T γ))
    (hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤ worstCaseARL 𝓜 (T γ))
    (h𝒬 : ∃ Q₀ ∈ 𝒬, IsProbabilityMeasure Q₀ ∧ 0 < klInf Q₀ 𝓜 ∧ klInf Q₀ 𝓜 < ⊤ ∧
      ∀ᶠ γ : ℝ in atTop, compositeCADD 𝓜 Q₀ (T γ) ≠ ⊤)
    (hbdd : ∀ᶠ γ : ℝ in atTop, BddAbove
      ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬))
    {L : ℝ}
    (hlim : Tendsto
      (fun γ : ℝ ↦ sSup
        ((fun Q ↦ (klInf Q 𝓜).toReal * (compositeCADD 𝓜 Q (T γ)).toReal / Real.log γ) '' 𝒬))
      atTop (𝓝 L)) :
    1 ≤ L := by
  rw [← hlim.liminf_eq]
  exact one_le_liminf_sSup_toReal_klInf_mul_compositeCADD_div_log h𝓜 hT_stop hT_arl h𝒬 hbdd
    hlim.isCoboundedUnder_ge

end MinimaxLowerBound

end Papers.arxiv_2602_05272
