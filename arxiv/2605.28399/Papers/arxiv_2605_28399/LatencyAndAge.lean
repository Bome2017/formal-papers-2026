module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songita Das, Gourab Ghatak, Chen Quan,
   Geethu Joseph, "Information Age-Controllability Trade-offs in Communication-Constrained
   Networks", arXiv:2605.28399 (v1), https://arxiv.org/abs/2605.28399. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Notation
public import Papers.arxiv_2605_28399.ControlSystem
public import Papers.arxiv_2605_28399.RunLengthProbability
public import Papers.arxiv_2605_28399.StochasticGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peak Latency and Peak Age of Information

This module formalizes Definitions 2–4 (Section III) and Theorems 2–3 (Section III.B) in Songita
Das, Gourab Ghatak, Chen Quan, and Geethu Joseph, *Information Age-Controllability Trade-offs in
Communication-Constrained Networks* (`arXiv:2605.28399v1`).

## Main declarations

- `Papers.arxiv_2605_28399.blockSuccess`, `Papers.arxiv_2605_28399.initialFailureRun`,
  `Papers.arxiv_2605_28399.trailingFailureRun`, `Papers.arxiv_2605_28399.singleBlockCondExp`:
  block-level transmission success indicator `Z(k)`, initial failure run `X_k`, trailing failure
  run `W_i`, and conditional expectation `q / p - T q^T / (1 - q^T)`.
- `Papers.arxiv_2605_28399.peakLatencyFirstInput`,
  `Papers.arxiv_2605_28399.paoiAtReception`, `Papers.arxiv_2605_28399.paoiFirstInput`,
  `Papers.arxiv_2605_28399.paoiAtReception_eq_paoiFirstInput`,
  `Papers.arxiv_2605_28399.multiBlockMeasure`, `Papers.arxiv_2605_28399.expectedPeakLatency`,
  `Papers.arxiv_2605_28399.expectedPAoI`,
  `Papers.arxiv_2605_28399.condExp_peakLatencyFirstInput`,
  `condExp_paoiFirstInput`: Definitions 2–4 and exact conditional expectations in Theorems 2–3.

## Source correspondence (`main.tex`, `arXiv:2605.28399v1`)

- Section III, Definition 2 — `initialFailureRun`, `trailingFailureRun`,
  `peakLatencyFirstInput`.
- Section III, Definition 3 (`main.tex:326–334`) & Definition 4 —
  `paoiAtReception`, `paoiFirstInput`, `paoiAtReception_eq_paoiFirstInput`.
- Section III.B, Theorem 2 (`\label{Theo:1}`, `\eqref{Theorem1}`) & Appendix C —
  `singleBlockCondExp`, `expectedPeakLatency`,
  `condExp_peakLatencyFirstInput`.
- Section III.B, Theorem 3 (`\label{Theo:2}`, `\eqref{th2}`) & Appendix D —
  `expectedPAoI`, `condExp_paoiFirstInput`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_28399

/-! ### Single-block success indicator and failure runs (`Z(k)`, `X_k`, `W_i`) -/

section SingleBlockRuns

/-- Binary indicator `Z(k) ∈ {0, 1}` denoting whether a block `w : Fin T → Bool` contains at least
one successful transmission (`true`). -/
def blockSuccess {T : ℕ} (w : Fin T → Bool) : Bool :=
  decide (∃ t : Fin T, w t = true)

/-- Defining equation for `blockSuccess`. -/
theorem blockSuccess_def {T : ℕ} (w : Fin T → Bool) :
    blockSuccess w = decide (∃ t : Fin T, w t = true) := rfl

theorem blockSuccess_true_iff {T : ℕ} (w : Fin T → Bool) :
    blockSuccess w = true ↔ ∃ t : Fin T, w t = true := by
  simp [blockSuccess_def]

theorem blockSuccess_false_iff {T : ℕ} (w : Fin T → Bool) :
    blockSuccess w = false ↔ ∀ t : Fin T, w t = false := by
  rw [← Bool.not_eq_true, blockSuccess_true_iff]
  push Not
  simp

/-- Length `X_k ∈ {0, ..., T}` of the initial run of consecutive failed slots (`false`) at the
start of block `w`. -/
def initialFailureRun {T : ℕ} (w : Fin T → Bool) : ℕ :=
  (List.ofFn w).leadingRun false

/-- Defining equation for `initialFailureRun`. -/
theorem initialFailureRun_def {T : ℕ} (w : Fin T → Bool) :
    initialFailureRun w = (List.ofFn w).leadingRun false := rfl

theorem initialFailureRun_le {T : ℕ} (w : Fin T → Bool) :
    initialFailureRun w ≤ T := by
  simpa [initialFailureRun_def, List.length_ofFn] using
    List.leadingRun_le_length false (List.ofFn w)

theorem initialFailureRun_eq_length_iff {T : ℕ} (w : Fin T → Bool) :
    initialFailureRun w = T ↔ ∀ t : Fin T, w t = false := by
  induction T with
  | zero => simp [initialFailureRun_def]
  | succ T ih =>
    rw [initialFailureRun_def, List.ofFn_succ, List.leadingRun_cons]
    cases h0 : w 0 with
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact ⟨(fun h ↦ by cases h), fun hall ↦ by have := hall 0; rw [h0] at this; cases this⟩
    | false =>
      simp only [↓reduceIte, Nat.add_right_cancel_iff]
      rw [← initialFailureRun_def, ih (fun i ↦ w i.succ), Fin.forall_fin_succ]
      simp [h0]

theorem initialFailureRun_lt_iff_blockSuccess {T : ℕ} (w : Fin T → Bool) :
    initialFailureRun w < T ↔ blockSuccess w = true := by
  have hle := initialFailureRun_le w
  rw [← Bool.not_eq_false, blockSuccess_false_iff, ← initialFailureRun_eq_length_iff]
  omega

theorem initialFailureRun_eq_iff {T n : ℕ} (hn : n < T) (w : Fin T → Bool) :
    initialFailureRun w = n ↔ (∀ j : Fin T, j.1 < n → w j = false) ∧ w ⟨n, hn⟩ = true := by
  induction T generalizing n with
  | zero => omega
  | succ T ih =>
    rw [initialFailureRun_def, List.ofFn_succ, List.leadingRun_cons]
    cases h0 : w 0 with
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      cases n with
      | zero => simp [h0]
      | succ m =>
        refine ⟨(fun h ↦ by cases h), ?_⟩
        rintro ⟨hfalse, _⟩
        have := hfalse 0 (Nat.zero_lt_succ m); rw [h0] at this; cases this
    | false =>
      simp only [↓reduceIte]
      cases n with
      | zero => simp [h0]
      | succ m =>
        have hm : m < T := Nat.lt_of_succ_lt_succ hn
        rw [Nat.add_right_cancel_iff, ← initialFailureRun_def, ih hm]
        constructor
        · rintro ⟨hpref, htrue⟩
          refine ⟨fun j ↦ ?_, htrue⟩
          refine Fin.cases (fun _ ↦ h0) (fun i hi ↦ ?_) j
          exact hpref i (Nat.lt_of_succ_lt_succ hi)
        · rintro ⟨hpref, htrue⟩
          exact ⟨fun i hi ↦ hpref i.succ (Nat.succ_lt_succ hi), htrue⟩

/-- Length `W_i ∈ {0, ..., T}` of the trailing run of consecutive failed slots (`false`) after
the last successful slot until the end of block `w`. -/
def trailingFailureRun {T : ℕ} (w : Fin T → Bool) : ℕ :=
  initialFailureRun (fun i ↦ w i.rev)

/-- Defining equation for `trailingFailureRun`. -/
theorem trailingFailureRun_def {T : ℕ} (w : Fin T → Bool) :
    trailingFailureRun w = initialFailureRun (fun i ↦ w i.rev) := rfl

theorem trailingFailureRun_le {T : ℕ} (w : Fin T → Bool) :
    trailingFailureRun w ≤ T :=
  initialFailureRun_le _

theorem trailingFailureRun_lt_iff_blockSuccess {T : ℕ} (w : Fin T → Bool) :
    trailingFailureRun w < T ↔ blockSuccess w = true := by
  rw [trailingFailureRun_def, initialFailureRun_lt_iff_blockSuccess,
    blockSuccess_true_iff, blockSuccess_true_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩

theorem trailingFailureRun_eq_iff {T n : ℕ} (hn : n < T) (w : Fin T → Bool) :
    trailingFailureRun w = n ↔
      (∀ j : Fin T, T - 1 - n < j.1 → w j = false) ∧ w ⟨T - 1 - n, by omega⟩ = true := by
  rw [trailingFailureRun_def, initialFailureRun_eq_iff hn]
  have hrev_idx : (⟨n, hn⟩ : Fin T).rev = ⟨T - 1 - n, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  rw [hrev_idx]
  refine and_congr_left' ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
  · have hrev_lt : j.rev.1 < n := by simp [Fin.rev]; omega
    simpa using h j.rev hrev_lt
  · have hrev_gt : T - 1 - n < i.rev.1 := by simp [Fin.rev]; omega
    exact h i.rev hrev_gt

private lemma prob_bernoulliBlockMeasure_all_false {T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBlockMeasure T p).real {w : Fin T → Bool | ∀ j : Fin T, w j = false} =
      (1 - p) ^ T := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have hset :
      ({w : Fin T → Bool | ∀ j : Fin T, w j = false}) =
        Set.univ.pi fun _ : Fin T ↦ ({false} : Set Bool) := by
    ext w; simp
  rw [measureReal_def, hset, bernoulliBlockMeasure_def, Measure.pi_pi]
  have hprod : (∏ _ : Fin T, bernoulliBoolMeasure p {false}) = (ENNReal.ofReal (1 - p)) ^ T := by
    rw [Finset.prod_const, Finset.card_fin, bernoulliBoolMeasure_singleton_false]
  rw [hprod, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) T)]

private lemma prob_bernoulliBlockMeasure_cylinder {T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin T)) (idx : Fin T) (hidx : idx ∉ S) :
    (bernoulliBlockMeasure T p).real
      {w : Fin T → Bool | (∀ j ∈ S, w j = false) ∧ w idx = true} =
      (1 - p) ^ S.card * p := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  let B : Fin T → Set Bool := fun j ↦
    if j ∈ S then {false} else if j = idx then {true} else Set.univ
  have hset :
      ({w : Fin T → Bool | (∀ j ∈ S, w j = false) ∧ w idx = true}) = Set.univ.pi B := by
    ext w
    simp only [mem_ofPred_eq, mem_univ_pi, B]
    constructor
    · rintro ⟨hS, hidx_eq⟩ j
      split_ifs with hjS hjidx
      · exact hS j hjS
      · subst hjidx; exact hidx_eq
      · trivial
    · intro hB
      refine ⟨fun j hjS ↦ ?_, ?_⟩
      · have h := hB j
        simp only [hjS, ↓reduceIte, mem_singleton_iff] at h
        exact h
      · have h := hB idx
        simp only [hidx, ↓reduceIte, mem_singleton_iff] at h
        exact h
  rw [measureReal_def, hset, bernoulliBlockMeasure_def, Measure.pi_pi]
  have hprod :
      (∏ j : Fin T, bernoulliBoolMeasure p (B j)) =
        ENNReal.ofReal ((1 - p) ^ S.card * p) := by
    have hsplit :
        (∏ j : Fin T, bernoulliBoolMeasure p (B j)) =
          (∏ j ∈ S, bernoulliBoolMeasure p (B j)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin T ↦ j ∉ S), bernoulliBoolMeasure p (B j) := by
      simpa using (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin T ↦ j ∈ S)
        (fun j ↦ bernoulliBoolMeasure p (B j))).symm
    have h1 : (∏ j ∈ S, bernoulliBoolMeasure p (B j)) = ENNReal.ofReal ((1 - p) ^ S.card) := by
      have hterm : ∀ j ∈ S, bernoulliBoolMeasure p (B j) = ENNReal.ofReal (1 - p) := by
        intro j hj
        simp only [B, hj, ↓reduceIte, bernoulliBoolMeasure_singleton_false]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
    have h2 :
        (∏ j ∈ Finset.univ.filter (fun j : Fin T ↦ j ∉ S), bernoulliBoolMeasure p (B j)) =
          ENNReal.ofReal p := by
      have hmem : idx ∈ Finset.univ.filter (fun j : Fin T ↦ j ∉ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩
      rw [Finset.prod_eq_single idx]
      · simp only [B, hidx, ↓reduceIte, bernoulliBoolMeasure_singleton_true]
      · intro j hj hne
        have hjS : j ∉ S := (Finset.mem_filter.mp hj).2
        simp only [B, hjS, hne, ↓reduceIte, measure_univ]
      · intro habs; exact absurd hmem habs
    rw [hsplit, h1, h2, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hp1) S.card)]
  rw [hprod, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) S.card) hp0)]

theorem prob_blockSuccess_false {T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBlockMeasure T p).real {w : Fin T → Bool | blockSuccess w = false} =
      (1 - p) ^ T := by
  have heq :
      ({w : Fin T → Bool | blockSuccess w = false}) =
        {w : Fin T → Bool | ∀ j : Fin T, w j = false} := by
    ext w; exact blockSuccess_false_iff w
  rw [heq, prob_bernoulliBlockMeasure_all_false hp0 hp1]

theorem prob_blockSuccess_true {T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBlockMeasure T p).real {w : Fin T → Bool | blockSuccess w = true} =
      1 - (1 - p) ^ T := by
  have := isProbabilityMeasure_bernoulliBlockMeasure (T := T) hp0 hp1
  have hcompl :
      ({w : Fin T → Bool | blockSuccess w = true}) =
        ({w : Fin T → Bool | blockSuccess w = false})ᶜ := by
    ext w; simp
  rw [measureReal_def, hcompl, prob_compl_eq_one_sub .of_discrete,
    ENNReal.toReal_sub_of_le (prob_le_one (μ := bernoulliBlockMeasure T p)) ENNReal.one_ne_top,
    ENNReal.toReal_one, ← measureReal_def, prob_blockSuccess_false hp0 hp1]

theorem prob_initialFailureRun_eq {T n : ℕ} (hn : n < T) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBlockMeasure T p).real {w : Fin T → Bool | initialFailureRun w = n} =
      (1 - p) ^ n * p := by
  let S : Finset (Fin T) := Finset.univ.filter (fun j : Fin T ↦ j.1 < n)
  let idx : Fin T := ⟨n, hn⟩
  have hidx : idx ∉ S := by simp [S, idx]
  have hcard : S.card = n := by
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      exact ⟨⟨m, hm'.trans hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  have heq :
      ({w : Fin T → Bool | initialFailureRun w = n}) =
        {w : Fin T → Bool | (∀ j ∈ S, w j = false) ∧ w idx = true} := by
    ext w
    simp only [mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and, idx]
    exact initialFailureRun_eq_iff hn w
  rw [heq, prob_bernoulliBlockMeasure_cylinder hp0 hp1 S idx hidx, hcard]

theorem prob_trailingFailureRun_eq {T n : ℕ} (hn : n < T) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBlockMeasure T p).real {w : Fin T → Bool | trailingFailureRun w = n} =
      (1 - p) ^ n * p := by
  let S : Finset (Fin T) := Finset.univ.filter (fun j : Fin T ↦ T - 1 - n < j.1)
  let idx : Fin T := ⟨T - 1 - n, by omega⟩
  have hidx : idx ∉ S := by simp [S, idx]
  have hcard : S.card = n := by
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun j _ ↦ T - 1 - j.1) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      exact ⟨⟨T - 1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only; omega⟩, by dsimp only; omega⟩
  have heq :
      ({w : Fin T → Bool | trailingFailureRun w = n}) =
        {w : Fin T → Bool | (∀ j ∈ S, w j = false) ∧ w idx = true} := by
    ext w
    simp only [mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and, idx]
    exact trailingFailureRun_eq_iff hn w
  rw [heq, prob_bernoulliBlockMeasure_cylinder hp0 hp1 S idx hidx, hcard]

/-- Polynomial geometric sum identity `(1 - q)^2 ∑_{n=0}^{T-1} n q^n = q - T q^T + (T - 1) q^{T+1}`
valid for every `q : ℝ` and `T : ℕ` (including `q = 0`). -/
theorem geom_weighted_sum_identity (T : ℕ) (q : ℝ) :
    (1 - q) ^ 2 * ∑ n ∈ Finset.range T, (n : ℝ) * q ^ n =
      q - (T : ℝ) * q ^ T + ((T : ℝ) - 1) * q ^ (T + 1) := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Conditional expectation `q / p - T q^T / (1 - q^T)` (`q = 1 - p`) of both the initial failure
run `X_k` and trailing failure run `W_i` given a successful block (`\eqref{eq:exp_1}`,
`\eqref{eqX}`). -/
def singleBlockCondExp (T : ℕ) (p : ℝ) : ℝ :=
  (1 - p) / p - (T : ℝ) * (1 - p) ^ T / (1 - (1 - p) ^ T)

/-- Defining equation for `singleBlockCondExp`. -/
theorem singleBlockCondExp_def (T : ℕ) (p : ℝ) :
    singleBlockCondExp T p = (1 - p) / p - (T : ℝ) * (1 - p) ^ T / (1 - (1 - p) ^ T) := rfl

@[simp]
theorem singleBlockCondExp_one (T : ℕ) : singleBlockCondExp T 1 = 0 := by
  by_cases hT : T = 0 <;> simp [singleBlockCondExp_def, hT]

private lemma singleBlockCondExp_mul_denom {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    (∑ n ∈ Finset.range T, ((1 - p) ^ n * p) * (n : ℝ)) =
      (1 - (1 - p) ^ T) * singleBlockCondExp T p := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hqT : (1 - p) ^ T < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hden : 1 - (1 - p) ^ T ≠ 0 := by linarith
  have hp_ne : p ≠ 0 := hp0.ne'
  have hsum :
      (∑ n ∈ Finset.range T, ((1 - p) ^ n * p) * (n : ℝ)) =
        p * ∑ n ∈ Finset.range T, (n : ℝ) * (1 - p) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hgeom := geom_weighted_sum_identity T (1 - p)
  have h1q : 1 - (1 - p) = p := by ring
  rw [h1q] at hgeom
  rw [hsum, singleBlockCondExp_def]
  have halg :
      p * (∑ n ∈ Finset.range T, (n : ℝ) * (1 - p) ^ n) * p =
        p ^ 2 * ∑ n ∈ Finset.range T, (n : ℝ) * (1 - p) ^ n := by ring
  have hrhs :
      (1 - (1 - p) ^ T) * ((1 - p) / p - (T : ℝ) * (1 - p) ^ T / (1 - (1 - p) ^ T)) * p =
        (1 - p) - (T : ℝ) * (1 - p) ^ T + ((T : ℝ) - 1) * (1 - p) ^ (T + 1) := by
    field_simp [hp_ne, hden]
    ring
  exact mul_right_cancel₀ hp_ne (by linarith)

private lemma integral_on_blockSuccess_of_prob {T : ℕ} (hT : 1 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (f : (Fin T → Bool) → ℕ)
    (hlt : ∀ w, f w < T ↔ blockSuccess w = true)
    (hprob : ∀ n < T, (bernoulliBlockMeasure T p).real {w : Fin T → Bool | f w = n} =
      (1 - p) ^ n * p) :
    (∫ w in {w : Fin T → Bool | blockSuccess w = true},
        (f w : ℝ) ∂(bernoulliBlockMeasure T p)) =
      (1 - (1 - p) ^ T) * singleBlockCondExp T p := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hp0.le hp1
  have : IsProbabilityMeasure (bernoulliBlockMeasure T p) :=
    isProbabilityMeasure_bernoulliBlockMeasure hp0.le hp1
  let s : Finset (Fin T → Bool) := Finset.univ.filter (fun w ↦ blockSuccess w = true)
  have hs_coe : (s : Set (Fin T → Bool)) = {w : Fin T → Bool | blockSuccess w = true} := by
    ext w; simp [s]
  rw [← hs_coe, setIntegral_finset s (IntegrableOn.of_finite s.finite_toSet)]
  have hmaps : ∀ w ∈ s, f w ∈ Finset.range T := by
    intro w hw
    rw [Finset.mem_range, hlt]
    exact (Finset.mem_filter.mp hw).2
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun w : Fin T → Bool ↦ (bernoulliBlockMeasure T p).real {w} • (f w : ℝ))
  rw [← hfib]
  have hbucket (n : ℕ) (hn : n ∈ Finset.range T) :
      (∑ w ∈ s.filter (fun w ↦ f w = n),
        (bernoulliBlockMeasure T p).real {w} • (f w : ℝ)) =
        ((1 - p) ^ n * p) * (n : ℝ) := by
    have hnT : n < T := Finset.mem_range.mp hn
    have hfilt : s.filter (fun w ↦ f w = n) = Finset.univ.filter (fun w ↦ f w = n) := by
      ext w
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro heq
      rw [← hlt, heq]
      exact hnT
    have hsum_dirac :
        (∑ w ∈ Finset.univ.filter (fun w : Fin T → Bool ↦ f w = n),
          (bernoulliBlockMeasure T p).real {w}) =
          (bernoulliBlockMeasure T p).real {w : Fin T → Bool | f w = n} := by
      let t := Finset.univ.filter (fun w : Fin T → Bool ↦ f w = n)
      have ht_coe : (t : Set (Fin T → Bool)) = {w : Fin T → Bool | f w = n} := by
        ext w; simp [t]
      have h := setIntegral_finset (μ := bernoulliBlockMeasure T p) t
        (IntegrableOn.of_finite t.finite_toSet) (f := fun _ ↦ (1 : ℝ))
      simp only [setIntegral_const, smul_eq_mul, mul_one, ht_coe] at h
      exact h.symm
    calc
      (∑ w ∈ s.filter (fun w ↦ f w = n),
          (bernoulliBlockMeasure T p).real {w} • (f w : ℝ))
        = ∑ w ∈ Finset.univ.filter (fun w ↦ f w = n),
            (bernoulliBlockMeasure T p).real {w} * (n : ℝ) := by
          rw [hfilt]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [(Finset.mem_filter.mp hw).2, smul_eq_mul]
      _ = (∑ w ∈ Finset.univ.filter (fun w ↦ f w = n),
            (bernoulliBlockMeasure T p).real {w}) * (n : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = ((1 - p) ^ n * p) * (n : ℝ) := by
          rw [hsum_dirac, hprob n hnT]
  rw [Finset.sum_congr rfl hbucket, singleBlockCondExp_mul_denom hT hp0 hp1]

/-- Unnormalized conditional expectation `∫_{Z(k)=1} X_k dP = (1 - q^T) (q/p - T q^T/(1 - q^T))`
(`\eqref{eqX}`). -/
theorem integral_initialFailureRun_on_blockSuccess {T : ℕ} (hT : 1 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∫ w in {w : Fin T → Bool | blockSuccess w = true},
        (initialFailureRun w : ℝ) ∂(bernoulliBlockMeasure T p)) =
      (1 - (1 - p) ^ T) * singleBlockCondExp T p :=
  integral_on_blockSuccess_of_prob hT hp0 hp1 initialFailureRun
    initialFailureRun_lt_iff_blockSuccess (fun _ hn ↦ prob_initialFailureRun_eq hn hp0.le hp1)

/-- Unnormalized conditional expectation `∫_{Z(i)=1} W_i dP = (1 - q^T) (q/p - T q^T/(1 - q^T))`
(`\eqref{eq:exp_1}`). -/
theorem integral_trailingFailureRun_on_blockSuccess {T : ℕ} (hT : 1 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∫ w in {w : Fin T → Bool | blockSuccess w = true},
        (trailingFailureRun w : ℝ) ∂(bernoulliBlockMeasure T p)) =
      (1 - (1 - p) ^ T) * singleBlockCondExp T p :=
  integral_on_blockSuccess_of_prob hT hp0 hp1 trailingFailureRun
    trailingFailureRun_lt_iff_blockSuccess (fun _ hn ↦ prob_trailingFailureRun_eq hn hp0.le hp1)

end SingleBlockRuns

/-! ### Multi-block Peak Latency and PAoI (Definitions 2–3, Theorems 1–2) -/

section PeakLatencyAndPAoI

/-- 1-indexed block sequence extended by virtual all-success block `0` (`Õ_0 = 1`, `W_0 = 0`). -/
def extBlock {T k : ℕ} (ws : Fin k → (Fin T → Bool)) (m : ℕ) : Fin T → Bool :=
  if hm0 : m = 0 then (fun _ ↦ true)
  else if hm : m ≤ k then ws ⟨m - 1, by omega⟩
  else (fun _ ↦ false)

@[simp]
theorem extBlock_zero {T k : ℕ} (ws : Fin k → (Fin T → Bool)) :
    extBlock ws 0 = (fun _ ↦ true) := rfl

theorem extBlock_of_pos_le {T k m : ℕ} (hm0 : 0 < m) (hmk : m ≤ k)
    (ws : Fin k → (Fin T → Bool)) :
    extBlock ws m = ws ⟨m - 1, by omega⟩ := by
  simp [extBlock, hm0.ne', hmk]

/-- Index `m ∈ {0, ..., k - 1}` of the most recent block prior to block `k` containing at least
one successful transmission, with virtual block `0` (`Õ_0 = 1`) as sentinel. -/
def lastSuccessBlock {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) : ℕ :=
  ((Finset.range k).filter (fun m ↦ m = 0 ∨ blockSuccess (extBlock ws m) = true)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩⟩

/-- Defining equation for `lastSuccessBlock`. -/
theorem lastSuccessBlock_def {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) :
    lastSuccessBlock hk ws =
      ((Finset.range k).filter (fun m ↦ m = 0 ∨ blockSuccess (extBlock ws m) = true)).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩⟩ := rfl

theorem lastSuccessBlock_lt {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) :
    lastSuccessBlock hk ws < k :=
  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- Number `κ ∈ {1, ..., k}` of blocks elapsed since the most recent successful block prior to
block `k`. -/
def blocksSinceLastSuccess {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) : ℕ :=
  k - lastSuccessBlock hk ws

/-- Defining equation for `blocksSinceLastSuccess`. -/
theorem blocksSinceLastSuccess_def {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) :
    blocksSinceLastSuccess hk ws = k - lastSuccessBlock hk ws := rfl

theorem one_le_blocksSinceLastSuccess {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) :
    1 ≤ blocksSinceLastSuccess hk ws := by
  have := lastSuccessBlock_lt hk ws
  rw [blocksSinceLastSuccess_def]
  omega

theorem blocksSinceLastSuccess_le {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) :
    blocksSinceLastSuccess hk ws ≤ k := by
  rw [blocksSinceLastSuccess_def]
  omega

private lemma lastSuccessBlock_eq_zero_iff {T k : ℕ} (hk : 1 ≤ k)
    (ws : Fin k → (Fin T → Bool)) :
    lastSuccessBlock hk ws = 0 ↔ ∀ j : Fin k, j.1 < k - 1 → blockSuccess (ws j) = false := by
  rw [lastSuccessBlock_def]
  set S := (Finset.range k).filter (fun m ↦ m = 0 ∨ blockSuccess (extBlock ws m) = true)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  constructor
  · intro hmax j hj
    rw [← Bool.not_eq_true]
    intro htrue
    have hmem : j.1 + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr ?_⟩
      rw [extBlock_of_pos_le (by omega) (by omega)]
      simpa using htrue
    have hle : j.1 + 1 ≤ 0 := hmax ▸ Finset.le_max' S (j.1 + 1) hmem
    omega
  · intro hall
    apply le_antisymm _ (Finset.le_max' S 0 h0)
    refine Finset.max'_le S _ _ fun m hm ↦ ?_
    rcases Finset.mem_filter.mp hm with ⟨hm_lt, rfl | hsucc⟩
    · exact le_rfl
    · have hm_lt' : m < k := Finset.mem_range.mp hm_lt
      by_contra hne
      have hm_pos : 0 < m := by omega
      have hmk : m ≤ k := by omega
      rw [extBlock_of_pos_le hm_pos hmk] at hsucc
      have := hall ⟨m - 1, by omega⟩ (by dsimp only; omega)
      rw [this] at hsucc; cases hsucc

private lemma lastSuccessBlock_eq_pos_iff {T k m : ℕ} (hk : 1 ≤ k) (hm0 : 0 < m) (hmk : m < k)
    (ws : Fin k → (Fin T → Bool)) :
    lastSuccessBlock hk ws = m ↔
      blockSuccess (ws ⟨m - 1, by omega⟩) = true ∧
        ∀ j : Fin k, m ≤ j.1 ∧ j.1 < k - 1 → blockSuccess (ws j) = false := by
  rw [lastSuccessBlock_def]
  set S := (Finset.range k).filter (fun r ↦ r = 0 ∨ blockSuccess (extBlock ws r) = true)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  constructor
  · intro hmax
    have hm_mem : m ∈ S := hmax ▸ Finset.max'_mem S ⟨0, h0⟩
    rcases Finset.mem_filter.mp hm_mem with ⟨_, hzero | hsucc⟩
    · omega
    · rw [extBlock_of_pos_le hm0 (by omega)] at hsucc
      refine ⟨hsucc, fun j hj ↦ ?_⟩
      rw [← Bool.not_eq_true]
      intro htrue
      have hj_mem : j.1 + 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr ?_⟩
        rw [extBlock_of_pos_le (by omega) (by omega)]
        simpa using htrue
      have hle : j.1 + 1 ≤ m := hmax ▸ Finset.le_max' S (j.1 + 1) hj_mem
      omega
  · rintro ⟨hsucc, hall⟩
    have hm_mem : m ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk, Or.inr ?_⟩
      rw [extBlock_of_pos_le hm0 (by omega)]; exact hsucc
    apply le_antisymm _ (Finset.le_max' S m hm_mem)
    refine Finset.max'_le S _ _ fun r hr ↦ ?_
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, rfl | hr_succ⟩
    · omega
    · have hr_lt' : r < k := Finset.mem_range.mp hr_lt
      by_contra hgt
      have hr0 : 0 < r := by omega
      rw [extBlock_of_pos_le hr0 (by omega)] at hr_succ
      have := hall ⟨r - 1, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [this] at hr_succ; cases hr_succ

/-- Peak latency `ℒ^P_{κ, k} = T (κ - 1) + W_{k - κ} + X_k + 1` of the first successfully received
control input in block `k` (Definition 2). -/
def peakLatencyFirstInput {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) : ℕ :=
  let κ := blocksSinceLastSuccess hk ws
  T * (κ - 1) + trailingFailureRun (extBlock ws (k - κ)) +
    initialFailureRun (ws ⟨k - 1, by omega⟩) + 1

/-- Defining equation for `peakLatencyFirstInput`. -/
theorem peakLatencyFirstInput_def {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) :
    peakLatencyFirstInput hk ws =
      T * (blocksSinceLastSuccess hk ws - 1) +
        trailingFailureRun (extBlock ws (k - blocksSinceLastSuccess hk ws)) +
        initialFailureRun (ws ⟨k - 1, by omega⟩) + 1 := rfl

/-- Peak age of information `Δ^P_ι = t - t_{ι - 1}` associated with a control input successfully
received at slot `t`, where `t_prev_gen` is the generation time of the most recently received
successful packet prior to the current reception (Definition 3, `main.tex` lines 326–334). -/
def paoiAtReception (t t_prev_gen : ℕ) : ℕ :=
  t - t_prev_gen

/-- Defining equation for `paoiAtReception`. -/
theorem paoiAtReception_def (t t_prev_gen : ℕ) :
    paoiAtReception t t_prev_gen = t - t_prev_gen := rfl

/-- Peak age of information `Δ^P_{κ, k} = κ T + X_k + 1` of the first successfully received
control input in block `k` (Definition 4). -/
def paoiFirstInput {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) : ℕ :=
  blocksSinceLastSuccess hk ws * T + initialFailureRun (ws ⟨k - 1, by omega⟩) + 1

/-- Defining equation for `paoiFirstInput`. -/
theorem paoiFirstInput_def {T k : ℕ} (hk : 1 ≤ k) (ws : Fin k → (Fin T → Bool)) :
    paoiFirstInput hk ws =
      blocksSinceLastSuccess hk ws * T + initialFailureRun (ws ⟨k - 1, by omega⟩) + 1 := rfl

/-- Specialization of Definition 3 (`paoiAtReception`) to the first successfully received input
in block `k`, when the prior received input was generated at `(k - κ) * T`. -/
theorem paoiAtReception_eq_paoiFirstInput {T k : ℕ} (hk : 1 ≤ k)
    (ws : Fin k → (Fin T → Bool)) :
    paoiAtReception (k * T + initialFailureRun (ws ⟨k - 1, by omega⟩) + 1)
      ((k - blocksSinceLastSuccess hk ws) * T) =
      paoiFirstInput hk ws := by
  have hmul : blocksSinceLastSuccess hk ws * T ≤ k * T :=
    Nat.mul_le_mul_right T (blocksSinceLastSuccess_le hk ws)
  rw [paoiAtReception_def, paoiFirstInput_def, Nat.sub_mul]
  omega

/-- Product probability measure on `k` independent Bernoulli blocks of length `T` with per-block
slot-success probabilities `p 1, ..., p k`. -/
def multiBlockMeasure (T k : ℕ) (p : ℕ → ℝ) : Measure (Fin k → (Fin T → Bool)) :=
  Measure.pi fun j : Fin k ↦ bernoulliBlockMeasure T (p (j.1 + 1))

/-- Defining equation for `multiBlockMeasure`. -/
theorem multiBlockMeasure_def (T k : ℕ) (p : ℕ → ℝ) :
    multiBlockMeasure T k p =
      Measure.pi fun j : Fin k ↦ bernoulliBlockMeasure T (p (j.1 + 1)) := rfl

/-- Closed-form expected peak latency `Θ^{pl}_k` for the first input in block `k` given `Z(k) = 1`
(Theorem 2, `\eqref{Theorem1}`). -/
def expectedPeakLatency (T k : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ κ ∈ Finset.Icc 1 k,
    (1 - (1 - p (k - κ)) ^ T) *
      (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
      ((1 - p (k - κ)) / p (k - κ) + (T : ℝ) * (κ : ℝ))) -
  (T : ℝ) * (∑ κ ∈ Finset.Icc 1 k,
    ∏ i ∈ Finset.Icc (k - κ) (k - 1), (1 - p i) ^ T) -
  (T : ℝ) + singleBlockCondExp T (p k) + 1

/-- Defining equation for `expectedPeakLatency`. -/
theorem expectedPeakLatency_def (T k : ℕ) (p : ℕ → ℝ) :
    expectedPeakLatency T k p =
      (∑ κ ∈ Finset.Icc 1 k,
        (1 - (1 - p (k - κ)) ^ T) *
          (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          ((1 - p (k - κ)) / p (k - κ) + (T : ℝ) * (κ : ℝ))) -
      (T : ℝ) * (∑ κ ∈ Finset.Icc 1 k,
        ∏ i ∈ Finset.Icc (k - κ) (k - 1), (1 - p i) ^ T) -
      (T : ℝ) + singleBlockCondExp T (p k) + 1 := rfl

/-- Closed-form expected PAoI `Θ^{pa}_k` of the first control input in block `k` given `Z(k) = 1`
(Theorem 3, `\eqref{th2}`). -/
def expectedPAoI (T k : ℕ) (p : ℕ → ℝ) : ℝ :=
  (T : ℝ) * (∑ κ ∈ Finset.Icc 1 k,
    (κ : ℝ) * (1 - (1 - p (k - κ)) ^ T) *
      ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) +
  singleBlockCondExp T (p k) + 1

/-- Defining equation for `expectedPAoI`. -/
theorem expectedPAoI_def (T k : ℕ) (p : ℕ → ℝ) :
    expectedPAoI T k p =
      (T : ℝ) * (∑ κ ∈ Finset.Icc 1 k,
        (κ : ℝ) * (1 - (1 - p (k - κ)) ^ T) *
          ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) +
      singleBlockCondExp T (p k) + 1 := rfl

private lemma integral_cond_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s : Set Ω} (f : Ω → ℝ) :
    (∫ x, f x ∂(μ[|s])) = (∫ x in s, f x ∂μ) / μ.real s := by
  dsimp only [ProbabilityTheory.cond]
  rw [integral_smul_measure, ENNReal.toReal_inv, measureReal_def, smul_eq_mul, inv_mul_eq_div]

private lemma isProbabilityMeasure_multiBlockMeasure {T k : ℕ} {p : ℕ → ℝ}
    (hp : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1) :
    IsProbabilityMeasure (multiBlockMeasure T k p) := by
  have : ∀ j : Fin k, IsProbabilityMeasure (bernoulliBlockMeasure T (p (j.1 + 1))) := fun j ↦
    isProbabilityMeasure_bernoulliBlockMeasure
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
  dsimp only [multiBlockMeasure]; infer_instance

private lemma integral_multiBlockMeasure_coord_mul {T k : ℕ} {p : ℕ → ℝ}
    (hp : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1)
    (ind : Fin k → (Fin T → Bool) → ℝ)
    (a : Fin k) (g : (Fin T → Bool) → ℝ) :
    (∫ ws, g (ws a) * (∏ j : Fin k, ind j (ws j)) ∂(multiBlockMeasure T k p)) =
      (∫ w, g w * ind a w ∂(bernoulliBlockMeasure T (p (a.1 + 1)))) *
        ∏ j ∈ Finset.univ.erase a, ∫ w, ind j w ∂(bernoulliBlockMeasure T (p (j.1 + 1))) := by
  have : ∀ j : Fin k, SigmaFinite (bernoulliBlockMeasure T (p (j.1 + 1))) := fun j ↦ by
    have := isProbabilityMeasure_bernoulliBlockMeasure (T := T)
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
    infer_instance
  have hpoint :
      (fun ws : Fin k → (Fin T → Bool) ↦ g (ws a) * (∏ j : Fin k, ind j (ws j))) =
        fun ws ↦ ∏ j : Fin k, (if j = a then g (ws j) * ind j (ws j) else ind j (ws j)) := by
    ext ws
    calc
      g (ws a) * (∏ j : Fin k, ind j (ws j))
        = g (ws a) * (ind a (ws a) * ∏ j ∈ Finset.univ.erase a, ind j (ws j)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ind j (ws j)) (Finset.mem_univ a)]
      _ = (if a = a then g (ws a) * ind a (ws a) else ind a (ws a)) *
            ∏ j ∈ Finset.univ.erase a,
              (if j = a then g (ws j) * ind j (ws j) else ind j (ws j)) := by
            simp only [↓reduceIte, mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j ≠ a := (Finset.mem_erase.mp hj).1
            simp only [hne, ↓reduceIte]
      _ = ∏ j : Fin k, (if j = a then g (ws j) * ind j (ws j) else ind j (ws j)) :=
            Finset.mul_prod_erase Finset.univ
              (fun j ↦ if j = a then g (ws j) * ind j (ws j) else ind j (ws j))
              (Finset.mem_univ a)
  rw [hpoint, multiBlockMeasure_def,
    integral_fintype_prod_eq_prod (fun j w ↦ if j = a then g w * ind j w else ind j w)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hself' :
      (∫ w, (if a = a then g w * ind a w else ind a w)
        ∂(bernoulliBlockMeasure T (p (a.1 + 1)))) =
      ∫ w, g w * ind a w ∂(bernoulliBlockMeasure T (p (a.1 + 1))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [↓reduceIte]
  rw [hself']
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hne : j ≠ a := (Finset.mem_erase.mp hj).1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [hne, ↓reduceIte]

private lemma integral_bernoulliBlock_one {T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ _ : Fin T → Bool, (1 : ℝ) ∂(bernoulliBlockMeasure T q)) = 1 := by
  have := isProbabilityMeasure_bernoulliBlockMeasure (T := T) hq0 hq1
  simp

private lemma integral_bernoulliBlock_ind_bool {T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (b : Bool) :
    (∫ w : Fin T → Bool, (if blockSuccess w = b then (1 : ℝ) else 0)
      ∂(bernoulliBlockMeasure T q)) =
      (bernoulliBlockMeasure T q).real {w : Fin T → Bool | blockSuccess w = b} := by
  have := isProbabilityMeasure_bernoulliBlockMeasure (T := T) hq0 hq1
  have hset :
      (fun w : Fin T → Bool ↦ if blockSuccess w = b then (1 : ℝ) else 0) =
        ({w : Fin T → Bool | blockSuccess w = b}).indicator (fun _ ↦ 1) := by
    ext w; simp [Set.indicator]
  rw [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_bernoulliBlock_ind_true {T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ w : Fin T → Bool, (if blockSuccess w = true then (1 : ℝ) else 0)
      ∂(bernoulliBlockMeasure T q)) = 1 - (1 - q) ^ T := by
  rw [integral_bernoulliBlock_ind_bool hq0 hq1 true, prob_blockSuccess_true hq0 hq1]

private lemma integral_bernoulliBlock_ind_false {T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ w : Fin T → Bool, (if blockSuccess w = false then (1 : ℝ) else 0)
      ∂(bernoulliBlockMeasure T q)) = (1 - q) ^ T := by
  rw [integral_bernoulliBlock_ind_bool hq0 hq1 false, prob_blockSuccess_false hq0 hq1]

private lemma integral_bernoulliBlock_mul_ind {T : ℕ} {q : ℝ} (f : (Fin T → Bool) → ℕ) :
    (∫ w : Fin T → Bool, (f w : ℝ) * (if blockSuccess w = true then (1 : ℝ) else 0)
      ∂(bernoulliBlockMeasure T q)) =
      ∫ w in {w : Fin T → Bool | blockSuccess w = true}, (f w : ℝ)
        ∂(bernoulliBlockMeasure T q) := by
  have hset :
      (fun w : Fin T → Bool ↦ (f w : ℝ) * (if blockSuccess w = true then (1 : ℝ) else 0)) =
        ({w : Fin T → Bool | blockSuccess w = true}).indicator (fun w ↦ (f w : ℝ)) := by
    ext w; simp [Set.indicator]
  rw [hset, integral_indicator .of_discrete]

private lemma integral_bernoulliBlock_init_mul_ind {T : ℕ} (hT : 1 ≤ T) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∫ w : Fin T → Bool,
      (initialFailureRun w : ℝ) * (if blockSuccess w = true then (1 : ℝ) else 0)
      ∂(bernoulliBlockMeasure T q)) = (1 - (1 - q) ^ T) * singleBlockCondExp T q := by
  rw [integral_bernoulliBlock_mul_ind, integral_initialFailureRun_on_blockSuccess hT hq0 hq1]

private lemma integral_bernoulliBlock_trail_mul_ind {T : ℕ} (hT : 1 ≤ T) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∫ w : Fin T → Bool,
      (trailingFailureRun w : ℝ) * (if blockSuccess w = true then (1 : ℝ) else 0)
      ∂(bernoulliBlockMeasure T q)) = (1 - (1 - q) ^ T) * singleBlockCondExp T q := by
  rw [integral_bernoulliBlock_mul_ind, integral_trailingFailureRun_on_blockSuccess hT hq0 hq1]

private def kappaInd {T k : ℕ} (κ : ℕ) (j : Fin k) (w : Fin T → Bool) : ℝ :=
  if j.1 = k - 1 then (if blockSuccess w = true then 1 else 0)
  else if κ < k ∧ j.1 = k - κ - 1 then (if blockSuccess w = true then 1 else 0)
  else if k - κ ≤ j.1 ∧ j.1 < k - 1 then (if blockSuccess w = false then 1 else 0)
  else 1

private lemma prod_kappaInd_eq_indicator {T k κ : ℕ} (hk : 1 ≤ k) (hκ : κ ∈ Finset.Icc 1 k)
    (ws : Fin k → (Fin T → Bool)) :
    (∏ j : Fin k, kappaInd κ j (ws j)) =
      ({ws' : Fin k → (Fin T → Bool) |
        blocksSinceLastSuccess hk ws' = κ ∧ blockSuccess (ws' ⟨k - 1, by omega⟩) = true}).indicator
        (fun _ ↦ 1) ws := by
  rw [Finset.mem_Icc] at hκ
  have hlt_k : lastSuccessBlock hk ws < k := lastSuccessBlock_lt hk ws
  have hkap_eq : blocksSinceLastSuccess hk ws = κ ↔ lastSuccessBlock hk ws = k - κ := by
    rw [blocksSinceLastSuccess_def]; omega
  by_cases hmem : blocksSinceLastSuccess hk ws = κ ∧ blockSuccess (ws ⟨k - 1, by omega⟩) = true
  · have hmem' : ws ∈ {ws' : Fin k → (Fin T → Bool) |
        blocksSinceLastSuccess hk ws' = κ ∧ blockSuccess (ws' ⟨k - 1, by omega⟩) = true} := hmem
    rw [Set.indicator_of_mem hmem']
    rcases hmem with ⟨hkap, hlast⟩
    have hlsb : lastSuccessBlock hk ws = k - κ := hkap_eq.mp hkap
    refine Finset.prod_eq_one fun j _ ↦ ?_
    dsimp only [kappaInd]
    by_cases h1 : j.1 = k - 1
    · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext h1
      rw [hj_eq]; simp [hlast]
    · by_cases h2 : κ < k ∧ j.1 = k - κ - 1
      · have hpos : 0 < k - κ := by omega
        have hsucc := ((lastSuccessBlock_eq_pos_iff hk hpos (by omega) ws).mp hlsb).1
        have hj_eq : j = ⟨k - κ - 1, by omega⟩ := Fin.ext h2.2
        have h1' : (⟨k - κ - 1, by omega⟩ : Fin k).1 ≠ k - 1 := by dsimp only; omega
        have h2' : κ < k ∧ (⟨k - κ - 1, by omega⟩ : Fin k).1 = k - κ - 1 := ⟨h2.1, rfl⟩
        rw [hj_eq]
        simp [h1', h2', hsucc]
      · by_cases h3 : k - κ ≤ j.1 ∧ j.1 < k - 1
        · by_cases hκk : κ = k
          · have hlsb0 : lastSuccessBlock hk ws = 0 := by omega
            have hfalse := (lastSuccessBlock_eq_zero_iff hk ws).mp hlsb0 j h3.2
            simp [h1, h2, h3, hfalse]
          · have hpos : 0 < k - κ := by omega
            have hfalse := ((lastSuccessBlock_eq_pos_iff hk hpos (by omega) ws).mp hlsb).2 j
              ⟨h3.1, h3.2⟩
            simp [h1, h2, h3, hfalse]
        · simp only [h1, h2, h3, ↓reduceIte]
  · have hmem' : ws ∉ {ws' : Fin k → (Fin T → Bool) |
        blocksSinceLastSuccess hk ws' = κ ∧ blockSuccess (ws' ⟨k - 1, by omega⟩) = true} := hmem
    rw [Set.indicator_of_notMem hmem']
    rw [Finset.prod_eq_zero_iff]
    by_cases hlast : blockSuccess (ws ⟨k - 1, by omega⟩) = true
    · have hkap_ne : blocksSinceLastSuccess hk ws ≠ κ := fun h ↦ hmem ⟨h, hlast⟩
      have hlsb_ne : lastSuccessBlock hk ws ≠ k - κ := fun h ↦ hkap_ne (hkap_eq.mpr h)
      by_cases hκk : κ = k
      · have hlsb0 : lastSuccessBlock hk ws ≠ 0 := by omega
        rw [ne_eq, lastSuccessBlock_eq_zero_iff] at hlsb0
        push Not at hlsb0
        rcases hlsb0 with ⟨j, hj_lt, hj_nt⟩
        refine ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [kappaInd]
        have h1 : j.1 ≠ k - 1 := by omega
        have h2 : ¬(κ < k ∧ j.1 = k - κ - 1) := by omega
        have h3 : k - κ ≤ j.1 ∧ j.1 < k - 1 := ⟨by omega, hj_lt⟩
        simp [h1, h2, h3, hj_nt]
      · have hpos : 0 < k - κ := by omega
        rw [ne_eq, lastSuccessBlock_eq_pos_iff hk hpos (by omega)] at hlsb_ne
        push Not at hlsb_ne
        by_cases hmid : blockSuccess (ws ⟨k - κ - 1, by omega⟩) = true
        · rcases hlsb_ne hmid with ⟨j, hj_rng, hj_nt⟩
          refine ⟨j, Finset.mem_univ j, ?_⟩
          dsimp only [kappaInd]
          have h1 : j.1 ≠ k - 1 := by omega
          have h2 : ¬(κ < k ∧ j.1 = k - κ - 1) := by omega
          simp [h1, h2, hj_rng, hj_nt]
        · refine ⟨⟨k - κ - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [kappaInd]
          have h1 : k - κ - 1 ≠ k - 1 := by omega
          have h2 : κ < k ∧ k - κ - 1 = k - κ - 1 := ⟨by omega, rfl⟩
          simp [h1, h2, hmid]
    · refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [kappaInd]
      simp [hlast]

private lemma prod_kappaInd_weights {T k κ : ℕ} (hk : 1 ≤ k) (hκ : κ ∈ Finset.Icc 1 k)
    {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1) :
    (∏ j : Fin k, ∫ w, kappaInd κ j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) =
      (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
        (1 - (1 - p k) ^ T) := by
  rw [Finset.mem_Icc] at hκ
  let a_last : Fin k := ⟨k - 1, by omega⟩
  by_cases hT0 : T = 0
  · subst hT0
    have hzero : (∫ w : Fin 0 → Bool, kappaInd κ a_last w
        ∂(bernoulliBlockMeasure 0 (p (a_last.1 + 1)))) = 0 := by
      have hfun : kappaInd κ a_last = fun _ : Fin 0 → Bool ↦ (0 : ℝ) := by
        ext w; simp [kappaInd, a_last, blockSuccess]
      rw [hfun, integral_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ a_last) hzero]
    simp
  have hlast_mem : a_last ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ hlast_mem]
  have hlast_val :
      (∫ w, kappaInd κ a_last w ∂(bernoulliBlockMeasure T (p (a_last.1 + 1)))) =
        1 - (1 - p k) ^ T := by
    have hk_eq : a_last.1 + 1 = k := by dsimp [a_last]; omega
    rw [hk_eq]
    have hfun : kappaInd κ a_last =
        fun w : Fin T → Bool ↦ if blockSuccess w = true then (1 : ℝ) else 0 := by
      ext w; simp [kappaInd, a_last]
    rw [hfun, integral_bernoulliBlock_ind_true (hp k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).1
      (hp k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).2]
  rw [hlast_val, mul_comm (1 - (1 - p k) ^ T)]
  congr 1
  by_cases hκk : κ = k
  · subst κ
    simp only [Nat.sub_self, hp0, sub_self, zero_pow hT0, sub_zero, one_mul]
    have hprod_eq :
        (∏ j ∈ Finset.univ.erase a_last,
          ∫ w, kappaInd k j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) =
        ∏ i ∈ Finset.Icc 1 (k - 1), (1 - p i) ^ T := by
      refine Finset.prod_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hne : j ≠ a_last := (Finset.mem_erase.mp hj).1
        have hj_lt : j.1 < k - 1 := by
          have := j.2; have : j.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h); omega
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have hval : i - 1 = k - 1 := congrArg (fun z : Fin k ↦ z.1) h; omega,
          Finset.mem_univ _⟩, by dsimp only; omega⟩
      · intro j hj
        have hne : j ≠ a_last := (Finset.mem_erase.mp hj).1
        have hj_lt : j.1 < k - 1 := by
          have := j.2; have : j.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h); omega
        have hfun : kappaInd k j =
            fun w : Fin T → Bool ↦ if blockSuccess w = false then (1 : ℝ) else 0 := by
          ext w; dsimp only [kappaInd]
          have h1 : j.1 ≠ k - 1 := by omega
          have h3 : 0 ≤ j.1 ∧ j.1 < k - 1 := ⟨Nat.zero_le _, hj_lt⟩
          simp [h1, h3]
        rw [hfun, integral_bernoulliBlock_ind_false
          (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
          (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
    simpa using hprod_eq
  · have hκ_lt : κ < k := by omega
    let a_mid : Fin k := ⟨k - κ - 1, by omega⟩
    have hmid_mem : a_mid ∈ Finset.univ.erase a_last :=
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have hval : k - κ - 1 = k - 1 := congrArg (fun z : Fin k ↦ z.1) h; omega,
        Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmid_mem]
    have hmid_val :
        (∫ w, kappaInd κ a_mid w ∂(bernoulliBlockMeasure T (p (a_mid.1 + 1)))) =
          1 - (1 - p (k - κ)) ^ T := by
      have hidx : a_mid.1 + 1 = k - κ := by dsimp [a_mid]; omega
      rw [hidx]
      have hfun : kappaInd κ a_mid =
          fun w : Fin T → Bool ↦ if blockSuccess w = true then (1 : ℝ) else 0 := by
        ext w; dsimp only [kappaInd, a_mid]
        have h1 : k - κ - 1 ≠ k - 1 := by omega
        have h2 : κ < k ∧ k - κ - 1 = k - κ - 1 := ⟨hκ_lt, rfl⟩
        simp [h1, h2]
      rw [hfun, integral_bernoulliBlock_ind_true
        (hp (k - κ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
        (hp (k - κ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
    rw [hmid_val]
    congr 1
    let S_tail := (Finset.univ.erase a_last).erase a_mid
    have hsplit :
        (∏ j ∈ S_tail, ∫ w, kappaInd κ j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) =
          (∏ j ∈ S_tail.filter (fun j : Fin k ↦ k - κ ≤ j.1),
            ∫ w, kappaInd κ j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) *
          (∏ j ∈ S_tail.filter (fun j : Fin k ↦ ¬(k - κ ≤ j.1)),
            ∫ w, kappaInd κ j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) :=
      (Finset.prod_filter_mul_prod_filter_not S_tail (fun j : Fin k ↦ k - κ ≤ j.1) _).symm
    rw [hsplit]
    have hhead_one :
        (∏ j ∈ S_tail.filter (fun j : Fin k ↦ ¬(k - κ ≤ j.1)),
          ∫ w, kappaInd κ j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_lt : j.1 < k - κ := lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hne_mid : j ≠ a_mid := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
      have hfun : kappaInd κ j = fun _ : Fin T → Bool ↦ (1 : ℝ) := by
        ext w; dsimp only [kappaInd]
        have h1 : j.1 ≠ k - 1 := by omega
        have h2 : ¬(κ < k ∧ j.1 = k - κ - 1) := fun h ↦ hne_mid (Fin.ext h.2)
        have h3 : ¬(k - κ ≤ j.1 ∧ j.1 < k - 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      rw [hfun, integral_bernoulliBlock_one
        (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
        (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
    rw [hhead_one, mul_one]
    refine Finset.prod_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjS, hj_ge⟩
      have hne1 : j ≠ a_last := (Finset.mem_erase.mp (Finset.mem_erase.mp hjS).2).1
      have hj_lt : j.1 < k - 1 := by
        have := j.2; have : j.1 ≠ k - 1 := fun h ↦ hne1 (Fin.ext h); omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩,
        by dsimp only; omega⟩
      refine Finset.mem_erase.mpr ⟨fun h ↦ by
        have hval : i - 1 = k - κ - 1 := congrArg (fun z : Fin k ↦ z.1) h; omega, ?_⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ by
        have hval : i - 1 = k - 1 := congrArg (fun z : Fin k ↦ z.1) h; omega, Finset.mem_univ _⟩
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjS, hj_ge⟩
      have hne1 : j ≠ a_last := (Finset.mem_erase.mp (Finset.mem_erase.mp hjS).2).1
      have hj_lt : j.1 < k - 1 := by
        have := j.2; have : j.1 ≠ k - 1 := fun h ↦ hne1 (Fin.ext h); omega
      have hfun : kappaInd κ j =
          fun w : Fin T → Bool ↦ if blockSuccess w = false then (1 : ℝ) else 0 := by
        ext w; dsimp only [kappaInd]
        have h1 : j.1 ≠ k - 1 := by omega
        have h2 : ¬(κ < k ∧ j.1 = k - κ - 1) := by omega
        have h3 : k - κ ≤ j.1 ∧ j.1 < k - 1 := ⟨hj_ge, hj_lt⟩
        simp [h1, h2, h3]
      rw [hfun, integral_bernoulliBlock_ind_false
        (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
        (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]

private lemma prob_multiBlockMeasure_last_true {T k : ℕ} (hk : 1 ≤ k) {p : ℕ → ℝ}
    (hp : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1) :
    (multiBlockMeasure T k p).real {ws : Fin k → (Fin T → Bool) |
      blockSuccess (ws ⟨k - 1, by omega⟩) = true} = 1 - (1 - p k) ^ T := by
  have := isProbabilityMeasure_multiBlockMeasure (T := T) hp
  let a : Fin k := ⟨k - 1, by omega⟩
  have hset :
      ({ws : Fin k → (Fin T → Bool) | blockSuccess (ws a) = true}).indicator (fun _ ↦ (1 : ℝ)) =
        fun ws ↦ (if blockSuccess (ws a) = true then (1 : ℝ) else 0) *
          ∏ j : Fin k, (fun _ _ ↦ (1 : ℝ)) j (ws j) := by
    ext ws; simp [Set.indicator]
  have hind :
      (multiBlockMeasure T k p).real {ws : Fin k → (Fin T → Bool) | blockSuccess (ws a) = true} =
        ∫ ws, ({ws : Fin k → (Fin T → Bool) | blockSuccess (ws a) = true}).indicator
          (fun _ ↦ (1 : ℝ)) ws ∂(multiBlockMeasure T k p) := by
    rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind, hset,
    integral_multiBlockMeasure_coord_mul hp (fun _ _ ↦ 1) a
      (fun w ↦ if blockSuccess w = true then 1 else 0)]
  have ha1 : a.1 + 1 = k := by dsimp [a]; omega
  simp only [mul_one]
  rw [ha1, integral_bernoulliBlock_ind_true (hp k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).1
    (hp k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).2]
  have hone :
      (∏ j ∈ Finset.univ.erase a, ∫ _ : Fin T → Bool, (1 : ℝ)
        ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) = 1 :=
    Finset.prod_eq_one fun j _ ↦ integral_bernoulliBlock_one
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
  rw [hone, mul_one]

private lemma setIntegral_multiBlock_fiberwise {T k : ℕ} (hk : 1 ≤ k) {p : ℕ → ℝ}
    (hp : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1)
    (f : (Fin k → (Fin T → Bool)) → ℝ) :
    (∫ ws in {ws : Fin k → (Fin T → Bool) | blockSuccess (ws ⟨k - 1, by omega⟩) = true},
        f ws ∂(multiBlockMeasure T k p)) =
      ∑ κ ∈ Finset.Icc 1 k,
        ∫ ws, f ws * (∏ j : Fin k, kappaInd κ j (ws j)) ∂(multiBlockMeasure T k p) := by
  have := isProbabilityMeasure_multiBlockMeasure (T := T) hp
  let E : ℕ → Set (Fin k → (Fin T → Bool)) := fun κ ↦
    {ws | blocksSinceLastSuccess hk ws = κ ∧ blockSuccess (ws ⟨k - 1, by omega⟩) = true}
  have hunion :
      ({ws : Fin k → (Fin T → Bool) | blockSuccess (ws ⟨k - 1, by omega⟩) = true}) =
        ⋃ κ ∈ Finset.Icc 1 k, E κ := by
    ext ws
    simp only [mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · intro h
      exact ⟨blocksSinceLastSuccess hk ws,
        Finset.mem_Icc.mpr ⟨one_le_blocksSinceLastSuccess hk ws, blocksSinceLastSuccess_le hk ws⟩,
        rfl, h⟩
    · rintro ⟨_, _, _, h⟩; exact h
  have hdisj : Set.Pairwise (↑(Finset.Icc 1 k)) (Function.onFun Disjoint E) := by
    intro κ₁ _ κ₂ _ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro ws h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [hunion, integral_biUnion_finset (Finset.Icc 1 k) (fun _ _ ↦ .of_discrete) hdisj
    (fun _ _ ↦ IntegrableOn.of_finite (Set.toFinite _))]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  rw [← integral_indicator .of_discrete]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ws ↦ ?_)
  dsimp only
  rw [prod_kappaInd_eq_indicator hk hκ ws]
  by_cases hmem :
      blocksSinceLastSuccess hk ws = κ ∧ blockSuccess (ws ⟨k - 1, by omega⟩) = true
  · have hmem' : ws ∈ {ws' : Fin k → (Fin T → Bool) |
        blocksSinceLastSuccess hk ws' = κ ∧ blockSuccess (ws' ⟨k - 1, by omega⟩) = true} := hmem
    have hmemE : ws ∈ E κ := hmem
    simp [Set.indicator_of_mem hmem', Set.indicator_of_mem hmemE]
  · have hmem' : ws ∉ {ws' : Fin k → (Fin T → Bool) |
        blocksSinceLastSuccess hk ws' = κ ∧ blockSuccess (ws' ⟨k - 1, by omega⟩) = true} := hmem
    have hmemE : ws ∉ E κ := hmem
    simp [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmemE]

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ κ ∈ Finset.Icc 1 k, (f κ - f (κ + 1))) = f 1 - f (k + 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hi : i = m + 1
          · exact Or.inl hi
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by omega, le_rfl⟩
          · exact ⟨h1, by omega⟩
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc_succ, Finset.sum_insert hnot, ih hm1]
      ring

private lemma icc_sub_eq_insert {k κ : ℕ} (hκ1 : 1 ≤ κ) (hκk : κ ≤ k) :
    Finset.Icc (k - κ) (k - 1) = insert (k - κ) (Finset.Icc (k - κ + 1) (k - 1)) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hi : i = k - κ
    · exact Or.inl hi
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, h2⟩

private lemma telescoping_block_weights {T k : ℕ} (hk : 1 ≤ k) {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hT : 1 ≤ T) :
    (∑ κ ∈ Finset.Icc 1 k,
      (1 - (1 - p (k - κ)) ^ T) * ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) = 1 := by
  let A : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.Icc (k + 1 - m) (k - 1), (1 - p i) ^ T
  have hterm : ∀ κ ∈ Finset.Icc 1 k,
      (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) =
        A κ - A (κ + 1) := by
    intro κ hκ
    rcases Finset.mem_Icc.mp hκ with ⟨hκ1, hκk⟩
    dsimp only [A]
    have h1 : k + 1 - κ = k - κ + 1 := by omega
    have h2 : k + 1 - (κ + 1) = k - κ := by omega
    rw [h1, h2]
    have hnotmem : k - κ ∉ Finset.Icc (k - κ + 1) (k - 1) := by
      simp only [Finset.mem_Icc, not_and]; intro h; omega
    rw [icc_sub_eq_insert hκ1 hκk, Finset.prod_insert hnotmem]
    ring
  rw [Finset.sum_congr rfl hterm, sum_Icc_sub_succ A hk]
  have hA1 : A 1 = 1 := by
    dsimp only [A]
    have hemp : Finset.Icc (k + 1 - 1) (k - 1) = ∅ := by
      ext i
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2; omega
    rw [hemp, Finset.prod_empty]
  have hAk : A (k + 1) = 0 := by
    dsimp only [A]
    have h0mem : 0 ∈ Finset.Icc (k + 1 - (k + 1)) (k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine Finset.prod_eq_zero h0mem ?_
    rw [hp0, sub_self, zero_pow (by omega)]
  rw [hA1, hAk, sub_zero]

private lemma integral_kappaInd_prod {T k κ : ℕ} (hk : 1 ≤ k) (hκ : κ ∈ Finset.Icc 1 k)
    {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1) :
    (∫ ws, (∏ j : Fin k, kappaInd κ j (ws j)) ∂(multiBlockMeasure T k p)) =
      (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
        (1 - (1 - p k) ^ T) := by
  have : ∀ j : Fin k, SigmaFinite (bernoulliBlockMeasure T (p (j.1 + 1))) := fun j ↦ by
    have := isProbabilityMeasure_bernoulliBlockMeasure (T := T)
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      (hp (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
    infer_instance
  rw [multiBlockMeasure_def, integral_fintype_prod_eq_prod (kappaInd κ)]
  exact prod_kappaInd_weights (T := T) hk hκ hp0 hp

private lemma integral_init_mul_kappaInd_prod {T k κ : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k)
    (hκ : κ ∈ Finset.Icc 1 k) {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ i ∈ Finset.Icc 1 k, 0 < p i ∧ p i ≤ 1) :
    (∫ ws, (initialFailureRun (ws ⟨k - 1, by omega⟩) : ℝ) *
      (∏ j : Fin k, kappaInd κ j (ws j)) ∂(multiBlockMeasure T k p)) =
      (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
        ((1 - (1 - p k) ^ T) * singleBlockCondExp T (p k)) := by
  have hp_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1 := fun i hi ↦
    ⟨(hp i hi).1.le, (hp i hi).2⟩
  have hpk := hp k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hq_lt : (1 - p k) ^ T < 1 := pow_lt_one₀ (sub_nonneg.mpr hpk.2) (by linarith) (by omega)
  have hden_ne : 1 - (1 - p k) ^ T ≠ 0 := by linarith
  let a_last : Fin k := ⟨k - 1, by omega⟩
  change (∫ ws, (initialFailureRun (ws a_last) : ℝ) *
    (∏ j : Fin k, kappaInd κ j (ws j)) ∂(multiBlockMeasure T k p)) = _
  rw [integral_multiBlockMeasure_coord_mul hp_nonneg (kappaInd κ) a_last
    (fun w ↦ (initialFailureRun w : ℝ))]
  have ha1 : a_last.1 + 1 = k := by dsimp [a_last]; omega
  have hcoord :
      (∫ w, (initialFailureRun w : ℝ) * kappaInd κ a_last w
        ∂(bernoulliBlockMeasure T (p (a_last.1 + 1)))) =
      (1 - (1 - p k) ^ T) * singleBlockCondExp T (p k) := by
    rw [ha1]
    have hfun : kappaInd κ a_last =
        fun w : Fin T → Bool ↦ if blockSuccess w = true then (1 : ℝ) else 0 := by
      ext w; simp [kappaInd, a_last]
    rw [hfun, integral_bernoulliBlock_init_mul_ind hT hpk.1 hpk.2]
  have herase :
      (∏ j ∈ Finset.univ.erase a_last,
        ∫ w, kappaInd κ j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) =
      (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) := by
    have hw := prod_kappaInd_weights (T := T) hk hκ hp0 hp_nonneg
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a_last)] at hw
    have hlast_eq :
        (∫ w, kappaInd κ a_last w ∂(bernoulliBlockMeasure T (p (a_last.1 + 1)))) =
          1 - (1 - p k) ^ T := by
      rw [ha1]
      have hfun : kappaInd κ a_last =
          fun w : Fin T → Bool ↦ if blockSuccess w = true then (1 : ℝ) else 0 := by
        ext w; simp [kappaInd, a_last]
      rw [hfun, integral_bernoulliBlock_ind_true hpk.1.le hpk.2]
    rw [hlast_eq, mul_comm (1 - (1 - p k) ^ T)] at hw
    exact mul_right_cancel₀ hden_ne hw
  rw [hcoord, herase]
  ring

/-- **Theorem 2** (`\label{Theo:1}`, `\eqref{Theorem1}`): Exact closed-form conditional expected
peak latency `𝔼[ℒ^P_{κ, k} | Z(k) = 1]` for the first successfully received control input in
block `k`, given slot-success probabilities `p 1, ..., p k ∈ (0, 1]` and virtual block `p 0 = 1`. -/
theorem condExp_peakLatencyFirstInput {T k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) {p : ℕ → ℝ}
    (hp0 : p 0 = 1) (hp : ∀ i ∈ Finset.Icc 1 k, 0 < p i ∧ p i ≤ 1) :
    (∫ ws, (peakLatencyFirstInput hk ws : ℝ)
      ∂(multiBlockMeasure T k p)[|{ws | blockSuccess (ws ⟨k - 1, by omega⟩) = true}]) =
      expectedPeakLatency T k p := by
  have hp_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1 := fun i hi ↦
    ⟨(hp i hi).1.le, (hp i hi).2⟩
  let S_succ : Set (Fin k → (Fin T → Bool)) := {ws | blockSuccess (ws ⟨k - 1, by omega⟩) = true}
  have hprob : (multiBlockMeasure T k p).real S_succ = 1 - (1 - p k) ^ T :=
    prob_multiBlockMeasure_last_true hk hp_nonneg
  have hpk := hp k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hq_lt : (1 - p k) ^ T < 1 := pow_lt_one₀ (sub_nonneg.mpr hpk.2) (by linarith) (by omega)
  have hden_pos : 0 < 1 - (1 - p k) ^ T := by linarith
  have hden_ne : 1 - (1 - p k) ^ T ≠ 0 := hden_pos.ne'
  rw [integral_cond_eq_div, hprob, setIntegral_multiBlock_fiberwise hk hp_nonneg]
  have hterm : ∀ κ ∈ Finset.Icc 1 k,
      (∫ ws, (peakLatencyFirstInput hk ws : ℝ) * (∏ j : Fin k, kappaInd κ j (ws j))
        ∂(multiBlockMeasure T k p)) =
      (1 - (1 - p k) ^ T) *
        ((1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          ((T : ℝ) * ((κ : ℝ) - 1) + singleBlockCondExp T (p (k - κ)) +
            singleBlockCondExp T (p k) + 1)) := by
    intro κ hκ
    have hκ_mem := hκ
    rw [Finset.mem_Icc] at hκ
    let a_last : Fin k := ⟨k - 1, by omega⟩
    have hsplit_fun :
        (fun ws : Fin k → (Fin T → Bool) ↦
          (peakLatencyFirstInput hk ws : ℝ) * (∏ j : Fin k, kappaInd κ j (ws j))) =
        fun ws ↦
          ((T : ℝ) * ((κ : ℝ) - 1) + 1) * (∏ j : Fin k, kappaInd κ j (ws j)) +
            (initialFailureRun (ws a_last) : ℝ) * (∏ j : Fin k, kappaInd κ j (ws j)) +
            (trailingFailureRun (extBlock ws (k - κ)) : ℝ) *
              (∏ j : Fin k, kappaInd κ j (ws j)) := by
      ext ws
      rw [prod_kappaInd_eq_indicator hk hκ_mem ws]
      by_cases hmem :
          blocksSinceLastSuccess hk ws = κ ∧ blockSuccess (ws ⟨k - 1, by omega⟩) = true
      · have hmem' : ws ∈ {ws' : Fin k → (Fin T → Bool) |
            blocksSinceLastSuccess hk ws' = κ ∧
              blockSuccess (ws' ⟨k - 1, by omega⟩) = true} := hmem
        rw [Set.indicator_of_mem hmem', mul_one]
        rw [peakLatencyFirstInput_def, hmem.1]
        have hcast : ((κ - 1 : ℕ) : ℝ) = (κ : ℝ) - 1 := by
          rw [Nat.cast_sub hκ.1]; norm_num
        push_cast
        rw [hcast]
        ring
      · have hmem' : ws ∉ {ws' : Fin k → (Fin T → Bool) |
            blocksSinceLastSuccess hk ws' = κ ∧
              blockSuccess (ws' ⟨k - 1, by omega⟩) = true} := hmem
        rw [Set.indicator_of_notMem hmem', mul_zero, mul_zero, mul_zero, mul_zero,
          add_zero, add_zero]
    have := isProbabilityMeasure_multiBlockMeasure (T := T) hp_nonneg
    rw [hsplit_fun,
      integral_add (f := fun ws ↦ _ + _) (g := fun ws ↦ _)
        Integrable.of_finite Integrable.of_finite,
      integral_add (f := fun ws ↦ _) (g := fun ws ↦ _)
        Integrable.of_finite Integrable.of_finite,
      integral_const_mul]
    have hI0 := integral_kappaInd_prod (T := T) hk hκ_mem hp0 hp_nonneg
    have hIX := integral_init_mul_kappaInd_prod hT hk hκ_mem hp0 hp
    have hIW :
        (∫ ws, (trailingFailureRun (extBlock ws (k - κ)) : ℝ) * (∏ j : Fin k, kappaInd κ j (ws j))
          ∂(multiBlockMeasure T k p)) =
        (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          (1 - (1 - p k) ^ T) * singleBlockCondExp T (p (k - κ)) := by
      by_cases hκk : κ = k
      · subst κ
        simp only [Nat.sub_self, hp0, singleBlockCondExp_one, mul_zero]
        have hzero :
            (fun ws : Fin k → (Fin T → Bool) ↦
              (trailingFailureRun (extBlock ws 0) : ℝ) * (∏ j : Fin k, kappaInd k j (ws j))) =
              fun _ ↦ 0 := by
          ext ws
          have h0 : trailingFailureRun (fun _ : Fin T ↦ (true : Bool)) = 0 := by
            rw [trailingFailureRun_def]
            obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
            rw [initialFailureRun_def, List.ofFn_succ, List.leadingRun_cons]
            simp
          rw [extBlock_zero, h0]
          simp
        rw [hzero]
        simp
      · have hpos : 0 < k - κ := by omega
        let a_prev : Fin k := ⟨k - κ - 1, by omega⟩
        have hrew :
            (fun ws : Fin k → (Fin T → Bool) ↦
              (trailingFailureRun (extBlock ws (k - κ)) : ℝ) *
                (∏ j : Fin k, kappaInd κ j (ws j))) =
            fun ws ↦ (trailingFailureRun (ws a_prev) : ℝ) *
              (∏ j : Fin k, kappaInd κ j (ws j)) := by
          ext ws
          rw [extBlock_of_pos_le hpos (by omega)]
        rw [hrew, integral_multiBlockMeasure_coord_mul hp_nonneg (kappaInd κ) a_prev
          (fun w ↦ (trailingFailureRun w : ℝ))]
        have hap1 : a_prev.1 + 1 = k - κ := by dsimp [a_prev]; omega
        have hp_prev := hp (k - κ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hq_prev_lt : (1 - p (k - κ)) ^ T < 1 :=
          pow_lt_one₀ (sub_nonneg.mpr hp_prev.2) (by linarith) (by omega)
        have hprev_ne : 1 - (1 - p (k - κ)) ^ T ≠ 0 := by linarith
        have hcoord :
            (∫ w, (trailingFailureRun w : ℝ) * kappaInd κ a_prev w
              ∂(bernoulliBlockMeasure T (p (a_prev.1 + 1)))) =
            (1 - (1 - p (k - κ)) ^ T) * singleBlockCondExp T (p (k - κ)) := by
          rw [hap1]
          have hfun : kappaInd κ a_prev =
              fun w : Fin T → Bool ↦ if blockSuccess w = true then (1 : ℝ) else 0 := by
            ext w; dsimp only [kappaInd, a_prev]
            have h1 : k - κ - 1 ≠ k - 1 := by omega
            have h2 : κ < k ∧ k - κ - 1 = k - κ - 1 := ⟨by omega, rfl⟩
            simp [h1, h2]
          rw [hfun, integral_bernoulliBlock_trail_mul_ind hT hp_prev.1 hp_prev.2]
        have herase :
            (∏ j ∈ Finset.univ.erase a_prev,
              ∫ w, kappaInd κ j w ∂(bernoulliBlockMeasure T (p (j.1 + 1)))) =
            (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) * (1 - (1 - p k) ^ T) := by
          have hw := prod_kappaInd_weights (T := T) hk hκ_mem hp0 hp_nonneg
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a_prev)] at hw
          have hprev_eq :
              (∫ w, kappaInd κ a_prev w ∂(bernoulliBlockMeasure T (p (a_prev.1 + 1)))) =
                1 - (1 - p (k - κ)) ^ T := by
            rw [hap1]
            have hfun : kappaInd κ a_prev =
                fun w : Fin T → Bool ↦ if blockSuccess w = true then (1 : ℝ) else 0 := by
              ext w; dsimp only [kappaInd, a_prev]
              have h1 : k - κ - 1 ≠ k - 1 := by omega
              have h2 : κ < k ∧ k - κ - 1 = k - κ - 1 := ⟨by omega, rfl⟩
              simp [h1, h2]
            rw [hfun, integral_bernoulliBlock_ind_true hp_prev.1.le hp_prev.2]
          rw [hprev_eq, mul_assoc] at hw
          exact mul_left_cancel₀ hprev_ne hw
        rw [hcoord, herase]
        ring
    rw [hI0, hIX, hIW]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_cancel_left₀ _ hden_ne]
  have htele := telescoping_block_weights hk hp0 hT
  have hrewrite :
      (∑ κ ∈ Finset.Icc 1 k,
        (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          ((T : ℝ) * ((κ : ℝ) - 1) + singleBlockCondExp T (p (k - κ)) +
            singleBlockCondExp T (p k) + 1)) =
      (∑ κ ∈ Finset.Icc 1 k,
        (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          ((1 - p (k - κ)) / p (k - κ) + (T : ℝ) * (κ : ℝ))) -
      (T : ℝ) * (∑ κ ∈ Finset.Icc 1 k,
        ∏ i ∈ Finset.Icc (k - κ) (k - 1), (1 - p i) ^ T) +
      (singleBlockCondExp T (p k) + 1 - (T : ℝ)) *
        (∑ κ ∈ Finset.Icc 1 k,
          (1 - (1 - p (k - κ)) ^ T) *
            ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rcases Finset.mem_Icc.mp hκ with ⟨hκ1, hκk⟩
    have hnot : k - κ ∉ Finset.Icc (k - κ + 1) (k - 1) := by
      simp only [Finset.mem_Icc, not_and]; intro h; omega
    rw [icc_sub_eq_insert hκ1 hκk, Finset.prod_insert hnot]
    have hcancel :
        (1 - (1 - p (k - κ)) ^ T) * singleBlockCondExp T (p (k - κ)) =
          (1 - (1 - p (k - κ)) ^ T) * ((1 - p (k - κ)) / p (k - κ)) -
            (T : ℝ) * (1 - p (k - κ)) ^ T := by
      by_cases hκk : κ = k
      · subst κ
        simp only [Nat.sub_self, hp0, sub_self, singleBlockCondExp_one, mul_zero, zero_div]
        rw [zero_pow (by omega)]
        ring
      · have hp_prev := hp (k - κ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hq_prev_lt : (1 - p (k - κ)) ^ T < 1 :=
          pow_lt_one₀ (sub_nonneg.mpr hp_prev.2) (by linarith) (by omega)
        have hprev_ne : 1 - (1 - p (k - κ)) ^ T ≠ 0 := by linarith
        rw [singleBlockCondExp_def, mul_sub, mul_div_cancel₀ _ hprev_ne]
    calc
      (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          ((T : ℝ) * ((κ : ℝ) - 1) + singleBlockCondExp T (p (k - κ)) +
            singleBlockCondExp T (p k) + 1)
        = ((1 - (1 - p (k - κ)) ^ T) * singleBlockCondExp T (p (k - κ))) *
            (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) +
          (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
            ((T : ℝ) * (κ : ℝ)) +
          (singleBlockCondExp T (p k) + 1 - (T : ℝ)) *
            ((1 - (1 - p (k - κ)) ^ T) *
              ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) := by ring
      _ = _ := by rw [hcancel]; ring
  rw [hrewrite, htele, expectedPeakLatency_def]
  ring

/-- **Theorem 3** (`\label{Theo:2}`, `\eqref{th2}`): Exact closed-form conditional expected PAoI
`𝔼[Δ^P_{κ, k} | Z(k) = 1]` of the first control input in block `k`, given slot-success
probabilities `p 1, ..., p k ∈ (0, 1]` and virtual block `p 0 = 1`. -/
theorem condExp_paoiFirstInput {T k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) {p : ℕ → ℝ}
    (hp0 : p 0 = 1) (hp : ∀ i ∈ Finset.Icc 1 k, 0 < p i ∧ p i ≤ 1) :
    (∫ ws, (paoiFirstInput hk ws : ℝ)
      ∂(multiBlockMeasure T k p)[|{ws | blockSuccess (ws ⟨k - 1, by omega⟩) = true}]) =
      expectedPAoI T k p := by
  have hp_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ p i ∧ p i ≤ 1 := fun i hi ↦
    ⟨(hp i hi).1.le, (hp i hi).2⟩
  let S_succ : Set (Fin k → (Fin T → Bool)) := {ws | blockSuccess (ws ⟨k - 1, by omega⟩) = true}
  have hprob : (multiBlockMeasure T k p).real S_succ = 1 - (1 - p k) ^ T :=
    prob_multiBlockMeasure_last_true hk hp_nonneg
  have hpk := hp k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hq_lt : (1 - p k) ^ T < 1 := pow_lt_one₀ (sub_nonneg.mpr hpk.2) (by linarith) (by omega)
  have hden_pos : 0 < 1 - (1 - p k) ^ T := by linarith
  have hden_ne : 1 - (1 - p k) ^ T ≠ 0 := hden_pos.ne'
  rw [integral_cond_eq_div, hprob, setIntegral_multiBlock_fiberwise hk hp_nonneg]
  have hterm : ∀ κ ∈ Finset.Icc 1 k,
      (∫ ws, (paoiFirstInput hk ws : ℝ) * (∏ j : Fin k, kappaInd κ j (ws j))
        ∂(multiBlockMeasure T k p)) =
      (1 - (1 - p k) ^ T) *
        ((1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          ((κ : ℝ) * (T : ℝ) + singleBlockCondExp T (p k) + 1)) := by
    intro κ hκ
    let a_last : Fin k := ⟨k - 1, by omega⟩
    have hsplit_fun :
        (fun ws : Fin k → (Fin T → Bool) ↦
          (paoiFirstInput hk ws : ℝ) * (∏ j : Fin k, kappaInd κ j (ws j))) =
        fun ws ↦
          ((κ : ℝ) * (T : ℝ) + 1) * (∏ j : Fin k, kappaInd κ j (ws j)) +
            (initialFailureRun (ws a_last) : ℝ) * (∏ j : Fin k, kappaInd κ j (ws j)) := by
      ext ws
      rw [prod_kappaInd_eq_indicator hk hκ ws]
      by_cases hmem :
          blocksSinceLastSuccess hk ws = κ ∧ blockSuccess (ws ⟨k - 1, by omega⟩) = true
      · rw [Set.indicator_of_mem hmem, mul_one, paoiFirstInput_def, hmem.1]
        push_cast; ring
      · rw [Set.indicator_of_notMem hmem, mul_zero, mul_zero, mul_zero, add_zero]
    have := isProbabilityMeasure_multiBlockMeasure (T := T) hp_nonneg
    rw [hsplit_fun,
      integral_add (f := fun ws ↦ _) (g := fun ws ↦ _)
        Integrable.of_finite Integrable.of_finite,
      integral_const_mul,
      integral_kappaInd_prod (T := T) hk hκ hp0 hp_nonneg,
      integral_init_mul_kappaInd_prod hT hk hκ hp0 hp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_cancel_left₀ _ hden_ne]
  have htele := telescoping_block_weights hk hp0 hT
  have hrewrite :
      (∑ κ ∈ Finset.Icc 1 k,
        (1 - (1 - p (k - κ)) ^ T) * (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) *
          ((κ : ℝ) * (T : ℝ) + singleBlockCondExp T (p k) + 1)) =
      (T : ℝ) * (∑ κ ∈ Finset.Icc 1 k,
        (κ : ℝ) * (1 - (1 - p (k - κ)) ^ T) *
          ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) +
      (singleBlockCondExp T (p k) + 1) *
        (∑ κ ∈ Finset.Icc 1 k,
          (1 - (1 - p (k - κ)) ^ T) *
            ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p i) ^ T) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    ring
  rw [hrewrite, htele, expectedPAoI_def]
  ring

end PeakLatencyAndPAoI

end Papers.arxiv_2605_28399
