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

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Notation
public import Papers.arxiv_2605_28399.ControlSystem
public import Papers.arxiv_2605_28399.RunLengthProbability
public import Papers.arxiv_2605_28399.StochasticGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peak Control Latency and Steady-State Limit

This module formalizes Definition 5, Theorem 4 (`\eqref{eq:inst}`, `\eqref{eq:CA_pmf_exact}`,
`\eqref{eq:E_CA_exact}`), the boundary correction at `τ = k`, and the Section IV steady-state peak
control latency limit `1 / χ(δ_C^* ϱ)` in Songita Das, Gourab Ghatak, Chen Quan, and Geethu
Joseph, *Information Age-Controllability Trade-offs in Communication-Constrained Networks*
(`arXiv:2605.28399v1`).

## Main declarations

- `Papers.arxiv_2605_28399.cumControlProbSeq`,
  `Papers.arxiv_2605_28399.instControlProb`,
  `Papers.arxiv_2605_28399.peakControlLatency`,
  `Papers.arxiv_2605_28399.controlChainMeasure`,
  `Papers.arxiv_2605_28399.repairedPeakControlJointProb`,
  `Papers.arxiv_2605_28399.prob_instControl_eq`,
  `Papers.arxiv_2605_28399.prob_peakControlLatency_cond`,
  `Papers.arxiv_2605_28399.condExp_peakControlLatency`: Definition 5,
  instantaneous controllability probability (`\eqref{eq:inst}`), and exact two-regime Markov-chain
  distribution and conditional expectation of peak control latency (Theorem 4).
- `Papers.arxiv_2605_28399.paperPeakControlPMF`,
  `Papers.arxiv_2605_28399.paperExpectedPeakControlLatency`,
  `Papers.arxiv_2605_28399.erratum_peakControlLatency_counterexample`: explicit two-block
  counterexample showing why `\eqref{eq:CA_pmf_exact}` and `\eqref{eq:E_CA_exact}` must retain the
  pre-controllability weight `(1 - P_{O_{k-1}}) π_k` at `τ = k`.
- `Papers.arxiv_2605_28399.tendsto_expectedPeakControlLatency_steadyState`: Section IV
  steady-state limit `lim_{k → ∞} 𝔼[Θ^{pcl}_k | Õ_k = 1] = 1 / χ(δ_C^* ϱ)`.

## Source correspondence

- `main.tex` (`arXiv:2605.28399v1`):
  - Section III, Definition 5 — `lastControllableBlock`,
    `peakControlLatency`.
  - Section III.B, Theorem 4 (`\label{thm:controllatency}`, `\eqref{eq:inst}`,
    `\eqref{eq:CA_pmf_exact}`, `\eqref{eq:E_CA_exact}`) & Appendix E —
    `instControlProb`, `repairedPeakControlJointProb`, `prob_instControl_eq`,
    `prob_peakControlLatency_cond`, `condExp_peakControlLatency`,
    `erratum_peakControlLatency_counterexample`.
  - Section IV (`main.tex` line 727) — `tendsto_expectedPeakControlLatency_steadyState`.

## Formalization Notes

In `\eqref{eq:CA_pmf_exact}` and `\eqref{eq:E_CA_exact}` (`main.tex` lines 509–548; Appendix E
line 1102), canceling `χ(δ_{C_k} ϱ_k)` across `τ ∈ {1, ..., k}` treats the `τ = k` boundary case
(`k - τ = 0`, where no block in `{1, ..., k - 1}` was controllable) as if blocks `1, ..., k` were
already in `Φ_C` rather than `Φ^-`. Retaining `(1 - P_{O_{k-1}}) π_k` at `τ = k` restores exact
normalization to `P_{\tilde{O}_k}` and matches the Markov chain; see
`erratum_peakControlLatency_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_28399

/-! ### Peak Control Latency and Steady-State Limit (Definition 5, Theorem 4, Section IV) -/

section PeakControlLatencyAndSteadyState

/-- Cumulative block controllability probability `P_{O_k}` defined recursively by `P_{O_0} = 0`
and `P_{O_k} = P_{O_{k-1}} + (1 - P_{O_{k-1}}) π_k` (`\eqref{eq:state}`). -/
def cumControlProbSeq (π : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cumControlProbSeq π k + (1 - cumControlProbSeq π k) * π (k + 1)

@[simp]
theorem cumControlProbSeq_zero (π : ℕ → ℝ) : cumControlProbSeq π 0 = 0 := rfl

theorem cumControlProbSeq_succ (π : ℕ → ℝ) (k : ℕ) :
    cumControlProbSeq π (k + 1) =
      cumControlProbSeq π k + (1 - cumControlProbSeq π k) * π (k + 1) := rfl

theorem one_sub_cumControlProbSeq (π : ℕ → ℝ) (k : ℕ) :
    1 - cumControlProbSeq π k = ∏ i ∈ Finset.Icc 1 k, (1 - π i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [cumControlProbSeq_succ, hIcc, Finset.prod_insert hnot, ← ih]
    ring

theorem cumControlProbSeq_eq_cumControlProb (π : ℕ → ℝ) (k : ℕ) :
    cumControlProbSeq π k = cumControlProb π k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cumControlProbSeq_succ, cumControlProb_succ, ih]

theorem cumControlProbSeq_mem_Icc {π : ℕ → ℝ} {k : ℕ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1) :
    0 ≤ cumControlProbSeq π k ∧ cumControlProbSeq π k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun i hi ↦ hπ i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
      have := (Finset.mem_Icc.mp hi).2; omega⟩)
    have hk := hπ (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [cumControlProbSeq_succ]
    constructor <;> nlinarith

/-- Instantaneous block controllability probability `P_{\tilde{O}_k} = (1 - P_{O_{k-1}}) π_k +
P_{O_{k-1}} χ(δ_{C_k} ϱ_k)` (`\eqref{eq:inst}`). -/
def instControlProb (P_prev π_k post_k : ℝ) : ℝ :=
  (1 - P_prev) * π_k + P_prev * post_k

/-- Defining equation for `instControlProb`. -/
theorem instControlProb_def (P_prev π_k post_k : ℝ) :
    instControlProb P_prev π_k post_k = (1 - P_prev) * π_k + P_prev * post_k := rfl

/-- Sequence `k ↦ P_{\tilde{O}_k}` with virtual initial value `P_{\tilde{O}_0} = 1` (`Õ_0 = 1`)
and `P_{\tilde{O}_k} = (1 - P_{O_{k-1}}) π_k + P_{O_{k-1}} post_k` for `k ≥ 1`. -/
def instControlProbSeq (π post : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else instControlProb (cumControlProbSeq π (k - 1)) (π k) (post k)

/-- Defining equation for `instControlProbSeq`. -/
theorem instControlProbSeq_def (π post : ℕ → ℝ) (k : ℕ) :
    instControlProbSeq π post k =
      if k = 0 then 1 else instControlProb (cumControlProbSeq π (k - 1)) (π k) (post k) := rfl

@[simp]
theorem instControlProbSeq_zero (π post : ℕ → ℝ) :
    instControlProbSeq π post 0 = 1 := rfl

theorem instControlProbSeq_of_pos (π post : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    instControlProbSeq π post k =
      instControlProb (cumControlProbSeq π (k - 1)) (π k) (post k) := by
  rw [instControlProbSeq_def]
  exact ite_eq_right (fun hk0 ↦ absurd hk0 (by omega))

theorem instControlProbSeq_mem_Icc {π post : ℕ → ℝ} {k : ℕ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) :
    0 ≤ instControlProbSeq π post k ∧ instControlProbSeq π post k ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [instControlProbSeq_of_pos _ _ (by omega), instControlProb_def]
    have hP := cumControlProbSeq_mem_Icc (k := k - 1) fun i hi ↦
      hπ i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
        have := (Finset.mem_Icc.mp hi).2; omega⟩)
    have hπk := hπ k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hpk := hpost k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    constructor <;> nlinarith

/-- Most recent controllable block index `m ∈ {0, ..., k - 1}` prior to block `k`, using virtual
controllable block `0` (`Õ_0 = 1`) as sentinel. -/
def lastControllableBlock {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) : ℕ :=
  ((Finset.range k).filter
    (fun m ↦ m = 0 ∨ ∃ (h0 : 0 < m) (hmk : m ≤ k), bs ⟨m - 1, by omega⟩ = true)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩⟩

/-- Defining equation for `lastControllableBlock`. -/
theorem lastControllableBlock_def {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) :
    lastControllableBlock hk bs =
      ((Finset.range k).filter
        (fun m ↦ m = 0 ∨ ∃ (h0 : 0 < m) (hmk : m ≤ k), bs ⟨m - 1, by omega⟩ = true)).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩⟩ := rfl

theorem lastControllableBlock_lt {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) :
    lastControllableBlock hk bs < k :=
  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- Peak control latency `Θ^{pcl}_k ∈ {1, ..., k}` measuring the number of blocks elapsed since
the most recent controllable block prior to controllable block `k` (Definition 5). -/
def peakControlLatency {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) : ℕ :=
  k - lastControllableBlock hk bs

/-- Defining equation for `peakControlLatency`. -/
theorem peakControlLatency_def {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) :
    peakControlLatency hk bs = k - lastControllableBlock hk bs := rfl

theorem one_le_peakControlLatency {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) :
    1 ≤ peakControlLatency hk bs := by
  have := lastControllableBlock_lt hk bs
  rw [peakControlLatency_def]
  omega

theorem peakControlLatency_le {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) :
    peakControlLatency hk bs ≤ k := by
  rw [peakControlLatency_def]
  omega

private lemma lastControllableBlock_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Bool) :
    lastControllableBlock hk bs = 0 ↔ ∀ j : Fin k, j.1 < k - 1 → bs j = false := by
  rw [lastControllableBlock_def]
  let S := (Finset.range k).filter
    (fun m ↦ m = 0 ∨ ∃ (h0 : 0 < m) (hmk : m ≤ k), bs ⟨m - 1, by omega⟩ = true)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  change S.max' ⟨0, h0⟩ = 0 ↔ _
  constructor
  · intro hmax j hj
    rw [← Bool.not_eq_true]
    intro htrue
    have hmem : j.1 + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Or.inr ⟨by omega, by omega, ?_⟩⟩
      have hfin : (⟨j.1 + 1 - 1, by omega⟩ : Fin k) = j := by ext; dsimp only; omega
      rwa [hfin]
    have hle := Finset.le_max' S (j.1 + 1) hmem
    omega
  · intro hall
    apply le_antisymm _ (Finset.le_max' S 0 h0)
    refine Finset.max'_le S _ _ fun m hm ↦ ?_
    rcases Finset.mem_filter.mp hm with ⟨hm_lt, hm_cond⟩
    have hm_lt' : m < k := Finset.mem_range.mp hm_lt
    rcases hm_cond with rfl | ⟨h0m, _, hm_true⟩
    · exact le_rfl
    · have := hall ⟨m - 1, by omega⟩ (by dsimp only; omega)
      rw [this] at hm_true
      cases hm_true

private lemma lastControllableBlock_eq_pos_iff {k m : ℕ} (hk : 1 ≤ k) (hm0 : 0 < m) (hmk : m < k)
    (bs : Fin k → Bool) :
    lastControllableBlock hk bs = m ↔
      bs ⟨m - 1, by omega⟩ = true ∧ ∀ j : Fin k, m ≤ j.1 ∧ j.1 < k - 1 → bs j = false := by
  rw [lastControllableBlock_def]
  let S := (Finset.range k).filter
    (fun r ↦ r = 0 ∨ ∃ (h0 : 0 < r) (hrk : r ≤ k), bs ⟨r - 1, by omega⟩ = true)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  change S.max' ⟨0, h0⟩ = m ↔ _
  constructor
  · intro hmax
    have hm_mem : m ∈ S := hmax ▸ Finset.max'_mem S ⟨0, h0⟩
    have hm_cond := (Finset.mem_filter.mp hm_mem).2
    rcases hm_cond with hm_zero | ⟨_, _, hm_true⟩
    · omega
    · refine ⟨hm_true, fun j hj ↦ ?_⟩
      rw [← Bool.not_eq_true]
      intro htrue
      have hj_mem : j.1 + 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          Or.inr ⟨by omega, by omega, ?_⟩⟩
        have hfin : (⟨j.1 + 1 - 1, by omega⟩ : Fin k) = j := by ext; dsimp only; omega
        rwa [hfin]
      have hle := Finset.le_max' S (j.1 + 1) hj_mem
      omega
  · rintro ⟨hsucc, hall⟩
    have hm_mem : m ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk, Or.inr ⟨hm0, by omega, hsucc⟩⟩
    apply le_antisymm _ (Finset.le_max' S m hm_mem)
    refine Finset.max'_le S _ _ fun r hr ↦ ?_
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_cond⟩
    have hr_lt' : r < k := Finset.mem_range.mp hr_lt
    rcases hr_cond with rfl | ⟨h0r, _, hr_true⟩
    · omega
    · by_contra hgt
      have := hall ⟨r - 1, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [this] at hr_true
      cases hr_true

/-- Two-regime Markov-chain trajectory probability weight on block controllability indicators
`(Õ_1, ..., Õ_k) ∈ {false, true}^k`. -/
def controlChainWeight {k : ℕ} (π post : ℕ → ℝ) (bs : Fin k → Bool) : ℝ :=
  ∏ j : Fin k,
    let p_j := if (∃ i : Fin k, i.1 < j.1 ∧ bs i = true) then post (j.1 + 1) else π (j.1 + 1)
    if bs j then p_j else 1 - p_j

/-- Defining equation for `controlChainWeight`. -/
theorem controlChainWeight_def {k : ℕ} (π post : ℕ → ℝ) (bs : Fin k → Bool) :
    controlChainWeight π post bs =
      ∏ j : Fin k,
        let p_j := if (∃ i : Fin k, i.1 < j.1 ∧ bs i = true) then post (j.1 + 1) else π (j.1 + 1)
        if bs j then p_j else 1 - p_j := rfl

private lemma controlChainWeight_nonneg {k : ℕ} {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1)
    (bs : Fin k → Bool) :
    0 ≤ controlChainWeight π post bs := by
  rw [controlChainWeight_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have hj_mem : j.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  dsimp only
  split_ifs
  · exact (hpost _ hj_mem).1
  · exact (hπ _ hj_mem).1
  · exact sub_nonneg.mpr (hpost _ hj_mem).2
  · exact sub_nonneg.mpr (hπ _ hj_mem).2

private def snocBool {m : ℕ} (bs : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc bs b

@[simp]
private lemma snocBool_castSucc {m : ℕ} (bs : Fin m → Bool) (b : Bool) (i : Fin m) :
    snocBool bs b i.castSucc = bs i :=
  Fin.snoc_castSucc _ _ _

@[simp]
private lemma snocBool_last {m : ℕ} (bs : Fin m → Bool) (b : Bool) :
    snocBool bs b (Fin.last m) = b :=
  Fin.snoc_last _ _

private lemma controlChainWeight_snoc {m : ℕ} (π post : ℕ → ℝ) (bs : Fin m → Bool) (b : Bool) :
    controlChainWeight π post (snocBool bs b) =
      controlChainWeight π post bs *
        (let p_last := if (∃ i : Fin m, bs i = true) then post (m + 1) else π (m + 1)
         if b then p_last else 1 - p_last) := by
  rw [controlChainWeight_def, Fin.prod_univ_castSucc, controlChainWeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [snocBool_castSucc, Fin.val_castSucc]
    have hex : (∃ i : Fin (m + 1), i.1 < j.1 ∧ snocBool bs b i = true) ↔
        ∃ i : Fin m, i.1 < j.1 ∧ bs i = true := by
      constructor
      · rintro ⟨i, hij, hi⟩
        revert hij hi
        refine Fin.lastCases ?_ (fun i' hij hi ↦ ?_) i
        · simp only [Fin.val_last]; omega
        · simp only [Fin.val_castSucc, snocBool_castSucc] at hij hi
          exact ⟨i', hij, hi⟩
      · rintro ⟨i', hij, hi⟩
        exact ⟨i'.castSucc, hij, by simpa using hi⟩
    simp only [hex]
  · simp only [snocBool_last, Fin.val_last]
    have hex : (∃ i : Fin (m + 1), i.1 < m ∧ snocBool bs b i = true) ↔
        ∃ i : Fin m, bs i = true := by
      constructor
      · rintro ⟨i, him, hi⟩
        revert him hi
        refine Fin.lastCases ?_ (fun i' him hi ↦ ?_) i
        · simp only [Fin.val_last]; omega
        · simp only [snocBool_castSucc] at hi
          exact ⟨i', hi⟩
      · rintro ⟨i', hi⟩
        exact ⟨i'.castSucc, i'.2, by simpa using hi⟩
    simp only [hex]

private lemma sum_fin_snoc {m : ℕ} {α : Type*} [AddCommMonoid α] (F : (Fin (m + 1) → Bool) → α) :
    (∑ bs : Fin (m + 1) → Bool, F bs) =
      ∑ bs₀ : Fin m → Bool, (F (snocBool bs₀ true) + F (snocBool bs₀ false)) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun bs₀ _ ↦ ?_
  rw [Fintype.sum_bool]
  rfl

private lemma sum_controlChainWeight_all_false {k : ℕ} (π post : ℕ → ℝ) :
    (∑ bs : Fin k → Bool,
      if (∀ j : Fin k, bs j = false) then controlChainWeight π post bs else 0) =
      1 - cumControlProbSeq π k := by
  induction k with
  | zero =>
    simp [controlChainWeight_def]
  | succ m ih =>
    rw [sum_fin_snoc]
    have hterm : ∀ bs₀ : Fin m → Bool,
        ((if (∀ j : Fin (m + 1), snocBool bs₀ true j = false) then
            controlChainWeight π post (snocBool bs₀ true) else 0) +
          (if (∀ j : Fin (m + 1), snocBool bs₀ false j = false) then
            controlChainWeight π post (snocBool bs₀ false) else 0)) =
        (if (∀ i : Fin m, bs₀ i = false) then controlChainWeight π post bs₀ else 0) *
          (1 - π (m + 1)) := by
      intro bs₀
      have hnt : ¬(∀ j : Fin (m + 1), snocBool bs₀ true j = false) := by
        intro h; have := h (Fin.last m); simp at this
      have hiff : (∀ j : Fin (m + 1), snocBool bs₀ false j = false) ↔
          ∀ i : Fin m, bs₀ i = false := by
        constructor
        · intro h i; simpa using h i.castSucc
        · intro h j; refine Fin.lastCases (by simp) (fun i ↦ by simpa using h i) j
      simp only [hnt, ↓reduceIte, zero_add, hiff]
      by_cases hall : ∀ i : Fin m, bs₀ i = false
      · simp only [hall, controlChainWeight_snoc]; simp
      · simp [hall]
    simp_rw [hterm, ← Finset.sum_mul, ih, cumControlProbSeq_succ]
    ring

private lemma sum_controlChainWeight_eq_one {k : ℕ} (π post : ℕ → ℝ) :
    (∑ bs : Fin k → Bool, controlChainWeight π post bs) = 1 := by
  induction k with
  | zero =>
    simp [controlChainWeight_def]
  | succ m ih =>
    rw [sum_fin_snoc]
    have hterm : ∀ bs₀ : Fin m → Bool,
        controlChainWeight π post (snocBool bs₀ true) +
          controlChainWeight π post (snocBool bs₀ false) =
        controlChainWeight π post bs₀ := by
      intro bs₀
      rw [controlChainWeight_snoc, controlChainWeight_snoc]
      dsimp only
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hterm, ih]

/-- Joint probability measure of the two-regime block-controllability Markov chain `(Õ_1, ..., Õ_k)`
on `Fin k → Bool`. -/
def controlChainMeasure (k : ℕ) (π post : ℕ → ℝ) : Measure (Fin k → Bool) :=
  ∑ bs : Fin k → Bool, ENNReal.ofReal (controlChainWeight π post bs) • Measure.dirac bs

/-- Defining equation for `controlChainMeasure`. -/
theorem controlChainMeasure_def (k : ℕ) (π post : ℕ → ℝ) :
    controlChainMeasure k π post =
      ∑ bs : Fin k → Bool, ENNReal.ofReal (controlChainWeight π post bs) • Measure.dirac bs := rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma isProbabilityMeasure_controlChainMeasure {k : ℕ} {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) :
    IsProbabilityMeasure (controlChainMeasure k π post) := by
  refine ⟨?_⟩
  rw [controlChainMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun bs _ ↦ controlChainWeight_nonneg hπ hpost bs),
    sum_controlChainWeight_eq_one, ENNReal.ofReal_one]

private lemma controlChainMeasure_real_eq_sum {k : ℕ} {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1)
    (s : Set (Fin k → Bool)) [DecidablePred (· ∈ s)] :
    (controlChainMeasure k π post).real s =
      ∑ bs : Fin k → Bool, if bs ∈ s then controlChainWeight π post bs else 0 := by
  rw [measureReal_def, controlChainMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
  have hterm : ∀ bs : Fin k → Bool,
      ENNReal.ofReal (controlChainWeight π post bs) * s.indicator 1 bs =
        ENNReal.ofReal (if bs ∈ s then controlChainWeight π post bs else 0) := by
    intro bs
    by_cases hbs : bs ∈ s
    · simp [hbs]
    · simp [hbs]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun bs _ ↦ by
    split_ifs
    · exact controlChainWeight_nonneg hπ hpost bs
    · exact le_rfl)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun bs _ ↦ by
    split_ifs
    · exact controlChainWeight_nonneg hπ hpost bs
    · exact le_rfl)

/-- **Equation (`\eqref{eq:inst}`)**: Instantaneous block controllability probability
`ℙ(Õ_k = 1) = (1 - P_{O_{k-1}}) π_k + P_{O_{k-1}} post_k` in the two-regime Markov chain. -/
theorem prob_instControl_eq {k : ℕ} (hk : 1 ≤ k) {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) :
    (controlChainMeasure k π post).real {bs : Fin k → Bool | bs ⟨k - 1, by omega⟩ = true} =
      instControlProbSeq π post k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [controlChainMeasure_real_eq_sum hπ hpost]
  have hm_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
  simp_rw [mem_ofPred_eq, hm_eq]
  rw [sum_fin_snoc]
  have hterm : ∀ bs₀ : Fin m → Bool,
      ((if snocBool bs₀ true (Fin.last m) = true then
          controlChainWeight π post (snocBool bs₀ true) else 0) +
        (if snocBool bs₀ false (Fin.last m) = true then
          controlChainWeight π post (snocBool bs₀ false) else 0)) =
      (if (∃ i : Fin m, bs₀ i = true) then
          controlChainWeight π post bs₀ * post (m + 1)
        else controlChainWeight π post bs₀ * π (m + 1)) := by
    intro bs₀
    simp only [snocBool_last, ↓reduceIte, Bool.false_eq_true, add_zero, controlChainWeight_snoc]
    split_ifs <;> rfl
  simp_rw [hterm]
  have hsplit :
      (∑ bs₀ : Fin m → Bool,
        if (∃ i : Fin m, bs₀ i = true) then
          controlChainWeight π post bs₀ * post (m + 1)
        else controlChainWeight π post bs₀ * π (m + 1)) =
      (∑ bs₀ : Fin m → Bool,
        if (∃ i : Fin m, bs₀ i = true) then controlChainWeight π post bs₀ else 0) * post (m + 1) +
      (∑ bs₀ : Fin m → Bool,
        if (∀ i : Fin m, bs₀ i = false) then controlChainWeight π post bs₀ else 0) * π (m + 1) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bs₀ _ ↦ ?_
    by_cases hex : ∃ i : Fin m, bs₀ i = true
    · have hnot : ¬(∀ i : Fin m, bs₀ i = false) := by
        rcases hex with ⟨i, hi⟩; intro hall; have := hall i; rw [hi] at this; cases this
      simp [hex, hnot]
    · have hall : ∀ i : Fin m, bs₀ i = false := by
        intro i; rw [← Bool.not_eq_true]; exact fun hi ↦ hex ⟨i, hi⟩
      simp [hall]
  have hpart :
      (∑ bs₀ : Fin m → Bool,
        if (∃ i : Fin m, bs₀ i = true) then controlChainWeight π post bs₀ else 0) +
      (∑ bs₀ : Fin m → Bool,
        if (∀ i : Fin m, bs₀ i = false) then controlChainWeight π post bs₀ else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_controlChainWeight_eq_one π post (k := m)]
    refine Finset.sum_congr rfl fun bs₀ _ ↦ ?_
    by_cases hex : ∃ i : Fin m, bs₀ i = true
    · have hnot : ¬(∀ i : Fin m, bs₀ i = false) := by
        rcases hex with ⟨i, hi⟩; intro hall; have := hall i; rw [hi] at this; cases this
      simp [hex, hnot]
    · have hall : ∀ i : Fin m, bs₀ i = false := by
        intro i; rw [← Bool.not_eq_true]; exact fun hi ↦ hex ⟨i, hi⟩
      simp [hall]
  have hfalse := sum_controlChainWeight_all_false π post (k := m)
  have htrue :
      (∑ bs₀ : Fin m → Bool,
        if (∃ i : Fin m, bs₀ i = true) then controlChainWeight π post bs₀ else 0) =
        cumControlProbSeq π m := by linarith
  rw [hsplit, htrue, hfalse, instControlProbSeq_of_pos _ _ (by omega), instControlProb_def]
  simp only [Nat.add_sub_cancel]
  ring

private lemma sum_controlChainWeight_trailing_false {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 b, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 b, 0 ≤ post i ∧ post i ≤ 1) :
    (∑ bs : Fin b → Bool,
      if (bs ⟨a - 1, by omega⟩ = true ∧ ∀ j : Fin b, a ≤ j.1 → bs j = false) then
        controlChainWeight π post bs else 0) =
      instControlProbSeq π post a * ∏ i ∈ Finset.Icc (a + 1) b, (1 - post i) := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases ham : a = m + 1
    · subst a
      have hemp : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by
        ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and, not_le]
        intro h; omega
      rw [hemp, Finset.prod_empty, mul_one, ← prob_instControl_eq (by omega) hπ hpost,
        controlChainMeasure_real_eq_sum hπ hpost]
      refine Finset.sum_congr rfl fun bs _ ↦ ?_
      have hiff :
          (bs ⟨m + 1 - 1, by omega⟩ = true ∧
            ∀ j : Fin (m + 1), m + 1 ≤ j.1 → bs j = false) ↔
          bs ∈ {bs : Fin (m + 1) → Bool | bs ⟨m + 1 - 1, by omega⟩ = true} := by
        simp only [mem_ofPred_eq, and_iff_left_iff_imp]
        intro _ j hj; omega
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    · have hab' : a ≤ m := by omega
      have hπ' : ∀ i ∈ Finset.Icc 1 m, 0 ≤ π i ∧ π i ≤ 1 := fun i hi ↦
        hπ i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
          have := (Finset.mem_Icc.mp hi).2; omega⟩)
      have hpost' : ∀ i ∈ Finset.Icc 1 m, 0 ≤ post i ∧ post i ≤ 1 := fun i hi ↦
        hpost i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
          have := (Finset.mem_Icc.mp hi).2; omega⟩)
      rw [sum_fin_snoc]
      have hterm : ∀ bs₀ : Fin m → Bool,
          ((if (snocBool bs₀ true ⟨a - 1, by omega⟩ = true ∧
                ∀ j : Fin (m + 1), a ≤ j.1 → snocBool bs₀ true j = false) then
              controlChainWeight π post (snocBool bs₀ true) else 0) +
            (if (snocBool bs₀ false ⟨a - 1, by omega⟩ = true ∧
                ∀ j : Fin (m + 1), a ≤ j.1 → snocBool bs₀ false j = false) then
              controlChainWeight π post (snocBool bs₀ false) else 0)) =
          (if (bs₀ ⟨a - 1, by omega⟩ = true ∧ ∀ j : Fin m, a ≤ j.1 → bs₀ j = false) then
            controlChainWeight π post bs₀ else 0) * (1 - post (m + 1)) := by
        intro bs₀
        have hnt : ¬(snocBool bs₀ true ⟨a - 1, by omega⟩ = true ∧
            ∀ j : Fin (m + 1), a ≤ j.1 → snocBool bs₀ true j = false) := by
          rintro ⟨_, h⟩; have := h (Fin.last m) (by simp; omega); simp at this
        have ha_eq : (⟨a - 1, by omega⟩ : Fin (m + 1)) = (⟨a - 1, by omega⟩ : Fin m).castSucc :=
          rfl
        have hiff :
            (snocBool bs₀ false ⟨a - 1, by omega⟩ = true ∧
              ∀ j : Fin (m + 1), a ≤ j.1 → snocBool bs₀ false j = false) ↔
            (bs₀ ⟨a - 1, by omega⟩ = true ∧ ∀ j : Fin m, a ≤ j.1 → bs₀ j = false) := by
          rw [ha_eq, snocBool_castSucc]
          refine and_congr_right' ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
          · simpa using h j.castSucc (by simpa using hj)
          · revert hj
            refine Fin.lastCases ?_ (fun i hi ↦ ?_) j
            · simp
            · simpa using h i (by simp at hi; omega)
        simp only [hnt, ↓reduceIte, zero_add]
        split_ifs with h1 h2 h2
        · rw [controlChainWeight_snoc]
          have hex : ∃ i : Fin m, bs₀ i = true := ⟨⟨a - 1, by omega⟩, h2.1⟩
          simp [hex]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · exact (zero_mul _).symm
      simp_rw [hterm, ← Finset.sum_mul, ih hab' hπ' hpost']
      have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc (a + 1) m := by simp
      rw [hIcc, Finset.prod_insert hnot]
      ring

/-- Joint probability `ℙ(Θ^{pcl}_k = τ, Õ_k = 1)` in the two-regime block-controllability
Markov chain, retaining the exact pre-controllability boundary weight `(1 - P_{O_{k-1}}) π_k` at
`τ = k`. -/
def repairedPeakControlJointProb (π post : ℕ → ℝ) (k τ : ℕ) : ℝ :=
  if τ = k then
    (1 - cumControlProbSeq π (k - 1)) * π k
  else
    instControlProbSeq π post (k - τ) *
      (∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) * post k

/-- Defining equation for `repairedPeakControlJointProb`. -/
theorem repairedPeakControlJointProb_def (π post : ℕ → ℝ) (k τ : ℕ) :
    repairedPeakControlJointProb π post k τ =
      if τ = k then
        (1 - cumControlProbSeq π (k - 1)) * π k
      else
        instControlProbSeq π post (k - τ) *
          (∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) * post k := rfl

/-- Repaired conditional PMF `ℙ(Θ^{pcl}_k = τ | Õ_k = 1)` (Theorem 3,
`\eqref{eq:CA_pmf_exact}`). -/
def repairedPeakControlPMF (π post : ℕ → ℝ) (k τ : ℕ) : ℝ :=
  repairedPeakControlJointProb π post k τ / instControlProbSeq π post k

/-- Defining equation for `repairedPeakControlPMF`. -/
theorem repairedPeakControlPMF_def (π post : ℕ → ℝ) (k τ : ℕ) :
    repairedPeakControlPMF π post k τ =
      repairedPeakControlJointProb π post k τ / instControlProbSeq π post k := rfl

/-- Repaired conditional expected peak control latency `𝔼[Θ^{pcl}_k | Õ_k = 1]`
(`\eqref{eq:E_CA_exact}`). -/
def repairedExpectedPeakControlLatency (π post : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * repairedPeakControlPMF π post k τ

/-- Defining equation for `repairedExpectedPeakControlLatency`. -/
theorem repairedExpectedPeakControlLatency_def (π post : ℕ → ℝ) (k : ℕ) :
    repairedExpectedPeakControlLatency π post k =
      ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * repairedPeakControlPMF π post k τ := rfl

theorem prob_peakControlLatency_joint {k τ : ℕ} (hk : 1 ≤ k) (hτ : τ ∈ Finset.Icc 1 k)
    {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) :
    (controlChainMeasure k π post).real
      {bs : Fin k → Bool | peakControlLatency hk bs = τ ∧ bs ⟨k - 1, by omega⟩ = true} =
      repairedPeakControlJointProb π post k τ := by
  rw [Finset.mem_Icc] at hτ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [controlChainMeasure_real_eq_sum hπ hpost, repairedPeakControlJointProb_def]
  have hlt : ∀ bs : Fin (m + 1) → Bool, lastControllableBlock hk bs < m + 1 :=
    lastControllableBlock_lt hk
  have hkap_eq : ∀ bs : Fin (m + 1) → Bool,
      peakControlLatency hk bs = τ ↔ lastControllableBlock hk bs = m + 1 - τ := by
    intro bs; rw [peakControlLatency_def]; have := hlt bs; omega
  have hm_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
  let E_set : ℕ → Set (Fin (m + 1) → Bool) := fun t ↦
    {bs | peakControlLatency hk bs = t ∧ bs ⟨m + 1 - 1, by omega⟩ = true}
  change (∑ bs, if bs ∈ E_set τ then controlChainWeight π post bs else 0) = _
  by_cases hτk : τ = m + 1
  · subst hτk
    simp only [↓reduceIte, Nat.add_sub_cancel]
    rw [sum_fin_snoc]
    have hterm : ∀ bs₀ : Fin m → Bool,
        ((if snocBool bs₀ true ∈ E_set (m + 1) then
            controlChainWeight π post (snocBool bs₀ true) else 0) +
          (if snocBool bs₀ false ∈ E_set (m + 1) then
            controlChainWeight π post (snocBool bs₀ false) else 0)) =
        (if (∀ i : Fin m, bs₀ i = false) then controlChainWeight π post bs₀ else 0) *
          π (m + 1) := by
      intro bs₀
      have hnt : snocBool bs₀ false ∉ E_set (m + 1) := by
        intro hm; have := hm.2; rw [hm_eq, snocBool_last] at this; cases this
      have hzero : (if snocBool bs₀ false ∈ E_set (m + 1) then
          controlChainWeight π post (snocBool bs₀ false) else 0) = 0 := by simp [hnt]
      have hiff : snocBool bs₀ true ∈ E_set (m + 1) ↔ ∀ i : Fin m, bs₀ i = false := by
        simp only [E_set, mem_ofPred_eq, hm_eq, snocBool_last, and_true, hkap_eq, Nat.sub_self,
          lastControllableBlock_eq_zero_iff]
        constructor
        · intro h i; simpa using h i.castSucc (by simp)
        · intro h j hj
          revert hj
          refine Fin.lastCases ?_ (fun i _ ↦ ?_) j
          · simp
          · simpa using h i
      rw [hzero, add_zero]
      split_ifs with h1 h2 h2
      · rw [controlChainWeight_snoc]; simp [h2]
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · exact (zero_mul _).symm
    simp_rw [hterm, ← Finset.sum_mul, sum_controlChainWeight_all_false]
  · simp only [hτk, ↓reduceIte]
    have hτ_lt : τ < m + 1 := by omega
    have hpos : 0 < m + 1 - τ := by omega
    have hπ' : ∀ i ∈ Finset.Icc 1 m, 0 ≤ π i ∧ π i ≤ 1 := fun i hi ↦
      hπ i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
        have := (Finset.mem_Icc.mp hi).2; omega⟩)
    have hpost' : ∀ i ∈ Finset.Icc 1 m, 0 ≤ post i ∧ post i ≤ 1 := fun i hi ↦
      hpost i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
        have := (Finset.mem_Icc.mp hi).2; omega⟩)
    rw [sum_fin_snoc]
    have hterm : ∀ bs₀ : Fin m → Bool,
        ((if snocBool bs₀ true ∈ E_set τ then
            controlChainWeight π post (snocBool bs₀ true) else 0) +
          (if snocBool bs₀ false ∈ E_set τ then
            controlChainWeight π post (snocBool bs₀ false) else 0)) =
        (if (bs₀ ⟨m + 1 - τ - 1, by omega⟩ = true ∧
              ∀ j : Fin m, m + 1 - τ ≤ j.1 → bs₀ j = false) then
          controlChainWeight π post bs₀ else 0) * post (m + 1) := by
      intro bs₀
      have hnt : snocBool bs₀ false ∉ E_set τ := by
        intro hm; have := hm.2; rw [hm_eq, snocBool_last] at this; cases this
      have hzero : (if snocBool bs₀ false ∈ E_set τ then
          controlChainWeight π post (snocBool bs₀ false) else 0) = 0 := by simp [hnt]
      have hiff :
          snocBool bs₀ true ∈ E_set τ ↔
            (bs₀ ⟨m + 1 - τ - 1, by omega⟩ = true ∧
              ∀ j : Fin m, m + 1 - τ ≤ j.1 → bs₀ j = false) := by
        simp only [E_set, mem_ofPred_eq, hm_eq, snocBool_last, and_true, hkap_eq,
          lastControllableBlock_eq_pos_iff hk hpos (by omega)]
        have ha_eq : (⟨m + 1 - τ - 1, by omega⟩ : Fin (m + 1)) =
            (⟨m + 1 - τ - 1, by omega⟩ : Fin m).castSucc := rfl
        rw [ha_eq, snocBool_castSucc]
        refine and_congr_right' ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
        · simpa using h j.castSucc ⟨by simpa using hj, by simp⟩
        · revert hj
          refine Fin.lastCases ?_ (fun i hi ↦ ?_) j
          · simp
          · simpa using h i (by simp at hi; omega)
      rw [hzero, add_zero]
      split_ifs with h1 h2 h2
      · rw [controlChainWeight_snoc]
        have hex : ∃ i : Fin m, bs₀ i = true := ⟨⟨m + 1 - τ - 1, by omega⟩, h2.1⟩
        simp [hex]
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · exact (zero_mul _).symm
    simp_rw [hterm, ← Finset.sum_mul,
      sum_controlChainWeight_trailing_false (a := m + 1 - τ) (b := m)
        (by omega) (by omega) hπ' hpost']
    simp only [Nat.add_sub_cancel]

theorem sum_repairedPeakControlJointProb {k : ℕ} (hk : 1 ≤ k) {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) :
    (∑ τ ∈ Finset.Icc 1 k, repairedPeakControlJointProb π post k τ) =
      instControlProbSeq π post k := by
  have := isProbabilityMeasure_controlChainMeasure hπ hpost
  let S : Set (Fin k → Bool) := {bs | bs ⟨k - 1, by omega⟩ = true}
  let E : ℕ → Set (Fin k → Bool) := fun τ ↦
    {bs | peakControlLatency hk bs = τ ∧ bs ⟨k - 1, by omega⟩ = true}
  have hunion : S = ⋃ τ ∈ Finset.Icc 1 k, E τ := by
    ext bs
    simp only [S, E, mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨peakControlLatency hk bs,
      Finset.mem_Icc.mpr ⟨one_le_peakControlLatency hk bs, peakControlLatency_le hk bs⟩, rfl, h⟩,
      fun ⟨_, _, _, h⟩ ↦ h⟩
  have hdisj : (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint E := by
    intro τ₁ _ τ₂ _ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro bs h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hmeas : (controlChainMeasure k π post).real S =
      ∑ τ ∈ Finset.Icc 1 k, (controlChainMeasure k π post).real (E τ) := by
    rw [measureReal_def, hunion, measure_biUnion_finset hdisj (fun _ _ ↦ .of_discrete),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  rw [prob_instControl_eq hk hπ hpost] at hmeas
  rw [hmeas]
  exact Finset.sum_congr rfl fun τ hτ ↦ (prob_peakControlLatency_joint hk hτ hπ hpost).symm

/-- **Theorem 4 (PMF)** (`\label{thm:controllatency}`, `\eqref{eq:CA_pmf_exact}` repaired):
Conditional PMF `ℙ(Θ^{pcl}_k = τ | Õ_k = 1)` of peak control latency in a controllable block `k`. -/
theorem prob_peakControlLatency_cond {k τ : ℕ} (hk : 1 ≤ k) (hτ : τ ∈ Finset.Icc 1 k)
    {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) :
    ((controlChainMeasure k π post)[|{bs : Fin k → Bool | bs ⟨k - 1, by omega⟩ = true}]).real
      {bs : Fin k → Bool | peakControlLatency hk bs = τ} =
      repairedPeakControlPMF π post k τ := by
  have := isProbabilityMeasure_controlChainMeasure hπ hpost
  let S : Set (Fin k → Bool) := {bs | bs ⟨k - 1, by omega⟩ = true}
  let T_set : Set (Fin k → Bool) := {bs | peakControlLatency hk bs = τ}
  rw [measureReal_def, ProbabilityTheory.cond_apply .of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hinter : S ∩ T_set =
      {bs : Fin k → Bool | peakControlLatency hk bs = τ ∧ bs ⟨k - 1, by omega⟩ = true} := by
    ext bs; simp [S, T_set, and_comm]
  rw [hinter, prob_peakControlLatency_joint hk hτ hπ hpost, prob_instControl_eq hk hπ hpost,
    repairedPeakControlPMF_def]

private lemma integral_cond_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s : Set Ω} (f : Ω → ℝ) :
    (∫ x, f x ∂(μ[|s])) = (∫ x in s, f x ∂μ) / μ.real s := by
  dsimp only [ProbabilityTheory.cond]
  rw [integral_smul_measure, ENNReal.toReal_inv, measureReal_def, smul_eq_mul, inv_mul_eq_div]

/-- **Theorem 4 (Expectation)** (`\eqref{eq:E_CA_exact}` repaired): Conditional expected peak
control latency `𝔼[Θ^{pcl}_k | Õ_k = 1]` in a controllable block `k`. -/
theorem condExp_peakControlLatency {k : ℕ} (hk : 1 ≤ k) {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) :
    (∫ bs, (peakControlLatency hk bs : ℝ)
      ∂(controlChainMeasure k π post)[|{bs : Fin k → Bool | bs ⟨k - 1, by omega⟩ = true}]) =
      repairedExpectedPeakControlLatency π post k := by
  have := isProbabilityMeasure_controlChainMeasure hπ hpost
  let S : Set (Fin k → Bool) := {bs | bs ⟨k - 1, by omega⟩ = true}
  let f_ind : (Fin k → Bool) → ℝ := S.indicator (fun bs' ↦ (peakControlLatency hk bs' : ℝ))
  have hint_ind : Integrable f_ind (controlChainMeasure k π post) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable
      (∑ bs : Fin k → Bool, ‖f_ind bs‖)
      (Filter.Eventually.of_forall fun bs ↦
        Finset.single_le_sum (fun b _ ↦ norm_nonneg (f_ind b)) (Finset.mem_univ bs))
  have hsum_eq :
      repairedExpectedPeakControlLatency π post k =
        (∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * repairedPeakControlJointProb π post k τ) /
          instControlProbSeq π post k := by
    rw [repairedExpectedPeakControlLatency_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [repairedPeakControlPMF_def, mul_div_assoc]
  rw [integral_cond_eq_div, prob_instControl_eq hk hπ hpost,
    ← integral_indicator .of_discrete]
  change (∫ bs, f_ind bs ∂(controlChainMeasure k π post)) / _ = _
  rw [integral_fintype hint_ind, hsum_eq]
  congr 1
  have hsingle : ∀ bs : Fin k → Bool,
      (controlChainMeasure k π post).real {bs} = controlChainWeight π post bs := by
    intro bs
    rw [controlChainMeasure_real_eq_sum hπ hpost]
    simp [Finset.sum_ite_eq']
  have hjoint : ∀ τ ∈ Finset.Icc 1 k,
      repairedPeakControlJointProb π post k τ =
        ∑ bs : Fin k → Bool,
          if peakControlLatency hk bs = τ ∧ bs ⟨k - 1, by omega⟩ = true then
            controlChainWeight π post bs else 0 := by
    intro τ hτ
    rw [← prob_peakControlLatency_joint hk hτ hπ hpost,
      controlChainMeasure_real_eq_sum hπ hpost]
    rfl
  calc
    (∑ bs : Fin k → Bool, (controlChainMeasure k π post).real {bs} • f_ind bs)
      = ∑ bs : Fin k → Bool,
          ∑ τ ∈ Finset.Icc 1 k,
            if peakControlLatency hk bs = τ ∧ bs ⟨k - 1, by omega⟩ = true then
              (τ : ℝ) * controlChainWeight π post bs else 0 := by
          refine Finset.sum_congr rfl fun bs _ ↦ ?_
          rw [smul_eq_mul, hsingle]
          by_cases hbs : bs ∈ S
          · have hbs' : bs ⟨k - 1, by omega⟩ = true := hbs
            dsimp only [f_ind]
            rw [Set.indicator_of_mem hbs, mul_comm]
            have hmem : peakControlLatency hk bs ∈ Finset.Icc 1 k :=
              Finset.mem_Icc.mpr ⟨one_le_peakControlLatency hk bs, peakControlLatency_le hk bs⟩
            symm
            rw [Finset.sum_eq_single (peakControlLatency hk bs)]
            · simp [hbs']
            · intro τ _ hne; simp [hne.symm]
            · intro hnot; exact absurd hmem hnot
          · have hbs' : bs ⟨k - 1, by omega⟩ ≠ true := hbs
            dsimp only [f_ind]
            rw [Set.indicator_of_notMem hbs, mul_zero]
            symm
            refine Finset.sum_eq_zero fun τ _ ↦ ?_
            simp [hbs']
    _ = ∑ τ ∈ Finset.Icc 1 k,
          ∑ bs : Fin k → Bool,
            if peakControlLatency hk bs = τ ∧ bs ⟨k - 1, by omega⟩ = true then
              (τ : ℝ) * controlChainWeight π post bs else 0 := Finset.sum_comm
    _ = ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * repairedPeakControlJointProb π post k τ := by
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          rw [hjoint τ hτ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bs _ ↦ ?_
          split_ifs <;> ring

/-- Unrepaired conditional PMF expression as written in `\eqref{eq:CA_pmf_exact}` (`main.tex`
lines 509–518). -/
def paperPeakControlPMF (π post : ℕ → ℝ) (k τ : ℕ) : ℝ :=
  (instControlProbSeq π post (k - τ) *
      ∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) /
    (∑ κ ∈ Finset.Icc 1 k,
      instControlProbSeq π post (k - κ) *
        ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - post i))

/-- Defining equation for `paperPeakControlPMF`. -/
theorem paperPeakControlPMF_def (π post : ℕ → ℝ) (k τ : ℕ) :
    paperPeakControlPMF π post k τ =
      (instControlProbSeq π post (k - τ) *
          ∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) /
        (∑ κ ∈ Finset.Icc 1 k,
          instControlProbSeq π post (k - κ) *
            ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - post i)) := rfl

/-- Unrepaired conditional expectation expression as written in `\eqref{eq:E_CA_exact}` (`main.tex`
lines 535–547). -/
def paperExpectedPeakControlLatency (π post : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ τ ∈ Finset.Icc 1 k,
      (τ : ℝ) * instControlProbSeq π post (k - τ) *
        ∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) /
    (∑ κ ∈ Finset.Icc 1 k,
      instControlProbSeq π post (k - κ) *
        ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - post i))

/-- Defining equation for `paperExpectedPeakControlLatency`. -/
theorem paperExpectedPeakControlLatency_def (π post : ℕ → ℝ) (k : ℕ) :
    paperExpectedPeakControlLatency π post k =
      (∑ τ ∈ Finset.Icc 1 k,
          (τ : ℝ) * instControlProbSeq π post (k - τ) *
            ∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) /
        (∑ κ ∈ Finset.Icc 1 k,
          instControlProbSeq π post (k - κ) *
            ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - post i)) := rfl

private lemma chi_one_one (x : ℝ) : chi 1 1 x = x := by
  rw [chi_def]
  have hdiv : (1 + 1) / (1 + 1) = 1 := rfl
  rw [hdiv]
  simp

/-- **Erratum 1 counterexample (`README.md#formalization-notes` Item 1)**: On a two-block (`k = 2`)
network with
`T = 1`, `v = 1`, access probabilities `(δ_{B_m}, δ_{S_m}, δ_{C_m}) = (1/2, 0, 1/4)`, and any
conditional slot-success probability `ϱ ∈ (0, 1]`, the true conditional PMF and conditional
expectation of `Θ^{pcl}_2` given `Õ_2 = 1` strictly disagree with `\eqref{eq:CA_pmf_exact}` and
`\eqref{eq:E_CA_exact}` (at `ϱ = 1`: `1/3 ≠ 2/5` and `5/3 ≠ 8/5`). -/
theorem erratum_peakControlLatency_counterexample {ϱ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) :
    let π : ℕ → ℝ := fun _ ↦ firstTimeControlProb 1 1 ϱ (1 / 2) 0
    let post : ℕ → ℝ := fun _ ↦ chi 1 1 ((1 / 4) * ϱ)
    ((controlChainMeasure 2 π post)[|{bs : Fin 2 → Bool | bs ⟨1, by omega⟩ = true}]).real
        {bs : Fin 2 → Bool | peakControlLatency (by omega) bs = 1} ≠
      paperPeakControlPMF π post 2 1 ∧
    (∫ bs, (peakControlLatency (by omega) bs : ℝ)
        ∂(controlChainMeasure 2 π post)[|{bs : Fin 2 → Bool | bs ⟨1, by omega⟩ = true}]) ≠
      paperExpectedPeakControlLatency π post 2 := by
  intro π post
  have hπ_val : ∀ m, π m = ϱ / 2 := fun _ ↦ by
    dsimp only [π]; rw [firstTimeControlProb_def, chi_one_one, chi_one_one]; ring
  have hpost_val : ∀ m, post m = ϱ / 4 := fun _ ↦ by
    dsimp only [post]; rw [chi_one_one]; ring
  have hπ_bnd : ∀ i ∈ Finset.Icc 1 2, 0 ≤ π i ∧ π i ≤ 1 := fun i _ ↦ by
    rw [hπ_val i]; constructor <;> linarith
  have hpost_bnd : ∀ i ∈ Finset.Icc 1 2, 0 ≤ post i ∧ post i ≤ 1 := fun i _ ↦ by
    rw [hpost_val i]; constructor <;> linarith
  have hP1 : cumControlProbSeq π 1 = ϱ / 2 := by
    rw [cumControlProbSeq_succ, cumControlProbSeq_zero, hπ_val 1]; ring
  have hI1 : instControlProbSeq π post 1 = ϱ / 2 := by
    rw [instControlProbSeq_of_pos _ _ le_rfl, instControlProb_def, cumControlProbSeq_zero,
      hπ_val 1]
    ring
  have hI2 : instControlProbSeq π post 2 = ϱ * (4 - ϱ) / 8 := by
    rw [instControlProbSeq_of_pos _ _ (by omega), instControlProb_def]
    simp only [Nat.reduceSubDiff]; rw [hP1, hπ_val 2, hpost_val 2]; ring
  have hpmf_true := prob_peakControlLatency_cond (k := 2) (τ := 1) (by omega)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hπ_bnd hpost_bnd
  have hexp_true := condExp_peakControlLatency (k := 2) (by omega) hπ_bnd hpost_bnd
  have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc21 : Finset.Icc 2 1 = (∅ : Finset ℕ) := by decide
  have hIcc11 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h4 : 4 - ϱ ≠ 0 := by linarith
  have h4p : 4 + ϱ ≠ 0 := by linarith
  have hI2_ne : ϱ * (4 - ϱ) / 8 ≠ 0 := by
    have : 0 < ϱ * (4 - ϱ) := mul_pos hϱ0 (by linarith)
    linarith
  have hrep_pmf : repairedPeakControlPMF π post 2 1 = ϱ / (4 - ϱ) := by
    rw [repairedPeakControlPMF_def, repairedPeakControlJointProb_def]
    simp only [(by decide : (1 : ℕ) ≠ 2), ↓reduceIte, Nat.reduceSubDiff]
    rw [hIcc21]
    simp only [Finset.prod_empty, mul_one, hI1, hpost_val 2, hI2]
    rw [div_eq_div_iff hI2_ne h4]; ring
  have hpap_pmf : paperPeakControlPMF π post 2 1 = 2 * ϱ / (4 + ϱ) := by
    rw [paperPeakControlPMF_def, hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.reduceSubDiff, Nat.sub_self]; rw [hIcc21, hIcc11]
    simp only [Finset.prod_empty, Finset.prod_singleton, mul_one, hI1, instControlProbSeq_zero,
      one_mul, hpost_val 1]
    rw [div_eq_div_iff (by linarith) h4p]; ring
  have hrep_exp : repairedExpectedPeakControlLatency π post 2 = (8 - 3 * ϱ) / (4 - ϱ) := by
    rw [repairedExpectedPeakControlLatency_def, hIcc12, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, repairedPeakControlPMF_def,
      repairedPeakControlJointProb_def, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte,
      Nat.reduceSubDiff]
    rw [hIcc21]
    simp only [Finset.prod_empty, mul_one, hI1, hP1, hπ_val 2, hpost_val 2, hI2]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_div_iff hI2_ne h4]; ring
  have hpap_exp : paperExpectedPeakControlLatency π post 2 = 8 / (4 + ϱ) := by
    rw [paperExpectedPeakControlLatency_def, hIcc12, Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.reduceSubDiff, Nat.sub_self]
    rw [hIcc21, hIcc11]
    simp only [Finset.prod_empty, Finset.prod_singleton, mul_one, hI1, instControlProbSeq_zero,
      one_mul, hpost_val 1]
    rw [div_eq_div_iff (by linarith) h4p]; ring
  refine ⟨?_, ?_⟩
  · rw [hpmf_true, hrep_pmf, hpap_pmf]; intro heq; rw [div_eq_div_iff h4 h4p] at heq; nlinarith
  · rw [hexp_true, hrep_exp, hpap_exp]; intro heq; rw [div_eq_div_iff h4 h4p] at heq; nlinarith

private lemma geom_partial_sum_identity (N : ℕ) (q : ℝ) :
    (1 - q) ^ 2 * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * q ^ m =
      1 - ((N + 1 : ℕ) : ℝ) * q ^ N + (N : ℝ) * q ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma geom_tail_sum_bound {N K : ℕ} (hNK : N ≤ K) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑ m ∈ Finset.Icc N K, ((m + 1 : ℕ) : ℝ) * r ^ m) ≤
      ((N + 1 : ℕ) : ℝ) * r ^ N / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsplit : (∑ m ∈ Finset.Icc N K, ((m + 1 : ℕ) : ℝ) * r ^ m) =
      (∑ m ∈ Finset.range (K + 1), ((m + 1 : ℕ) : ℝ) * r ^ m) -
        ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * r ^ m := by
    have hsub : Finset.range (K + 1) = Finset.range N ∪ Finset.Icc N K := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Icc N K) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsplit, le_div_iff₀ (sq_pos_of_pos h1r), mul_comm _ ((1 - r) ^ 2), mul_sub,
    geom_partial_sum_identity (K + 1) r, geom_partial_sum_identity N r]
  have hK : 0 ≤ ((K + 1 + 1 : ℕ) : ℝ) * r ^ (K + 1) - ((K + 1 : ℕ) : ℝ) * r ^ (K + 1 + 1) := by
    rw [pow_succ r (K + 1)]
    have h1 : ((K + 1 + 1 : ℕ) : ℝ) * r ^ (K + 1) - ((K + 1 : ℕ) : ℝ) * (r ^ (K + 1) * r) =
        r ^ (K + 1) * (1 + ((K + 1 : ℕ) : ℝ) * (1 - r)) := by push_cast; ring
    rw [h1]; exact mul_nonneg (pow_nonneg hr0 _) (by positivity)
  have hN : 0 ≤ (N : ℝ) * r ^ (N + 1) := by positivity
  linarith

private lemma tendsto_nat_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) := by
  have hnorm : ‖r‖ < 1 := by simp [abs_of_nonneg hr0, hr1]
  simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero

private lemma tendsto_nat_mul_pow_sub_zero (c : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ (k - c)) atTop (𝓝 0) := by
  have heq : ∀ᶠ k : ℕ in atTop, (k : ℝ) * r ^ (k - c) =
      ((k - c : ℕ) : ℝ) * r ^ (k - c) + (c : ℝ) * r ^ (k - c) := by
    filter_upwards [eventually_ge_atTop c] with k hk
    have hk_cast : (k : ℝ) = ((k - c : ℕ) : ℝ) + (c : ℝ) := by
      exact_mod_cast (by omega : k = k - c + c)
    rw [hk_cast, add_mul]
  rw [tendsto_congr' heq]
  have h1 := (tendsto_nat_mul_pow_zero hr0 hr1).comp (tendsto_sub_atTop_nat c)
  have h2 := (tendsto_const_nhds (x := (c : ℝ))).mul
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_sub_atTop_nat c))
  simpa using h1.add h2

private lemma prod_one_sub_le_pow {s : Finset ℕ} {f : ℕ → ℝ} {r : ℝ}
    (hf1 : ∀ i ∈ s, f i ≤ 1) (hfr : ∀ i ∈ s, 1 - f i ≤ r) :
    (∏ i ∈ s, (1 - f i)) ≤ r ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha1 : 0 ≤ 1 - f a := sub_nonneg.mpr (hf1 a (Finset.mem_insert_self a s))
    have har : 1 - f a ≤ r := hfr a (Finset.mem_insert_self a s)
    exact mul_le_mul har
      (ih (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfr i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi)))
      (ha1.trans har)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using h1.mul h2

/-- **Section IV Steady-State Limit** (`main.tex` line 727): As `k → ∞`, if the pre-controllability
success probability `π k` converges to `π_lim > 0` and the post-controllability success probability
`post k = χ(δ_{C_k} ϱ_k)` converges to `c = χ(δ_C^* ϱ) ∈ (0, 1)`, then the conditional expected
peak control latency converges to `1 / c = 1 / χ(δ_C^* ϱ)`. -/
theorem tendsto_expectedPeakControlLatency_steadyState {π post : ℕ → ℝ} {π_lim c : ℝ}
    (hπ : ∀ k, 1 ≤ k → 0 ≤ π k ∧ π k ≤ 1)
    (hpost : ∀ k, 1 ≤ k → 0 ≤ post k ∧ post k ≤ 1)
    (hπ_lim : Tendsto π atTop (𝓝 π_lim)) (hπ_pos : 0 < π_lim)
    (hpost_lim : Tendsto post atTop (𝓝 c)) (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun k ↦ repairedExpectedPeakControlLatency π post k) atTop (𝓝 (1 / c)) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hπ_lim.eventually (Ici_mem_nhds (a := π_lim / 2) (by linarith)))
  let r_π : ℝ := max 0 (1 - π_lim / 2)
  have hrπ0 : 0 ≤ r_π := le_max_left _ _
  have hrπ1 : r_π < 1 := max_lt zero_lt_one (by linarith)
  have h1mP_bound : ∀ k, K₀ ≤ k → 0 ≤ 1 - cumControlProbSeq π k ∧
      1 - cumControlProbSeq π k ≤ r_π ^ (k - K₀) := by
    intro k hk
    have hP := cumControlProbSeq_mem_Icc (k := k) fun i hi ↦ hπ i (Finset.mem_Icc.mp hi).1
    refine ⟨sub_nonneg.mpr hP.2, ?_⟩
    rw [one_sub_cumControlProbSeq]
    have hIcc : Finset.Icc 1 k = Finset.Icc 1 K₀ ∪ Finset.Icc (K₀ + 1) k := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K₀) (Finset.Icc (K₀ + 1) k) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc, Finset.prod_union hdisj]
    have hhead : (∏ i ∈ Finset.Icc 1 K₀, (1 - π i)) ≤ 1 := by
      have h := prod_one_sub_le_pow (s := Finset.Icc 1 K₀) (f := π) (r := 1)
        (fun i hi ↦ (hπ i (Finset.mem_Icc.mp hi).1).2)
        (fun i hi ↦ sub_le_self _ (hπ i (Finset.mem_Icc.mp hi).1).1)
      simpa using h
    have htail : (∏ i ∈ Finset.Icc (K₀ + 1) k, (1 - π i)) ≤ r_π ^ (k - K₀) := by
      have h := prod_one_sub_le_pow (s := Finset.Icc (K₀ + 1) k) (f := π) (r := r_π)
        (fun i hi ↦ (hπ i (by have := (Finset.mem_Icc.mp hi).1; omega)).2)
        (fun i hi ↦ le_trans
          (by linarith [hK₀ i (by have := (Finset.mem_Icc.mp hi).1; omega)]) (le_max_right _ _))
      have hcard : (Finset.Icc (K₀ + 1) k).card = k - K₀ := by simp only [Nat.card_Icc]; omega
      rwa [hcard] at h
    calc
      (∏ i ∈ Finset.Icc 1 K₀, (1 - π i)) * (∏ i ∈ Finset.Icc (K₀ + 1) k, (1 - π i))
        ≤ 1 * r_π ^ (k - K₀) := mul_le_mul hhead htail
          (Finset.prod_nonneg fun i hi ↦
            sub_nonneg.mpr (hπ i (by have := (Finset.mem_Icc.mp hi).1; omega)).2)
          zero_le_one
      _ = r_π ^ (k - K₀) := one_mul _
  have h1mP_zero : Tendsto (fun k : ℕ ↦ 1 - cumControlProbSeq π k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hrπ0 hrπ1).comp (tendsto_sub_atTop_nat K₀))
    filter_upwards [eventually_ge_atTop K₀] with k hk
    rw [Real.norm_of_nonneg (h1mP_bound k hk).1]
    exact (h1mP_bound k hk).2
  have hP_one : Tendsto (fun k : ℕ ↦ cumControlProbSeq π k) atTop (𝓝 1) := by
    have : (fun k : ℕ ↦ cumControlProbSeq π k) = fun k ↦ 1 - (1 - cumControlProbSeq π k) := by
      ext k; ring
    rw [this]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1mP_zero
  have hinst_lim : Tendsto (fun k : ℕ ↦ instControlProbSeq π post k) atTop (𝓝 c) := by
    have heq : ∀ᶠ k in atTop, instControlProbSeq π post k =
        (1 - cumControlProbSeq π (k - 1)) * π k + cumControlProbSeq π (k - 1) * post k := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [instControlProbSeq_of_pos _ _ hk, instControlProb_def]
    rw [tendsto_congr' heq]
    have h1 : Tendsto (fun k : ℕ ↦ (1 - cumControlProbSeq π (k - 1)) * π k) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (h1mP_zero.comp (tendsto_sub_atTop_nat 1))
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hP := cumControlProbSeq_mem_Icc (k := k - 1) fun i hi ↦ hπ i (Finset.mem_Icc.mp hi).1
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hP.2) (hπ k hk).1)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hP.2) (hπ k hk).2
    have h2 : Tendsto (fun k : ℕ ↦ cumControlProbSeq π (k - 1) * post k) atTop (𝓝 c) := by
      simpa using (hP_one.comp (tendsto_sub_atTop_nat 1)).mul hpost_lim
    simpa using h1.add h2
  have hbdry_zero :
      Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 - cumControlProbSeq π (k - 1)) * π k) atTop (𝓝 0) := by
    have hlim_aux : Tendsto (fun k : ℕ ↦ (k : ℝ) * r_π ^ (k - 1 - K₀)) atTop (𝓝 0) := by
      have h := tendsto_nat_mul_pow_sub_zero (K₀ + 1) hrπ0 hrπ1
      have hsub : ∀ k : ℕ, k - (K₀ + 1) = k - 1 - K₀ := fun k ↦ by omega
      simpa only [hsub] using h
    refine squeeze_zero_norm' ?_ hlim_aux
    filter_upwards [eventually_ge_atTop (K₀ + 1)] with k hk
    have hP := h1mP_bound (k - 1) (by omega)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hP.1) (hπ k (by omega)).1)]
    calc
      (k : ℝ) * (1 - cumControlProbSeq π (k - 1)) * π k
        ≤ (k : ℝ) * r_π ^ (k - 1 - K₀) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP.2 (Nat.cast_nonneg k))
            (hπ k (by omega)).2 (hπ k (by omega)).1 (by positivity)
      _ = (k : ℝ) * r_π ^ (k - 1 - K₀) := mul_one _
  let term : ℕ → ℕ → ℝ := fun k τ ↦
    (τ : ℝ) * instControlProbSeq π post (k - τ) *
      (∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) * post k
  let num : ℕ → ℝ := fun k ↦ ∑ τ ∈ Finset.Icc 1 (k - 1), term k τ
  have hnum_lim : Tendsto num atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₁, hM₁_raw⟩ := eventually_atTop.mp
      (hpost_lim.eventually (Ici_mem_nhds (a := c / 2) (by linarith)))
    let M : ℕ := max M₁ 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hM_post : ∀ i, M ≤ i → c / 2 ≤ post i := fun i hi ↦
      hM₁_raw i (le_trans (le_max_left _ _) hi)
    let r₀ : ℝ := 1 - c / 2
    have hr₀0 : 0 ≤ r₀ := show 0 ≤ 1 - c / 2 by linarith
    have hr₀1 : r₀ < 1 := show 1 - c / 2 < 1 by linarith
    have h1mr₀ : 1 - r₀ = c / 2 := by dsimp only [r₀]; ring
    have htail_lim : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * r₀ ^ N / (1 - r₀) ^ 2)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * r₀ ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_nat_mul_pow_zero hr₀0 hr₀1).comp (tendsto_add_atTop_nat 1)
      have hdiv : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) * r₀ ^ (N + 1)) / (r₀ * (1 - r₀) ^ 2))
          atTop (𝓝 0) := by
        simpa using h1.div_const (r₀ * (1 - r₀) ^ 2)
      refine hdiv.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
      have hr₀_ne : r₀ ≠ 0 := show 1 - c / 2 ≠ 0 by linarith
      have h1r₀_ne : (1 - r₀) ^ 2 ≠ 0 := by rw [h1mr₀]; positivity
      rw [pow_succ]; field_simp [hr₀_ne, h1r₀_ne]
    have hpsum_lim :
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c)
          atTop (𝓝 1) := by
      have h1c0 : 0 ≤ 1 - c := sub_nonneg.mpr hc1.le
      have h1c1 : 1 - c < 1 := by linarith
      have hid : ∀ N : ℕ,
          (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c) =
            1 - ((N + 1 : ℕ) : ℝ) * (1 - c) ^ N + (N : ℝ) * (1 - c) ^ (N + 1) := by
        intro N
        have hg := geom_partial_sum_identity N (1 - c)
        have h11c : 1 - (1 - c) = c := by ring
        rw [h11c] at hg
        have hsum_eq :
            (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c) =
              c ^ 2 * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * (1 - c) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsum_eq, hg]
      simp_rw [hid]
      have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * (1 - c) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_nat_mul_pow_zero h1c0 h1c1).comp (tendsto_add_atTop_nat 1)
      have h1' : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * (1 - c) ^ N) atTop (𝓝 0) := by
        have h1c_ne : 1 - c ≠ 0 := by linarith
        have h1d := h1.div_const (1 - c)
        rw [zero_div] at h1d
        refine h1d.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
        dsimp only; rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ h1c_ne]
      have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 - c) ^ (N + 1)) atTop (𝓝 0) := by
        have h2m := (tendsto_nat_mul_pow_zero h1c0 h1c1).mul_const (1 - c)
        rw [zero_mul] at h2m
        refine h2m.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
        dsimp only; rw [pow_succ, mul_assoc]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1').add h2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (htail_lim.eventually (Iio_mem_nhds (a := ε / 4) (by linarith)))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hpsum_lim (ε / 4) (by linarith)
    let N : ℕ := max (max N₁ N₂) 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hN_tail : ((N + 1 : ℕ) : ℝ) * r₀ ^ N / (1 - r₀) ^ 2 < ε / 4 :=
      hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
    have hN_psum :
        dist (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c) 1 < ε / 4 :=
      hN₂ N (le_trans (le_max_right _ _) (le_max_left _ _))
    let headSum : ℕ → ℝ := fun k ↦
      ∑ m ∈ Finset.range N,
        ((m + 1 : ℕ) : ℝ) * instControlProbSeq π post (k - (m + 1)) *
          (∏ d ∈ Finset.range m, (1 - post (k - 1 - d))) * post k
    have hhead_lim : Tendsto headSum atTop
        (𝓝 (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c)) := by
      refine tendsto_finset_sum_real (Finset.range N) _ _ fun m _ ↦ ?_
      have h1 : Tendsto (fun k : ℕ ↦ instControlProbSeq π post (k - (m + 1))) atTop (𝓝 c) :=
        hinst_lim.comp (tendsto_sub_atTop_nat (m + 1))
      have h2 : Tendsto (fun k : ℕ ↦ ∏ d ∈ Finset.range m, (1 - post (k - 1 - d)))
          atTop (𝓝 ((1 - c) ^ m)) := by
        have hprod :
            Tendsto (fun k : ℕ ↦ ∏ d ∈ Finset.range m, (1 - post (k - 1 - d)))
              atTop (𝓝 (∏ _ ∈ Finset.range m, (1 - c))) :=
          tendsto_finset_prod_real (Finset.range m) _ _ fun d _ ↦ by
            have hd : (fun k : ℕ ↦ 1 - post (k - 1 - d)) =
                fun k : ℕ ↦ 1 - post (k - (d + 1)) := by
              ext k; rw [Nat.sub_sub, add_comm 1 d]
            rw [hd]
            exact tendsto_const_nhds.sub (hpost_lim.comp (tendsto_sub_atTop_nat (d + 1)))
        simpa [Finset.prod_const] using hprod
      simpa [mul_assoc] using
        ((tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ))).mul (h1.mul (h2.mul hpost_lim)))
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 4) (by linarith)
    have hlag_lim :
        Tendsto (fun k : ℕ ↦ (M : ℝ) * (k : ℝ) * r₀ ^ (k - 1 - M)) atTop (𝓝 0) := by
      have h := tendsto_nat_mul_pow_sub_zero (M + 1) hr₀0 hr₀1
      have hsub : ∀ k : ℕ, k - (M + 1) = k - 1 - M := fun k ↦ by omega
      have h' : Tendsto (fun k : ℕ ↦ (k : ℝ) * r₀ ^ (k - 1 - M)) atTop (𝓝 0) := by
        simpa only [hsub] using h
      simpa [mul_assoc] using (tendsto_const_nhds (x := (M : ℝ))).mul h'
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      (hlag_lim.eventually (Iio_mem_nhds (a := ε / 4) (by linarith)))
    refine ⟨max (max K₁ K₂) (N + M + 2), fun k hk ↦ ?_⟩
    have hk1 : K₁ ≤ k := le_trans (le_max_left K₁ K₂) (le_trans (le_max_left _ _) hk)
    have hk2 : K₂ ≤ k := le_trans (le_max_right K₁ K₂) (le_trans (le_max_left _ _) hk)
    have hk3 : N + M + 2 ≤ k := le_trans (le_max_right _ _) hk
    have hNk : N + 1 ≤ k - 1 := by dsimp only [N] at hk3; omega
    have hsplit_num : num k = headSum k + ∑ τ ∈ Finset.Icc (N + 1) (k - 1), term k τ := by
      dsimp only [num, headSum, term]
      have hIcc : Finset.Icc 1 (k - 1) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (k - 1) := by
        ext τ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (k - 1)) := by
        rw [Finset.disjoint_left]; intro τ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisj]; congr 1
      refine Finset.sum_bij (fun τ _ ↦ τ - 1)
        (fun τ hτ ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hτ; omega))
        (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ by rw [Finset.mem_Icc] at hτ₁ hτ₂; omega)
        (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr
          ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
        (fun τ hτ ↦ ?_)
      rw [Finset.mem_Icc] at hτ
      have hτ1 : τ - 1 + 1 = τ := by omega
      rw [hτ1]; congr 2
      refine Finset.prod_bij (fun i _ ↦ k - 1 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun d hd ↦ ⟨k - 1 - d, Finset.mem_Icc.mpr
          ⟨by rw [Finset.mem_range] at hd; omega, by omega⟩,
          by rw [Finset.mem_range] at hd; omega⟩)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [show k - 1 - (k - 1 - i) = i by omega])
    let tailSum := ∑ τ ∈ Finset.Icc (N + 1) (k - 1), term k τ
    have htail_nonneg : 0 ≤ tailSum := by
      refine Finset.sum_nonneg fun τ hτ ↦ ?_
      rw [Finset.mem_Icc] at hτ
      have hI := instControlProbSeq_mem_Icc (k := k - τ)
        (fun i hi ↦ hπ i (Finset.mem_Icc.mp hi).1) (fun i hi ↦ hpost i (Finset.mem_Icc.mp hi).1)
      have hprod : 0 ≤ ∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i) :=
        Finset.prod_nonneg fun i hi ↦
          sub_nonneg.mpr (hpost i (by have := (Finset.mem_Icc.mp hi).1; omega)).2
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg τ) hI.1) hprod)
        (hpost k (by omega)).1
    have htail_le : tailSum < ε / 2 := by
      have hsplit_t : tailSum =
          (∑ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ τ ≤ k - M), term k τ) +
          (∑ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ ¬(τ ≤ k - M)), term k τ) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hpart1 :
          (∑ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ τ ≤ k - M), term k τ) < ε / 4 := by
        have hle_sum :
            (∑ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ τ ≤ k - M), term k τ) ≤
            ∑ m ∈ Finset.Icc N (k - 2), ((m + 1 : ℕ) : ℝ) * r₀ ^ m := by
          have hterm_le :
              ∀ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ τ ≤ k - M),
                term k τ ≤ (τ : ℝ) * r₀ ^ (τ - 1) := by
            intro τ hτ
            rcases Finset.mem_filter.mp hτ with ⟨hτ_rng, hτ_small⟩
            rw [Finset.mem_Icc] at hτ_rng
            have hI := instControlProbSeq_mem_Icc (k := k - τ)
              (fun i hi ↦ hπ i (Finset.mem_Icc.mp hi).1)
              (fun i hi ↦ hpost i (Finset.mem_Icc.mp hi).1)
            have hprod_le : (∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) ≤
                r₀ ^ (τ - 1) := by
              have h := prod_one_sub_le_pow (s := Finset.Icc (k - τ + 1) (k - 1)) (f := post)
                (r := r₀)
                (fun i hi ↦ (hpost i (by have := (Finset.mem_Icc.mp hi).1; omega)).2)
                (fun i hi ↦ by
                  have := hM_post i (by have := (Finset.mem_Icc.mp hi).1; omega)
                  dsimp only [r₀]; linarith)
              have hcard : (Finset.Icc (k - τ + 1) (k - 1)).card = τ - 1 := by
                simp only [Nat.card_Icc]; omega
              rwa [hcard] at h
            have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i) :=
              Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hpost i (by
                have := (Finset.mem_Icc.mp hi).1; omega)).2
            have hpk_bnd := hpost k (by omega)
            dsimp only [term]
            calc
              (τ : ℝ) * instControlProbSeq π post (k - τ) *
                  (∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) * post k
                ≤ (τ : ℝ) * 1 * r₀ ^ (τ - 1) * 1 := by
                  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hI.2 (Nat.cast_nonneg τ))
                    hprod_le hprod_nonneg (by positivity)) hpk_bnd.2 hpk_bnd.1 (by positivity)
              _ = (τ : ℝ) * r₀ ^ (τ - 1) := by ring
          calc
            (∑ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ τ ≤ k - M), term k τ)
              ≤ ∑ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ τ ≤ k - M),
                  (τ : ℝ) * r₀ ^ (τ - 1) := Finset.sum_le_sum hterm_le
            _ ≤ ∑ τ ∈ Finset.Icc (N + 1) (k - 1), (τ : ℝ) * r₀ ^ (τ - 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun τ _ _ ↦ by positivity)
            _ = ∑ m ∈ Finset.Icc N (k - 2), ((m + 1 : ℕ) : ℝ) * r₀ ^ m :=
                Finset.sum_bij (fun τ _ ↦ τ - 1)
                  (fun τ hτ ↦ by rw [Finset.mem_Icc] at hτ ⊢; omega)
                  (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ by rw [Finset.mem_Icc] at hτ₁ hτ₂; omega)
                  (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr
                    ⟨by rw [Finset.mem_Icc] at hm; omega,
                     by rw [Finset.mem_Icc] at hm; omega⟩, by omega⟩)
                  (fun τ hτ ↦ by rw [Finset.mem_Icc] at hτ; rw [show τ - 1 + 1 = τ by omega])
        exact lt_of_le_of_lt (hle_sum.trans (geom_tail_sum_bound (by omega) hr₀0 hr₀1)) hN_tail
      have hpart2 :
          (∑ τ ∈ (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ ¬(τ ≤ k - M)), term k τ) < ε / 4 := by
        let S₂ := (Finset.Icc (N + 1) (k - 1)).filter (fun τ ↦ ¬(τ ≤ k - M))
        have hS₂_sub : S₂ ⊆ Finset.Icc (k - M + 1) (k - 1) := by
          intro τ hτ; rcases Finset.mem_filter.mp hτ with ⟨hτ_rng, hτ_gt⟩
          rw [Finset.mem_Icc] at hτ_rng ⊢; omega
        have hS₂_card : (S₂.card : ℝ) ≤ (M : ℝ) := by
          have hle : S₂.card ≤ (Finset.Icc (k - M + 1) (k - 1)).card := Finset.card_le_card hS₂_sub
          have hcard : (Finset.Icc (k - M + 1) (k - 1)).card = M - 1 := by simp; omega
          exact_mod_cast (hle.trans (by omega : (Finset.Icc (k - M + 1) (k - 1)).card ≤ M))
        have hterm2_le : ∀ τ ∈ S₂, term k τ ≤ (k : ℝ) * r₀ ^ (k - 1 - M) := by
          intro τ hτ
          have hτ_mem := hS₂_sub hτ; rw [Finset.mem_Icc] at hτ_mem
          have hI := instControlProbSeq_mem_Icc (k := k - τ)
            (fun i hi ↦ hπ i (Finset.mem_Icc.mp hi).1)
            (fun i hi ↦ hpost i (Finset.mem_Icc.mp hi).1)
          have hIcc_split : Finset.Icc (k - τ + 1) (k - 1) =
              Finset.Icc (k - τ + 1) M ∪ Finset.Icc (M + 1) (k - 1) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hIcc_disj : Disjoint (Finset.Icc (k - τ + 1) M) (Finset.Icc (M + 1) (k - 1)) := by
            rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have hprod_le : (∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i)) ≤
              r₀ ^ (k - 1 - M) := by
            rw [hIcc_split, Finset.prod_union hIcc_disj]
            have h1 : (∏ i ∈ Finset.Icc (k - τ + 1) M, (1 - post i)) ≤ 1 := by
              have h := prod_one_sub_le_pow (s := Finset.Icc (k - τ + 1) M) (f := post) (r := 1)
                (fun i hi ↦ (hpost i (by have := (Finset.mem_Icc.mp hi).1; omega)).2)
                (fun i hi ↦ sub_le_self _
                  (hpost i (by have := (Finset.mem_Icc.mp hi).1; omega)).1)
              simpa using h
            have h2 : (∏ i ∈ Finset.Icc (M + 1) (k - 1), (1 - post i)) ≤ r₀ ^ (k - 1 - M) := by
              have h := prod_one_sub_le_pow (s := Finset.Icc (M + 1) (k - 1)) (f := post) (r := r₀)
                (fun i hi ↦ (hpost i (by have := (Finset.mem_Icc.mp hi).1; omega)).2)
                (fun i hi ↦ by
                  have := hM_post i (by have := (Finset.mem_Icc.mp hi).1; omega)
                  dsimp only [r₀]; linarith)
              have hcard : (Finset.Icc (M + 1) (k - 1)).card = k - 1 - M := by
                simp only [Nat.card_Icc]; omega
              rwa [hcard] at h
            exact (mul_le_mul h1 h2
              (Finset.prod_nonneg fun i hi ↦
                sub_nonneg.mpr (hpost i (by have := (Finset.mem_Icc.mp hi).1; omega)).2)
              zero_le_one).trans_eq (one_mul _)
          have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Icc (k - τ + 1) (k - 1), (1 - post i) :=
            Finset.prod_nonneg fun i hi ↦
              sub_nonneg.mpr (hpost i (by have := (Finset.mem_Icc.mp hi).1; omega)).2
          have hpk_bnd := hpost k (by omega)
          have hτk : (τ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : τ ≤ k)
          dsimp only [term]
          exact (mul_le_mul (mul_le_mul (mul_le_mul hτk hI.2 hI.1 (Nat.cast_nonneg k))
            hprod_le hprod_nonneg (by positivity)) hpk_bnd.2 hpk_bnd.1 (by positivity)).trans_eq
            (by ring)
        have hsum_le : (∑ τ ∈ S₂, term k τ) ≤ (M : ℝ) * (k : ℝ) * r₀ ^ (k - 1 - M) := by
          have h1 : (∑ τ ∈ S₂, term k τ) ≤ (S₂.card : ℝ) * ((k : ℝ) * r₀ ^ (k - 1 - M)) := by
            simpa using Finset.sum_le_sum hterm2_le
          exact h1.trans ((mul_le_mul_of_nonneg_right hS₂_card (by positivity)).trans_eq (by ring))
        exact lt_of_le_of_lt hsum_le (hK₂ k hk2)
      linarith
    have hh1 := hK₁ k hk1
    rw [Real.dist_eq] at hh1 hN_psum ⊢
    rw [hsplit_num]
    have htri : |headSum k + tailSum - 1| ≤
        |headSum k - ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c| +
        |(∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c) - 1| + tailSum := by
      let S₀ := ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c * (1 - c) ^ m * c
      change |headSum k + tailSum - 1| ≤ |headSum k - S₀| + |S₀ - 1| + tailSum
      have h1 : headSum k + tailSum - 1 = ((headSum k - S₀) + (S₀ - 1)) + tailSum := by ring
      rw [h1]
      linarith [abs_add_le ((headSum k - S₀) + (S₀ - 1)) tailSum,
        abs_add_le (headSum k - S₀) (S₀ - 1), abs_of_nonneg htail_nonneg]
    linarith
  have hratio_eq : ∀ᶠ k in atTop, repairedExpectedPeakControlLatency π post k =
      (num k + (k : ℝ) * (1 - cumControlProbSeq π (k - 1)) * π k) /
        instControlProbSeq π post k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [repairedExpectedPeakControlLatency_def]
    have hIcc_split : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext τ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc_split, Finset.sum_insert hnot]
    have hk_term : (k : ℝ) * repairedPeakControlPMF π post k k =
        ((k : ℝ) * (1 - cumControlProbSeq π (k - 1)) * π k) / instControlProbSeq π post k := by
      rw [repairedPeakControlPMF_def, repairedPeakControlJointProb_def]
      simp only [↓reduceIte]; ring
    have hrest_sum :
        (∑ τ ∈ Finset.Icc 1 (k - 1), (τ : ℝ) * repairedPeakControlPMF π post k τ) =
          num k / instControlProbSeq π post k := by
      dsimp only [num, term]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [Finset.mem_Icc] at hτ
      have hne : τ ≠ k := by omega
      rw [repairedPeakControlPMF_def, repairedPeakControlJointProb_def]
      simp only [hne, ↓reduceIte]; ring
    rw [hk_term, hrest_sum, add_comm, ← add_div]
  rw [tendsto_congr' hratio_eq]
  have hdiv := (hnum_lim.add hbdry_zero).div hinst_lim hc0.ne'
  rw [add_zero] at hdiv
  exact hdiv

end PeakControlLatencyAndSteadyState

end Papers.arxiv_2605_28399
