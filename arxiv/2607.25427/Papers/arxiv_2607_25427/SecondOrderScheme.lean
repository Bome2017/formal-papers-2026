module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2607_25427.AuxiliaryDefs

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Second-Order NMQSD Scheme and Retained-Memory Consistency

Formalization of Section 3.3.1 and Appendix D of Zhenning Cai and Quanhui Zhu, *A General First- and
Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion* (`arXiv:2607.25427v1`),
under standard Lean axioms. For the diagrammatic Algorithm `\ref{alg:second_order_nmqsd}`
implementation and Appendix E example, see `Papers.arxiv_2607_25427.SecondOrderDiagram`.

## Main declarations

* `Papers.arxiv_2607_25427.midpointTime`, `Papers.arxiv_2607_25427.isFullSecondOrderConfig`,
  `Papers.arxiv_2607_25427.isDistinctSecondOrderConfig`,
  `Papers.arxiv_2607_25427.isRetainedSecondOrderConfig`,
  `Papers.arxiv_2607_25427.isRetainedSecondOrderConfig_iff_distinct_or_pair`.
* `Papers.arxiv_2607_25427.distinctSecondOrderFinset`,
  `Papers.arxiv_2607_25427.retainedSecondOrderFinset`,
  `Papers.arxiv_2607_25427.retainedSecondOrderFinset_zero_eq`,
  `Papers.arxiv_2607_25427.retainedSecondOrderFinset_one_eq`,
  `Papers.arxiv_2607_25427.distinctLevelFinset`,
  `Papers.arxiv_2607_25427.retainedLevelFinset`,
  `Papers.arxiv_2607_25427.halfStepPropagator`,
  `Papers.arxiv_2607_25427.norm_halfStepPropagator_apply_le`.
* `Papers.arxiv_2607_25427.secondOrderFullMemoryOp`,
  `Papers.arxiv_2607_25427.secondOrderRetainedMemoryOp`,
  `Papers.arxiv_2607_25427.secondOrderFullMemoryOp_eq_retained_of_distinct`,
  `Papers.arxiv_2607_25427.fullSecondOrderState`,
  `Papers.arxiv_2607_25427.fullSecondOrderMidState`,
  `Papers.arxiv_2607_25427.retainedSecondOrderState`,
  `Papers.arxiv_2607_25427.retainedSecondOrderMidState`.
* `Papers.arxiv_2607_25427.fullSecondOrderMidState_level_bound`,
  `Papers.arxiv_2607_25427.thm_second_order_retained_memory_consistency`.

## Source correspondence

* Section 3.3.1 (`\eqref{eq:second_order_strang_splitting}`--
  `\eqref{eq:second_order_update_summary}`,
  Theorem `\ref{thm:second_order_retained_memory_consistency}`):
  `midpointTime` through `thm_second_order_retained_memory_consistency`.
* Appendix D:
  `fullSecondOrderMidState_level_bound`, `thm_second_order_retained_memory_consistency`.

## Formalization notes

None in this module; see `Papers/arxiv_2607_25427/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2607_25427.SecondOrderDiagram` for Appendix E.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2607_25427

private lemma if_true_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.2 fun h ↦ absurd hp h

private lemma if_false_eq {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.2 fun h ↦ absurd h hp

/-! ### Part 1: Midpoint Grid, Configuration Sets, and Half-Step Propagators -/

/-- Midpoint grid node `t_{j + 1/2} = (j + 1/2) \tau` for the second-order NMQSD scheme. -/
def midpointTime (τ : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) * τ

/-- Unapplied unfolding equation for `midpointTime`. -/
theorem midpointTime_def : midpointTime = fun (τ : ℝ) (j : ℕ) ↦ ((j : ℝ) + 1 / 2) * τ := by
  unfold midpointTime; rfl

@[simp] theorem midpointTime_apply (τ : ℝ) (j : ℕ) :
    midpointTime τ j = ((j : ℝ) + 1 / 2) * τ := by unfold midpointTime; rfl

private lemma step_le_horizon {τ T : ℝ} {N n : ℕ} (hτ : 0 ≤ τ) (hNT : (N : ℝ) * τ ≤ T)
    (hn : n < N) : τ ≤ T ∧ ((n + 1 : ℕ) : ℝ) * τ ≤ T := by
  have hn1T : ((n + 1 : ℕ) : ℝ) * τ ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hτ).trans hNT
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  exact ⟨(one_mul τ).symm.le.trans ((mul_le_mul_of_nonneg_right h1 hτ).trans hn1T), hn1T⟩

/-- Every midpoint time `t_{j + 1/2}` with `j \le n` and `n < N` lies in `[0, T]` whenever
`0 \le \tau` and `N \tau \le T`. -/
theorem midpointTime_mem_Icc {τ T : ℝ} {N n j : ℕ} (hτ : 0 ≤ τ) (hNT : (N : ℝ) * τ ≤ T)
    (hn : n < N) (hj : j ≤ n) : midpointTime τ j ∈ Set.Icc 0 T := by
  rw [midpointTime_apply]
  have hjn : (j : ℝ) + 1 / 2 ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hj; push_cast; linarith
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right hjn hτ).trans (step_le_horizon hτ hNT hn).2⟩

/-- Admissibility predicate for full discrete second-order configurations supported on
`\mathcal{I}_n^{[2]} = \{t_{1/2}, \dots, t_{n - 1/2}\}`. -/
def isFullSecondOrderConfig (n : ℕ) (σ : Multiset ℕ) : Prop := ∀ j ∈ σ, j < n

@[simp] theorem isFullSecondOrderConfig_iff (n : ℕ) (σ : Multiset ℕ) :
    isFullSecondOrderConfig n σ ↔ ∀ j ∈ σ, j < n := by unfold isFullSecondOrderConfig; rfl

instance instDecidableIsFullSecondOrderConfig (n : ℕ) (σ : Multiset ℕ) :
    Decidable (isFullSecondOrderConfig n σ) :=
  decidable_of_iff (∀ j ∈ σ, j < n) (isFullSecondOrderConfig_iff n σ).symm

theorem isFullSecondOrderConfig_zero {σ : Multiset ℕ} :
    isFullSecondOrderConfig 0 σ ↔ σ = 0 := by
  rw [isFullSecondOrderConfig_iff, Multiset.eq_zero_iff_forall_notMem]
  exact ⟨fun h j hj ↦ Nat.not_lt_zero j (h j hj), fun h j hj ↦ absurd hj (h j)⟩

/-- Distinct-label configuration predicate `\sigma \in \mathcal{C}_n^{[2]}`. -/
def isDistinctSecondOrderConfig (n : ℕ) (σ : Multiset ℕ) : Prop := σ.Nodup ∧ ∀ j ∈ σ, j < n

@[simp] theorem isDistinctSecondOrderConfig_iff (n : ℕ) (σ : Multiset ℕ) :
    isDistinctSecondOrderConfig n σ ↔ σ.Nodup ∧ ∀ j ∈ σ, j < n := by
  unfold isDistinctSecondOrderConfig; rfl

instance instDecidableIsDistinctSecondOrderConfig (n : ℕ) (σ : Multiset ℕ) :
    Decidable (isDistinctSecondOrderConfig n σ) :=
  decidable_of_iff (σ.Nodup ∧ ∀ j ∈ σ, j < n) (isDistinctSecondOrderConfig_iff n σ).symm

/-- Retained second-order configuration predicate `\sigma \in \mathcal{D}_n^{[2]}`
(`\eqref{eq:second_order_configuration_set}`). -/
def isRetainedSecondOrderConfig (n : ℕ) (σ : Multiset ℕ) : Prop :=
  (∀ j ∈ σ, j < n) ∧ (∀ j, σ.count j ≤ 2) ∧
    (σ.toFinset.filter fun j ↦ σ.count j = 2).card ≤ 1

@[simp] theorem isRetainedSecondOrderConfig_iff (n : ℕ) (σ : Multiset ℕ) :
    isRetainedSecondOrderConfig n σ ↔
      (∀ j ∈ σ, j < n) ∧ (∀ j, σ.count j ≤ 2) ∧
        (σ.toFinset.filter fun j ↦ σ.count j = 2).card ≤ 1 := by
  unfold isRetainedSecondOrderConfig; rfl

/-- Equivalence between the multiplicity characterization of `\mathcal{D}_n^{[2]}` and the
decomposition `\mathcal{C}_n^{[2]} \cup \{\eta \cup (s, s) : \eta \in \mathcal{C}_n^{[2]},
s \in \mathcal{I}_n^{[2]}, s \notin \eta\}` (`\eqref{eq:second_order_configuration_set}`). -/
theorem isRetainedSecondOrderConfig_iff_distinct_or_pair (n : ℕ) (σ : Multiset ℕ) :
    isRetainedSecondOrderConfig n σ ↔
      isDistinctSecondOrderConfig n σ ∨
        ∃ (η : Multiset ℕ) (s : ℕ),
          isDistinctSecondOrderConfig n η ∧ s < n ∧ s ∉ η ∧ σ = s ::ₘ s ::ₘ η := by
  rw [isRetainedSecondOrderConfig_iff, isDistinctSecondOrderConfig_iff]
  constructor
  · rintro ⟨hlt, hle2, hcard⟩
    have hmem2 : ∀ j, 1 < σ.count j → j ∈ σ.toFinset.filter (fun i ↦ σ.count i = 2) :=
      fun j hgt ↦ Finset.mem_filter.2
        ⟨Multiset.mem_toFinset.2 (Multiset.count_pos.1 (by omega)), by have := hle2 j; omega⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
    · refine Or.inl ⟨Multiset.nodup_iff_count_le_one.2 fun j ↦ ?_, hlt⟩
      by_contra hgt
      exact Finset.notMem_empty j (Finset.card_eq_zero.1 h0 ▸ hmem2 j (by omega))
    · obtain ⟨s, hsS⟩ := Finset.card_eq_one.1 h1
      obtain ⟨hs_in, hs_cnt⟩ := Finset.mem_filter.1 (hsS ▸ Finset.mem_singleton_self s)
      have hs1 : s ∈ σ := Multiset.mem_toFinset.1 hs_in
      have hs2 : s ∈ σ.erase s :=
        Multiset.count_pos.1 (by rw [Multiset.count_erase_self, hs_cnt]; omega)
      let η := (σ.erase s).erase s
      have hs_not : s ∉ η := Multiset.count_eq_zero.1
        (by rw [Multiset.count_erase_self, Multiset.count_erase_self, hs_cnt])
      refine Or.inr ⟨η, s, ⟨Multiset.nodup_iff_count_le_one.2 fun j ↦ ?_, fun j hj ↦
          hlt j (Multiset.mem_of_le ((Multiset.erase_le _ _).trans (Multiset.erase_le _ _)) hj)⟩,
        hlt s hs1, hs_not, by rw [Multiset.cons_erase hs2, Multiset.cons_erase hs1]⟩
      rcases eq_or_ne j s with rfl | hjs
      · rw [Multiset.count_eq_zero.2 hs_not]; omega
      · rw [Multiset.count_erase_of_ne hjs, Multiset.count_erase_of_ne hjs]
        by_contra hgt
        exact hjs (Finset.mem_singleton.1 (hsS ▸ hmem2 j (by omega)))
  · rintro (⟨hnd, hlt⟩ | ⟨η, s, ⟨hη_nd, hη_lt⟩, hs_lt, hs_not, rfl⟩)
    · refine ⟨hlt, fun j ↦ (Multiset.nodup_iff_count_le_one.1 hnd j).trans (by omega), ?_⟩
      rw [Finset.filter_eq_empty_iff.2 fun j _ ↦ by
        have := Multiset.nodup_iff_count_le_one.1 hnd j; omega, Finset.card_empty]; omega
    · have hcnt : ∀ j ≠ s, (s ::ₘ s ::ₘ η).count j ≤ 1 := fun j hjs ↦ by
        rw [Multiset.count_cons_of_ne hjs, Multiset.count_cons_of_ne hjs]
        exact Multiset.nodup_iff_count_le_one.1 hη_nd j
      refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, (Finset.card_le_card (t := {s}) fun j hj ↦ ?_).trans
          (by simp)⟩
      · simp only [Multiset.mem_cons] at hj
        rcases hj with rfl | rfl | hj2 <;> [exact hs_lt; exact hs_lt; exact hη_lt j hj2]
      · rcases eq_or_ne j s with rfl | hjs
        · rw [Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_eq_zero.2 hs_not]
        · exact (hcnt j hjs).trans (by omega)
      · rw [Finset.mem_singleton]; by_contra hjs
        have := (Finset.mem_filter.1 hj).2; have := hcnt j hjs; omega

/-- Every retained configuration is a full second-order configuration. -/
theorem isRetainedSecondOrderConfig_to_full {n : ℕ} {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig n σ) : isFullSecondOrderConfig n σ :=
  (isFullSecondOrderConfig_iff n σ).2 ((isRetainedSecondOrderConfig_iff n σ).1 hσ).1

/-- Monotonicity of `isRetainedSecondOrderConfig` in the time-step horizon. -/
theorem isRetainedSecondOrderConfig_mono {m n : ℕ} (hmn : m ≤ n) {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig m σ) : isRetainedSecondOrderConfig n σ := by
  rw [isRetainedSecondOrderConfig_iff] at hσ ⊢
  exact ⟨fun j hj ↦ (hσ.1 j hj).trans_le hmn, hσ.2.1, hσ.2.2⟩

/-- Key structural closure (`\eqref{eq:proof_second_order_defect_vanishes_distinct}`): inserting
any `j \le n` into `\sigma \in \mathcal{C}_{n+1}^{[2]}` yields `j ::ₘ \sigma \in
\mathcal{D}_{n+1}^{[2]}`. -/
theorem isRetainedSecondOrderConfig_cons_of_distinct {n j : ℕ} {σ : Multiset ℕ}
    (hσ : isDistinctSecondOrderConfig (n + 1) σ) (hj : j ≤ n) :
    isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ) := by
  rw [isDistinctSecondOrderConfig_iff] at hσ
  rw [isRetainedSecondOrderConfig_iff_distinct_or_pair]
  have hj_lt : j < n + 1 := Nat.lt_succ_of_le hj
  by_cases hmem : j ∈ σ
  · exact Or.inr ⟨σ.erase j, j, isDistinctSecondOrderConfig_iff _ _ |>.2 ⟨hσ.1.erase j,
      fun x hx ↦ hσ.2 x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)⟩, hj_lt,
      fun hx ↦ (Multiset.nodup_cons.1 ((Multiset.cons_erase hmem).symm ▸ hσ.1)).1 hx,
      (Multiset.cons_erase hmem).symm ▸ rfl⟩
  · refine Or.inl (isDistinctSecondOrderConfig_iff _ _ |>.2 ⟨Multiset.nodup_cons.2 ⟨hmem, hσ.1⟩,
      fun x hx ↦ ?_⟩)
    rcases Multiset.mem_cons.1 hx with rfl | hx' <;> [exact hj_lt; exact hσ.2 x hx']

/-- Inserting a fresh label `j < n + 1` with `j \notin \sigma` into `\sigma \in
\mathcal{D}_{n+1}^{[2]}` preserves membership in `\mathcal{D}_{n+1}^{[2]}`. -/
theorem isRetainedSecondOrderConfig_cons_of_notMem {n j : ℕ} {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig (n + 1) σ) (hj : j < n + 1) (hnot : j ∉ σ) :
    isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ) := by
  rw [isRetainedSecondOrderConfig_iff] at hσ ⊢
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, (Finset.card_le_card fun x hx ↦ ?_).trans hσ.2.2⟩
  · rcases Multiset.mem_cons.1 hx with rfl | hx' <;> [exact hj; exact hσ.1 x hx']
  · rcases eq_or_ne x j with rfl | hxj
    · rw [Multiset.count_cons_self, Multiset.count_eq_zero.2 hnot]; decide
    · rw [Multiset.count_cons_of_ne hxj]; exact hσ.2.1 x
  · obtain ⟨hx_in, hx_cnt⟩ := Finset.mem_filter.1 hx
    have hxj : x ≠ j := fun h ↦ by
      rw [h, Multiset.count_cons_self, Multiset.count_eq_zero.2 hnot] at hx_cnt; omega
    rw [Multiset.count_cons_of_ne hxj] at hx_cnt
    exact Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (Multiset.count_pos.1 (by omega)), hx_cnt⟩

/-- Single insertion of `n` into `\sigma \in \mathcal{D}_n^{[2]}` yields a retained configuration
in `\mathcal{D}_{n+1}^{[2]}`. -/
theorem isRetainedSecondOrderConfig_cons_self {n : ℕ} {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig n σ) :
    isRetainedSecondOrderConfig (n + 1) (n ::ₘ σ) :=
  isRetainedSecondOrderConfig_cons_of_notMem
    (isRetainedSecondOrderConfig_mono (Nat.le_succ n) hσ) (Nat.lt_succ_self n)
    fun hn ↦ ((isRetainedSecondOrderConfig_iff n σ |>.1 hσ).1 n hn).ne rfl

/-- Finite enumeration of `\mathcal{C}_n^{[2]}` as a `Finset (Multiset ℕ)`. -/
def distinctSecondOrderFinset (n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.range n).powerset.map ⟨Finset.val, Finset.val_injective⟩

/-- Unapplied unfolding equation for `distinctSecondOrderFinset`. -/
theorem distinctSecondOrderFinset_def : distinctSecondOrderFinset =
    fun n ↦ (Finset.range n).powerset.map ⟨Finset.val, Finset.val_injective⟩ := by
  unfold distinctSecondOrderFinset; rfl

@[simp] theorem mem_distinctSecondOrderFinset {n : ℕ} {σ : Multiset ℕ} :
    σ ∈ distinctSecondOrderFinset n ↔ isDistinctSecondOrderConfig n σ := by
  unfold distinctSecondOrderFinset; rw [Finset.mem_map, isDistinctSecondOrderConfig_iff]
  exact ⟨fun ⟨S, hS, h⟩ ↦ h ▸ ⟨S.nodup, fun j hj ↦
      Finset.mem_range.1 (Finset.mem_powerset.1 hS hj)⟩,
    fun ⟨hnd, hlt⟩ ↦ ⟨⟨σ, hnd⟩,
      Finset.mem_powerset.2 fun j hj ↦ Finset.mem_range.2 (hlt j hj), rfl⟩⟩

/-- Finite enumeration of `\mathcal{D}_n^{[2]}` as a `Finset (Multiset ℕ)`. -/
def retainedSecondOrderFinset (n : ℕ) : Finset (Multiset ℕ) :=
  distinctSecondOrderFinset n ∪ (distinctSecondOrderFinset n).biUnion fun η ↦
    ((Finset.range n).filter (· ∉ η)).image fun s ↦ s ::ₘ s ::ₘ η

/-- Unapplied unfolding equation for `retainedSecondOrderFinset`. -/
theorem retainedSecondOrderFinset_def : retainedSecondOrderFinset = fun n ↦
    distinctSecondOrderFinset n ∪ (distinctSecondOrderFinset n).biUnion fun η ↦
      ((Finset.range n).filter (· ∉ η)).image fun s ↦ s ::ₘ s ::ₘ η := by
  unfold retainedSecondOrderFinset; rfl

@[simp] theorem mem_retainedSecondOrderFinset {n : ℕ} {σ : Multiset ℕ} :
    σ ∈ retainedSecondOrderFinset n ↔ isRetainedSecondOrderConfig n σ := by
  unfold retainedSecondOrderFinset
  rw [Finset.mem_union, mem_distinctSecondOrderFinset, Finset.mem_biUnion,
    isRetainedSecondOrderConfig_iff_distinct_or_pair]
  refine or_congr Iff.rfl ⟨fun ⟨η, hη, hs⟩ ↦ ?_, fun ⟨η, s, hη, hs_lt, hs_not, hσ⟩ ↦
    ⟨η, mem_distinctSecondOrderFinset.2 hη,
      Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hs_lt, hs_not⟩, hσ.symm⟩⟩⟩
  rcases Finset.mem_image.1 hs with ⟨s, hs_f, rfl⟩; have hs := Finset.mem_filter.1 hs_f
  exact ⟨η, s, mem_distinctSecondOrderFinset.1 hη, Finset.mem_range.1 hs.1, hs.2, rfl⟩

instance instDecidableIsRetainedSecondOrderConfig (n : ℕ) (σ : Multiset ℕ) :
    Decidable (isRetainedSecondOrderConfig n σ) :=
  decidable_of_iff (σ ∈ retainedSecondOrderFinset n) mem_retainedSecondOrderFinset

/-- Level-`k` retained configuration finset `\Sigma_n^{(k)}` (`doc_arxiv.tex:3012`). -/
def retainedLevelFinset (n k : ℕ) : Finset (Multiset ℕ) :=
  (retainedSecondOrderFinset n).filter fun σ ↦ σ.card = k

/-- Unapplied unfolding equation for `retainedLevelFinset`. -/
theorem retainedLevelFinset_def :
    retainedLevelFinset = fun n k ↦ (retainedSecondOrderFinset n).filter fun σ ↦ σ.card = k := by
  unfold retainedLevelFinset; rfl

@[simp] theorem mem_retainedLevelFinset {n k : ℕ} {σ : Multiset ℕ} :
    σ ∈ retainedLevelFinset n k ↔ isRetainedSecondOrderConfig n σ ∧ σ.card = k := by
  unfold retainedLevelFinset; rw [Finset.mem_filter, mem_retainedSecondOrderFinset]

/-- Level-`k` distinct configuration finset `\Gamma_n^{(k)}` (`doc_arxiv.tex:3014`). -/
def distinctLevelFinset (n k : ℕ) : Finset (Multiset ℕ) :=
  (distinctSecondOrderFinset n).filter fun σ ↦ σ.card = k

/-- Unapplied unfolding equation for `distinctLevelFinset`. -/
theorem distinctLevelFinset_def :
    distinctLevelFinset = fun n k ↦ (distinctSecondOrderFinset n).filter fun σ ↦ σ.card = k := by
  unfold distinctLevelFinset; rfl

@[simp] theorem mem_distinctLevelFinset {n k : ℕ} {σ : Multiset ℕ} :
    σ ∈ distinctLevelFinset n k ↔ isDistinctSecondOrderConfig n σ ∧ σ.card = k := by
  unfold distinctLevelFinset; rw [Finset.mem_filter, mem_distinctSecondOrderFinset]

section PropagatorAndMemory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Half-step symmetric Strang stochastic propagator
`U_{n + 1/2} = \exp((\tau / 2) A(t_{n + 1/2}))` (`\eqref{eq:second_order_update_summary}`). -/
def halfStepPropagator (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ) (τ : ℝ) (n : ℕ) : H →L[ℂ] H :=
  NormedSpace.exp (((τ / 2 : ℝ) : ℂ) • stochPropOp L z (midpointTime τ n))

/-- Unfolding equation for `halfStepPropagator`. -/
theorem halfStepPropagator_def (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ) (τ : ℝ) (n : ℕ) :
    halfStepPropagator L z τ n =
      NormedSpace.exp (((τ / 2 : ℝ) : ℂ) • stochPropOp L z (midpointTime τ n)) := by
  unfold halfStepPropagator; rfl

@[simp] theorem halfStepPropagator_zero_step (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ) (n : ℕ) :
    halfStepPropagator L z 0 n = 1 := by simp [halfStepPropagator_def]

@[simp] theorem halfStepPropagator_zero_noise (L : ℝ → H →L[ℂ] H) (τ : ℝ) (n : ℕ) :
    halfStepPropagator L 0 τ n = 1 := by simp [halfStepPropagator_def, stochPropOp_def]

private lemma exp_le_one_add_mul_exp {x : ℝ} : Real.exp x ≤ 1 + x * Real.exp x := by
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith

/-- Pointwise norm estimate `‖U_{n + 1/2} v‖ \le (1 + C_U \tau) ‖v‖` with
`C_U = (C_A / 2) e^{C_A T / 2}` (`doc_arxiv.tex:3058-3065`). -/
theorem norm_halfStepPropagator_apply_le
    {L : ℝ → H →L[ℂ] H} {z : ℝ → ℂ} {τ T C_A : ℝ} {n : ℕ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hCA_nonneg : 0 ≤ C_A)
    (hA : ‖stochPropOp L z (midpointTime τ n)‖ ≤ C_A) (v : H) :
    ‖halfStepPropagator L z τ n v‖ ≤
      (1 + (C_A / 2) * Real.exp (C_A * T / 2) * τ) * ‖v‖ := by
  have hexp_op : ‖halfStepPropagator L z τ n‖ ≤ Real.exp (C_A * τ / 2) := by
    rw [halfStepPropagator_def]
    refine (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le
      (stochPropOp L z (midpointTime τ n)) ((τ / 2 : ℝ) : ℂ)).trans (Real.exp_le_exp.2 ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ τ / 2 by positivity)]
  have hexp_lin : Real.exp (C_A * τ / 2) ≤ 1 + (C_A / 2) * Real.exp (C_A * T / 2) * τ :=
    (exp_le_one_add_mul_exp (x := C_A * τ / 2)).trans <| by
      have hmono : Real.exp (C_A * τ / 2) ≤ Real.exp (C_A * T / 2) :=
        Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hτT hCA_nonneg])
      linarith [mul_le_mul_of_nonneg_left hmono (show 0 ≤ C_A * τ / 2 by positivity)]
  exact ((halfStepPropagator L z τ n).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hexp_op.trans hexp_lin) (norm_nonneg v))

/-! ### Part 2: Full and Retained Discrete Midpoint Memory Operators and Hierarchies -/

/-- Quadrature weight `\omega_j` equal to `1` for `j < n` and `1 / 2` for `j = n`. -/
def midpointWeight (n j : ℕ) : ℝ := if j < n then 1 else if j = n then 1 / 2 else 0

@[simp] theorem midpointWeight_of_lt {n j : ℕ} (hj : j < n) : midpointWeight n j = 1 := by
  unfold midpointWeight; simp [hj]

@[simp] theorem midpointWeight_self (n : ℕ) : midpointWeight n n = 1 / 2 := by
  unfold midpointWeight; simp

theorem midpointWeight_nonneg (n j : ℕ) : 0 ≤ midpointWeight n j := by
  unfold midpointWeight; split_ifs <;> norm_num

theorem midpointWeight_le_one (n j : ℕ) : midpointWeight n j ≤ 1 := by
  unfold midpointWeight; split_ifs <;> norm_num

/-- Full discrete midpoint memory operator `B_{n + 1/2}`
(`\eqref{eq:second_order_discrete_memory}`). -/
def secondOrderFullMemoryOp [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (φHat : Multiset ℕ → H) (σ : Multiset ℕ) : H :=
  -((τ : ℂ) • (ContinuousLinearMap.adjoint (L (midpointTime τ n)))
      (∑ j ∈ Finset.range n, α (midpointTime τ n) (midpointTime τ j) • φHat (j ::ₘ σ))) -
    (((τ / 2 : ℝ) : ℂ) * α (midpointTime τ n) (midpointTime τ n)) •
      (ContinuousLinearMap.adjoint (L (midpointTime τ n))) (φHat (n ::ₘ σ))

/-- Unfolding equation for `secondOrderFullMemoryOp`. -/
theorem secondOrderFullMemoryOp_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (φHat : Multiset ℕ → H) (σ : Multiset ℕ) :
    secondOrderFullMemoryOp L α τ n φHat σ =
      -((τ : ℂ) • (ContinuousLinearMap.adjoint (L (midpointTime τ n)))
          (∑ j ∈ Finset.range n, α (midpointTime τ n) (midpointTime τ j) • φHat (j ::ₘ σ))) -
        (((τ / 2 : ℝ) : ℂ) * α (midpointTime τ n) (midpointTime τ n)) •
          (ContinuousLinearMap.adjoint (L (midpointTime τ n))) (φHat (n ::ₘ σ)) := by
  unfold secondOrderFullMemoryOp; rfl

/-- Retained discrete midpoint memory operator `B_{n + 1/2}^{[2]}`
(`\eqref{eq:second_order_retained_memory}`). -/
def secondOrderRetainedMemoryOp [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (ψHat : Multiset ℕ → H) (σ : Multiset ℕ) : H :=
  -((τ : ℂ) • (ContinuousLinearMap.adjoint (L (midpointTime τ n)))
      (∑ j ∈ (Finset.range n).filter (fun j ↦ isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ)),
        α (midpointTime τ n) (midpointTime τ j) • ψHat (j ::ₘ σ))) -
    if isRetainedSecondOrderConfig (n + 1) (n ::ₘ σ) then
      (((τ / 2 : ℝ) : ℂ) * α (midpointTime τ n) (midpointTime τ n)) •
        (ContinuousLinearMap.adjoint (L (midpointTime τ n))) (ψHat (n ::ₘ σ))
    else 0

/-- Unfolding equation for `secondOrderRetainedMemoryOp`. -/
theorem secondOrderRetainedMemoryOp_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (ψHat : Multiset ℕ → H) (σ : Multiset ℕ) :
    secondOrderRetainedMemoryOp L α τ n ψHat σ =
      -((τ : ℂ) • (ContinuousLinearMap.adjoint (L (midpointTime τ n)))
          (∑ j ∈ (Finset.range n).filter (fun j ↦ isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ)),
            α (midpointTime τ n) (midpointTime τ j) • ψHat (j ::ₘ σ))) -
        if isRetainedSecondOrderConfig (n + 1) (n ::ₘ σ) then
          (((τ / 2 : ℝ) : ℂ) * α (midpointTime τ n) (midpointTime τ n)) •
            (ContinuousLinearMap.adjoint (L (midpointTime τ n))) (ψHat (n ::ₘ σ))
        else 0 := by unfold secondOrderRetainedMemoryOp; rfl

private lemma range_midpointWeight_sum_eq [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n)
    (g : Multiset ℕ → H) (σ : Multiset ℕ) :
    (ContinuousLinearMap.adjoint (L (midpointTime τ n)))
        (∑ j ∈ S, (((τ * midpointWeight n j : ℝ) : ℂ) *
          α (midpointTime τ n) (midpointTime τ j)) • g (j ::ₘ σ)) =
      (τ : ℂ) • (ContinuousLinearMap.adjoint (L (midpointTime τ n)))
        (∑ j ∈ S, α (midpointTime τ n) (midpointTime τ j) • g (j ::ₘ σ)) := by
  rw [← map_smul, Finset.smul_sum]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [midpointWeight_of_lt (Finset.mem_range.1 (hS hj)), mul_one, smul_smul]

/-- Unified weighted-sum representation of `secondOrderFullMemoryOp`. -/
theorem secondOrderFullMemoryOp_eq_sum [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (φHat : Multiset ℕ → H) (σ : Multiset ℕ) :
    secondOrderFullMemoryOp L α τ n φHat σ =
      -(ContinuousLinearMap.adjoint (L (midpointTime τ n)))
        (∑ j ∈ Finset.range (n + 1), (((τ * midpointWeight n j : ℝ) : ℂ) *
            α (midpointTime τ n) (midpointTime τ j)) • φHat (j ::ₘ σ)) := by
  rw [secondOrderFullMemoryOp_def, Finset.sum_range_succ, map_add, neg_add_rev,
    range_midpointWeight_sum_eq L α τ n _ Finset.Subset.rfl, midpointWeight_self, map_smul,
    show ((τ * (1 / 2) : ℝ) : ℂ) = ((τ / 2 : ℝ) : ℂ) by push_cast; ring]; abel

/-- Unified weighted-sum representation of `secondOrderRetainedMemoryOp`. -/
theorem secondOrderRetainedMemoryOp_eq_sum [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (ψHat : Multiset ℕ → H) (σ : Multiset ℕ) :
    secondOrderRetainedMemoryOp L α τ n ψHat σ =
      -(ContinuousLinearMap.adjoint (L (midpointTime τ n)))
        (∑ j ∈ (Finset.range (n + 1)).filter
            (fun j ↦ isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ)),
          (((τ * midpointWeight n j : ℝ) : ℂ) *
            α (midpointTime τ n) (midpointTime τ j)) • ψHat (j ::ₘ σ)) := by
  rw [secondOrderRetainedMemoryOp_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hn
  · rw [Finset.sum_insert fun h ↦ (Finset.mem_range.1 (Finset.mem_filter.1 h).1).ne rfl, map_add,
      range_midpointWeight_sum_eq L α τ n _ (Finset.filter_subset _ _), midpointWeight_self,
      map_smul, show ((τ * (1 / 2) : ℝ) : ℂ) = ((τ / 2 : ℝ) : ℂ) by push_cast; ring]; abel
  · rw [range_midpointWeight_sum_eq L α τ n _ (Finset.filter_subset _ _), sub_zero]

/-- Vanishing of the memory defect `\Delta B_{n + 1/2}` on all distinct configurations
`\sigma \in \mathcal{C}_{n+1}^{[2]}` (`\eqref{eq:proof_second_order_defect_vanishes_distinct}`).
-/
theorem secondOrderFullMemoryOp_eq_retained_of_distinct [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (φHat : Multiset ℕ → H) {σ : Multiset ℕ} (hσ : isDistinctSecondOrderConfig (n + 1) σ) :
    secondOrderFullMemoryOp L α τ n φHat σ = secondOrderRetainedMemoryOp L α τ n φHat σ := by
  rw [secondOrderFullMemoryOp_eq_sum, secondOrderRetainedMemoryOp_eq_sum,
    Finset.filter_eq_self.2 fun j hj ↦
      isRetainedSecondOrderConfig_cons_of_distinct hσ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

/-- Right half-step propagation combined with `r`-fold midpoint insertion `L_{n + 1/2}^r`. -/
def secondOrderMidInsert (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (φ : Multiset ℕ → H) (σ : Multiset ℕ) : H :=
  ((L (midpointTime τ n)) ^ (σ.count n)) (halfStepPropagator L z τ n (φ (σ.filter (· ≠ n))))

/-- Full discrete second-order auxiliary hierarchy `\phi_n^\sigma`. -/
def fullSecondOrderState [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) : ℕ → Multiset ℕ → H
  | 0, σ => if σ = 0 then ψ₀ else 0
  | n + 1, σ =>
      if isFullSecondOrderConfig (n + 1) σ then
        let φHat : Multiset ℕ → H := fun η ↦
          if isFullSecondOrderConfig (n + 1) η then
            secondOrderMidInsert L z τ n (fullSecondOrderState L α z ψ₀ τ n) η
          else 0
        halfStepPropagator L z τ n (φHat σ + (τ : ℂ) • secondOrderFullMemoryOp L α τ n φHat σ)
      else 0

/-- Intermediate post-insertion state `\hat{\phi}_{n + 1/2}^\sigma` of the full hierarchy. -/
def fullSecondOrderMidState [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) : H :=
  if isFullSecondOrderConfig (n + 1) σ then
    secondOrderMidInsert L z τ n (fullSecondOrderState L α z ψ₀ τ n) σ
  else 0

@[simp] theorem fullSecondOrderState_zero [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (σ : Multiset ℕ) :
    fullSecondOrderState L α z ψ₀ τ 0 σ = if σ = 0 then ψ₀ else 0 := by
  unfold fullSecondOrderState; rfl

theorem fullSecondOrderMidState_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    fullSecondOrderMidState L α z ψ₀ τ n σ =
      if isFullSecondOrderConfig (n + 1) σ then
        ((L (midpointTime τ n)) ^ (σ.count n))
          (halfStepPropagator L z τ n (fullSecondOrderState L α z ψ₀ τ n (σ.filter (· ≠ n))))
      else 0 := by unfold fullSecondOrderMidState secondOrderMidInsert; rfl

theorem fullSecondOrderState_succ [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    fullSecondOrderState L α z ψ₀ τ (n + 1) σ =
      if isFullSecondOrderConfig (n + 1) σ then
        halfStepPropagator L z τ n (fullSecondOrderMidState L α z ψ₀ τ n σ +
          (τ : ℂ) • secondOrderFullMemoryOp L α τ n (fullSecondOrderMidState L α z ψ₀ τ n) σ)
      else 0 := by unfold fullSecondOrderState fullSecondOrderMidState; rfl

/-- Retained discrete second-order auxiliary hierarchy `\psi_n^\sigma`
(`\eqref{eq:second_order_update_summary}`). -/
def retainedSecondOrderState [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) : ℕ → Multiset ℕ → H
  | 0, σ => if σ = 0 then ψ₀ else 0
  | n + 1, σ =>
      if isRetainedSecondOrderConfig (n + 1) σ then
        let ψHat : Multiset ℕ → H := fun η ↦
          if isRetainedSecondOrderConfig (n + 1) η then
            secondOrderMidInsert L z τ n (retainedSecondOrderState L α z ψ₀ τ n) η
          else 0
        halfStepPropagator L z τ n (ψHat σ + (τ : ℂ) • secondOrderRetainedMemoryOp L α τ n ψHat σ)
      else 0

/-- Intermediate post-insertion state `\hat{\psi}_{n + 1/2}^\sigma` of the retained hierarchy. -/
def retainedSecondOrderMidState [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) : H :=
  if isRetainedSecondOrderConfig (n + 1) σ then
    secondOrderMidInsert L z τ n (retainedSecondOrderState L α z ψ₀ τ n) σ
  else 0

@[simp] theorem retainedSecondOrderState_zero [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (σ : Multiset ℕ) :
    retainedSecondOrderState L α z ψ₀ τ 0 σ = if σ = 0 then ψ₀ else 0 := by
  unfold retainedSecondOrderState; rfl

theorem retainedSecondOrderMidState_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    retainedSecondOrderMidState L α z ψ₀ τ n σ =
      if isRetainedSecondOrderConfig (n + 1) σ then
        ((L (midpointTime τ n)) ^ (σ.count n))
          (halfStepPropagator L z τ n (retainedSecondOrderState L α z ψ₀ τ n (σ.filter (· ≠ n))))
      else 0 := by unfold retainedSecondOrderMidState secondOrderMidInsert; rfl

theorem retainedSecondOrderState_succ [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    retainedSecondOrderState L α z ψ₀ τ (n + 1) σ =
      if isRetainedSecondOrderConfig (n + 1) σ then
        halfStepPropagator L z τ n (retainedSecondOrderMidState L α z ψ₀ τ n σ +
          (τ : ℂ) • secondOrderRetainedMemoryOp L α τ n
            (retainedSecondOrderMidState L α z ψ₀ τ n) σ)
      else 0 := by unfold retainedSecondOrderState retainedSecondOrderMidState; rfl

/-! ### Part 3: Consistency of the Retained Second-Order Memory Operator (Theorem 3.3) -/

private lemma norm_pow_clm_apply_le {A : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M) (hA : ‖A‖ ≤ M)
    (r : ℕ) (v : H) : ‖(A ^ r) v‖ ≤ M ^ r * ‖v‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ']
    exact ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg A))).trans
      ((mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq (mul_assoc _ _ _).symm)

private lemma filter_ne_card_add_count (σ : Multiset ℕ) (n : ℕ) :
    (σ.filter (· ≠ n)).card + σ.count n = σ.card := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases eq_or_ne a n with rfl | han
    · rw [Multiset.filter_cons, if_false_eq (by simp), zero_add, Multiset.count_cons_self,
        Multiset.card_cons]; omega
    · rw [Multiset.filter_cons, if_true_eq han, Multiset.singleton_add, Multiset.card_cons,
        Multiset.card_cons, Multiset.count_cons_of_ne han.symm]; omega

private def quadGrowthConst (a b T : ℝ) : ℝ :=
  (2 * a + a ^ 2 * T) + b + (2 * a + a ^ 2 * T) * b * T

private lemma quadGrowthConst_pos {a b T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hT : 0 < T) :
    0 < quadGrowthConst a b T := by unfold quadGrowthConst; positivity

private lemma one_add_mul_one_add_le {x y τ T : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) : (1 + x * τ) * (1 + y * τ) ≤ 1 + (x + y + x * y * T) * τ := by
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hx hy) hτ) (sub_nonneg.2 hτT)]

private lemma sq_one_add_mul_one_add_le {a b τ T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) : (1 + a * τ) ^ 2 * (1 + b * τ) ≤ 1 + quadGrowthConst a b T * τ := by
  have hT0 : 0 ≤ T := hτ.trans hτT
  have hsq : (1 + a * τ) ^ 2 ≤ 1 + (2 * a + a ^ 2 * T) * τ :=
    (by rw [sq] : (1 + a * τ) ^ 2 = (1 + a * τ) * (1 + a * τ)).symm ▸
      ((one_add_mul_one_add_le ha ha hτ hτT).trans_eq (by ring))
  simpa [quadGrowthConst] using (mul_le_mul_of_nonneg_right hsq (by positivity)).trans
    (one_add_mul_one_add_le (by positivity) hb hτ hτT)

private lemma step_gronwall_combine {a b c d x y τ T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hy : y ≤ (1 + a * τ) * x)
    (hx : x ≤ (1 + b * τ) * ((1 + a * τ) * c) + d) :
    y ≤ (1 + quadGrowthConst a b T * τ) * c + (1 + a * T) * d :=
  (hy.trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans <|
    (by ring : (1 + a * τ) * ((1 + b * τ) * ((1 + a * τ) * c) + d) =
      ((1 + a * τ) ^ 2 * (1 + b * τ)) * c + (1 + a * τ) * d).le.trans <| add_le_add
      (mul_le_mul_of_nonneg_right (sq_one_add_mul_one_add_le ha hb hτ hτT) hc)
      (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hτT ha]) hd)

private lemma gronwall_exp_mul_pow {u : ℕ → ℝ} {a c T τ : ℝ} {N k : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hτ : 0 ≤ τ) (hNT : (N : ℝ) * τ ≤ T) (hu0 : u 0 ≤ 0)
    (hstep : ∀ m < N, u (m + 1) ≤ (1 + a * τ) * u m + c * τ ^ (k + 1)) :
    ∀ m ≤ N, u m ≤ (c * T * Real.exp (a * T)) * τ ^ k := fun m hm ↦ by
  have hmT : (m : ℝ) * τ ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) hτ).trans hNT
  refine (discrete_gronwall_const_exp (mul_nonneg ha hτ) (mul_nonneg hc (pow_nonneg hτ (k + 1)))
    hu0 hstep m hm).trans ?_
  rw [show (m : ℝ) * (c * τ ^ (k + 1)) * Real.exp ((m : ℝ) * (a * τ)) =
      c * ((m : ℝ) * τ) * Real.exp (a * ((m : ℝ) * τ)) * τ ^ k by
    rw [pow_succ, mul_left_comm (m : ℝ) a τ]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hmT hc)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hmT ha))
    (Real.exp_pos _).le (mul_nonneg hc ((mul_nonneg (Nat.cast_nonneg m) hτ).trans hmT)))
    (pow_nonneg hτ k)

private lemma norm_weighted_memory_sum_le [CompleteSpace H] {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ}
    {τ C_L C_α B : ℝ} {n : ℕ} (S : Finset ℕ) (g : Multiset ℕ → H) (σ : Multiset ℕ)
    (hτ : 0 ≤ τ) (hCα : 0 ≤ C_α) (hB : 0 ≤ B) (hL : ‖L (midpointTime τ n)‖ ≤ C_L)
    (hα : ∀ j ∈ S, ‖α (midpointTime τ n) (midpointTime τ j)‖ ≤ C_α)
    (hg : ∀ j ∈ S, ‖g (j ::ₘ σ)‖ ≤ B) :
    ‖(τ : ℂ) • (-(ContinuousLinearMap.adjoint (L (midpointTime τ n)))
        (∑ j ∈ S, (((τ * midpointWeight n j : ℝ) : ℂ) *
          α (midpointTime τ n) (midpointTime τ j)) • g (j ::ₘ σ)))‖ ≤
      C_L * C_α * τ ^ 2 * (S.card : ℝ) * B := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ, norm_neg]
  have hadj : ‖ContinuousLinearMap.adjoint (L (midpointTime τ n))‖ ≤ C_L := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  have hsum : ‖∑ j ∈ S, (((τ * midpointWeight n j : ℝ) : ℂ) *
      α (midpointTime τ n) (midpointTime τ j)) • g (j ::ₘ σ)‖ ≤ (S.card : ℝ) * (τ * C_α * B) := by
    refine (norm_sum_le S _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      ((Finset.sum_const (τ * C_α * B)).trans (nsmul_eq_mul _ _)))
    rw [norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hτ (midpointWeight_nonneg n j))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_of_le_one_right hτ
      (midpointWeight_le_one n j)) (hα j hj) (norm_nonneg _) hτ) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hg j hj) (mul_nonneg hτ hCα))
  exact (mul_le_mul_of_nonneg_left
    (((ContinuousLinearMap.adjoint (L (midpointTime τ n))).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hadj (by positivity)))) hτ).trans_eq (by ring)

private lemma weighted_horizon_mem_bound {C_L C_α T τ w W v : ℝ} {S : Finset ℕ} {m k : ℕ}
    (hCL : 0 ≤ C_L) (hCα : 0 ≤ C_α) (hτ : 0 ≤ τ) (hw : 0 < w) (hW : 0 ≤ W)
    (hS : (S.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) (hm1T : ((m + 1 : ℕ) : ℝ) * τ ≤ T)
    (hv : v ≤ C_L * C_α * τ ^ 2 * (S.card : ℝ) * (W / w ^ (k + 1))) :
    w ^ k * v ≤ (C_L * (C_α * T) / w) * τ * W := by
  have hST : C_L * C_α * ((S.card : ℝ) * τ) ≤ C_L * (C_α * T) := by
    have h1 : (S.card : ℝ) * τ ≤ T := (mul_le_mul_of_nonneg_right hS hτ).trans hm1T
    linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hCL hCα)]
  refine ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq
    (show w ^ k * (C_L * C_α * τ ^ 2 * (S.card : ℝ) * (W / w ^ (k + 1))) =
      C_L * C_α * ((S.card : ℝ) * τ) / w * τ * W by
      rw [pow_succ w k]; field_simp [hw.ne'])).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    hST hw.le) hτ) hW

private lemma norm_omitted_memory_geom_le [CompleteSpace H] {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ}
    {τ C_L C_α w₁ w₂ W : ℝ} {n : ℕ} (S : Finset ℕ) (g : Multiset ℕ → H) (σ : Multiset ℕ)
    (hτ : 0 ≤ τ) (hCα : 0 ≤ C_α) (hw1 : 0 ≤ w₁) (hw2 : 0 < w₂) (hW : 0 ≤ W) (hq1 : w₁ / w₂ < 1)
    (hS : (S.card : ℝ) ≤ (σ.card : ℝ)) (hL : ‖L (midpointTime τ n)‖ ≤ C_L)
    (hα : ∀ j ∈ S, ‖α (midpointTime τ n) (midpointTime τ j)‖ ≤ C_α)
    (hg : ∀ j ∈ S, ‖g (j ::ₘ σ)‖ ≤ W / w₂ ^ (σ.card + 1)) :
    w₁ ^ σ.card * ‖(τ : ℂ) • (-(ContinuousLinearMap.adjoint (L (midpointTime τ n)))
        (∑ j ∈ S, (((τ * midpointWeight n j : ℝ) : ℂ) *
          α (midpointTime τ n) (midpointTime τ j)) • g (j ::ₘ σ)))‖ ≤
      (C_L * C_α * w₂⁻¹ * ((w₁ / w₂) / (1 - w₁ / w₂) ^ 2)) * τ ^ 2 * W := by
  have hsum := norm_weighted_memory_sum_le S g σ hτ hCα (by positivity) hL hα hg
  have hgeom := le_tsum_nat_mul_geometric (q := w₁ / w₂) (by positivity) hq1 σ.card
  have hCL : 0 ≤ C_L := (norm_nonneg _).trans hL
  refine ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)) (by positivity))).trans ?_
  rw [show w₁ ^ σ.card * (C_L * C_α * τ ^ 2 * (σ.card : ℝ) * (W / w₂ ^ (σ.card + 1))) =
      C_L * C_α * w₂⁻¹ * ((σ.card : ℝ) * (w₁ / w₂) ^ σ.card) * τ ^ 2 * W by
    rw [div_pow, pow_succ, div_eq_mul_inv]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgeom (by positivity)) (sq_nonneg τ)) hW

/-- Uniform level-wise geometric bound `‖\hat{\phi}_{n + 1/2}^\sigma‖ \le C_\phi M_1^{|\sigma|}`
on the intermediate full discrete second-order hierarchy, derived directly from Assumption
`\ref{assumption}` (`NmqsdRegularity`). -/
theorem fullSecondOrderMidState_level_bound [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_φ > 0, ∃ M₁ ≥ 1, (∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ M₁) ∧
      ∀ (τ : ℝ) (N : ℕ), 0 ≤ τ → (N : ℝ) * τ ≤ T →
        ∀ n < N, ∀ σ : Multiset ℕ, isFullSecondOrderConfig (n + 1) σ →
          ‖fullSecondOrderMidState L α z ψ₀ τ n σ‖ ≤ C_φ * M₁ ^ σ.card := by
  rw [nmqsdRegularity_iff] at hreg
  rcases hreg with ⟨hT, ⟨C_A, hCA_pos, hCA⟩, ⟨C_L, hCL_pos, hCL⟩, ⟨C_α, hCα_pos, hCα⟩, _⟩
  let M₁ : ℝ := max C_L 1; have hM1_ge : 1 ≤ M₁ := le_max_right C_L 1
  have hCL_le_M1 : C_L ≤ M₁ := le_max_left C_L 1
  let C_U : ℝ := (C_A / 2) * Real.exp (C_A * T / 2); have hCU_pos : 0 < C_U := by positivity
  let K_mem : ℝ := C_L * C_α * T * M₁; let Λ_φ : ℝ := quadGrowthConst C_U K_mem T
  have hΛ_pos : 0 < Λ_φ := quadGrowthConst_pos hCU_pos (by positivity) hT
  let C_φ : ℝ := (1 + C_U * T) * (‖ψ₀‖ + 1) * Real.exp (Λ_φ * T)
  refine ⟨C_φ, by positivity, M₁, hM1_ge, fun t ht ↦ (hCL t ht).trans hCL_le_M1, ?_⟩
  intro τ N hτ hNT
  have hmid_step : ∀ {n : ℕ}, n < N → ∀ {B₀ : ℝ}, 0 ≤ B₀ →
      (∀ η, isFullSecondOrderConfig n η →
        ‖fullSecondOrderState L α z ψ₀ τ n η‖ ≤ B₀ * M₁ ^ η.card) →
      ∀ σ, isFullSecondOrderConfig (n + 1) σ →
        ‖fullSecondOrderMidState L α z ψ₀ τ n σ‖ ≤ (1 + C_U * τ) * B₀ * M₁ ^ σ.card := by
    intro n hn B₀ hB₀ hstate σ hσ
    obtain ⟨hτT, _⟩ := step_le_horizon hτ hNT hn
    have ht_mid := midpointTime_mem_Icc hτ hNT hn le_rfl
    have hη_full : isFullSecondOrderConfig n (σ.filter (· ≠ n)) :=
      (isFullSecondOrderConfig_iff _ _).2 fun j hj ↦ by
        obtain ⟨hj_in, hj_ne⟩ := Multiset.mem_filter.1 hj; have := hσ j hj_in; omega
    rw [fullSecondOrderMidState_def, if_true_eq hσ]
    have hprop := norm_halfStepPropagator_apply_le hτ hτT hCA_pos.le (hCA _ ht_mid)
      (fullSecondOrderState L α z ψ₀ τ n (σ.filter (· ≠ n)))
    refine (((norm_pow_clm_apply_le (by positivity) ((hCL _ ht_mid).trans hCL_le_M1) _ _).trans
      (mul_le_mul_of_nonneg_left hprop (by positivity))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstate _ hη_full)
        (by positivity)) (by positivity))).trans_eq ?_
    rw [← filter_ne_card_add_count σ n, pow_add]; ring
  have hind : ∀ n ≤ N, ∀ σ, isFullSecondOrderConfig n σ →
      ‖fullSecondOrderState L α z ψ₀ τ n σ‖ ≤ (‖ψ₀‖ + 1) * (1 + Λ_φ * τ) ^ n * M₁ ^ σ.card := by
    intro n hn; induction n with
    | zero =>
      intro σ hσ; rw [isFullSecondOrderConfig_zero.1 hσ]
      simp only [fullSecondOrderState_zero, ↓reduceIte, Multiset.card_zero, pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro σ hσ; have hn_lt : n < N := Nat.lt_of_succ_le hn
      obtain ⟨hτT, hn1T⟩ := step_le_horizon hτ hNT hn_lt
      have ht_mid := midpointTime_mem_Icc hτ hNT hn_lt le_rfl
      let B₀ : ℝ := (‖ψ₀‖ + 1) * (1 + Λ_φ * τ) ^ n
      have hmid := hmid_step hn_lt (by positivity : 0 ≤ B₀) (ih hn_lt.le)
      rw [fullSecondOrderState_succ, if_true_eq hσ]
      have hmem_norm : ‖(τ : ℂ) • secondOrderFullMemoryOp L α τ n
          (fullSecondOrderMidState L α z ψ₀ τ n) σ‖ ≤
            K_mem * τ * ((1 + C_U * τ) * B₀ * M₁ ^ σ.card) := by
        rw [secondOrderFullMemoryOp_eq_sum]
        refine (norm_weighted_memory_sum_le (Finset.range (n + 1)) _ σ hτ hCα_pos.le
          (by positivity : 0 ≤ (1 + C_U * τ) * B₀ * M₁ ^ (σ.card + 1)) (hCL _ ht_mid)
          (fun j hj ↦ hCα _ ht_mid _ (midpointTime_mem_Icc hτ hNT hn_lt
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
          fun j hj ↦ (hmid (j ::ₘ σ) ((isFullSecondOrderConfig_iff _ _).2 fun x hx ↦
            (Multiset.mem_cons.1 hx).elim (fun e ↦ e ▸ Finset.mem_range.1 hj)
              ((isFullSecondOrderConfig_iff _ _).1 hσ x))).trans_eq
            (by rw [Multiset.card_cons])).trans ?_
        rw [Finset.card_range, pow_succ]
        exact (by ring : C_L * C_α * τ ^ 2 * ((n + 1 : ℕ) : ℝ) * ((1 + C_U * τ) * B₀ *
            (M₁ ^ σ.card * M₁)) = C_L * C_α * (((n + 1 : ℕ) : ℝ) * τ) * M₁ * τ *
            ((1 + C_U * τ) * B₀ * M₁ ^ σ.card)).le.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn1T (by positivity)) (by positivity)) hτ) (by positivity))
      exact (step_gronwall_combine hCU_pos.le (by positivity : 0 ≤ K_mem)
        (by positivity : 0 ≤ B₀ * M₁ ^ σ.card) (le_refl 0) hτ hτT
        (norm_halfStepPropagator_apply_le hτ hτT hCA_pos.le (hCA _ ht_mid) _)
        (((norm_add_le _ _).trans (add_le_add (hmid σ hσ) hmem_norm)).trans_eq
          (by ring))).trans_eq (by dsimp [B₀, Λ_φ]; rw [pow_succ]; ring)
  intro n hn σ hσ; obtain ⟨hτT, _⟩ := step_le_horizon hτ hNT hn
  have hexp : (1 + Λ_φ * τ) ^ n ≤ Real.exp (Λ_φ * T) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Λ_φ * τ)]) n).trans
      ((by rw [← Real.exp_nat_mul]; ring_nf :
        (Real.exp (Λ_φ * τ)) ^ n = Real.exp (Λ_φ * ((n : ℝ) * τ))).symm ▸
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn.le) hτ).trans hNT) hΛ_pos.le))
  have hCU_T : 1 + C_U * τ ≤ 1 + C_U * T := by linarith [mul_le_mul_of_nonneg_left hτT hCU_pos.le]
  exact ((hmid_step hn (by positivity) (hind n hn.le) σ hσ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hCU_T
      (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity))
      (by positivity))).trans_eq (by dsimp [C_φ]; ring)

private lemma filter_ne_self_retained {n : ℕ} {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig (n + 1) σ) :
    isRetainedSecondOrderConfig n (σ.filter (· ≠ n)) := by
  rw [isRetainedSecondOrderConfig_iff] at hσ ⊢; obtain ⟨hlt, hle2, hcard⟩ := hσ
  have hle : σ.filter (· ≠ n) ≤ σ := Multiset.filter_le _ _
  refine ⟨fun j hj ↦ ?_, fun j ↦ (Multiset.le_iff_count.1 hle j).trans (hle2 j),
    (Finset.card_le_card fun j hj ↦ ?_).trans hcard⟩
  · obtain ⟨hj_in, hj_ne⟩ := Multiset.mem_filter.1 hj; have := hlt j hj_in; omega
  · obtain ⟨hj_in, _⟩ := Finset.mem_filter.1 hj
    have := Multiset.le_iff_count.1 hle j; have := hle2 j
    exact Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      (Multiset.mem_of_le hle (Multiset.mem_toFinset.1 hj_in)), by omega⟩

private lemma filter_ne_self_distinct {n : ℕ} {σ : Multiset ℕ}
    (hσ : isDistinctSecondOrderConfig (n + 1) σ) :
    isDistinctSecondOrderConfig n (σ.filter (· ≠ n)) := by
  rw [isDistinctSecondOrderConfig_iff] at hσ ⊢
  exact ⟨hσ.1.filter _, fun j hj ↦ by
    obtain ⟨hj_in, _⟩ := Multiset.mem_filter.1 hj; have := hσ.2 j hj_in; omega⟩

private lemma omitted_filter_subset_toFinset {n : ℕ} {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig (n + 1) σ) :
    ((Finset.range (n + 1)).filter
      fun j ↦ ¬ isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ)) ⊆ σ.toFinset := fun j hj ↦ by
  obtain ⟨hj_lt, hj_not⟩ := Finset.mem_filter.1 hj
  rw [Multiset.mem_toFinset]; by_contra hnot
  exact hj_not (isRetainedSecondOrderConfig_cons_of_notMem hσ (Finset.mem_range.1 hj_lt) hnot)

private lemma secondOrderRetainedMemoryOp_sub [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (τ : ℝ) (n : ℕ) (f g : Multiset ℕ → H) (σ : Multiset ℕ) :
    secondOrderRetainedMemoryOp L α τ n f σ - secondOrderRetainedMemoryOp L α τ n g σ =
      secondOrderRetainedMemoryOp L α τ n (fun η ↦ f η - g η) σ := by
  simp only [secondOrderRetainedMemoryOp_eq_sum]
  rw [show ∀ x y : H, -x - -y = -(x - y) from fun _ _ ↦ by abel, ← map_sub,
    ← Finset.sum_sub_distrib]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_sub]

private lemma secondOrderMemoryDefect_eq_sum [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (τ : ℝ) (n : ℕ) (φHat : Multiset ℕ → H) (σ : Multiset ℕ) :
    secondOrderFullMemoryOp L α τ n φHat σ - secondOrderRetainedMemoryOp L α τ n φHat σ =
      -(ContinuousLinearMap.adjoint (L (midpointTime τ n)))
        (∑ j ∈ (Finset.range (n + 1)).filter
            (fun j ↦ ¬ isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ)),
          (((τ * midpointWeight n j : ℝ) : ℂ) *
            α (midpointTime τ n) (midpointTime τ j)) • φHat (j ::ₘ σ)) := by
  rw [secondOrderFullMemoryOp_eq_sum, secondOrderRetainedMemoryOp_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun j ↦ isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ)), map_add]; abel

private lemma empty_mem_distinctSecondOrderFinset (n : ℕ) :
    (0 : Multiset ℕ) ∈ distinctSecondOrderFinset n := by simp [isDistinctSecondOrderConfig_iff]

private lemma empty_mem_retainedSecondOrderFinset (n : ℕ) :
    (0 : Multiset ℕ) ∈ retainedSecondOrderFinset n := by simp [isRetainedSecondOrderConfig_iff]

/-- Theorem 3.3 (`\label{thm:second_order_retained_memory_consistency}`, Appendix D
`\label{app:second_order_consistency}`): under Assumption `\ref{assumption}` (`NmqsdRegularity`),
there exists `C_T > 0` independent of `\tau` and `N` such that
`‖\psi_n^\emptyset - \phi_n^\emptyset‖ \le C_T \tau^2` whenever `0 \le \tau`, `N \tau \le T`, and
`n \le N`. -/
theorem thm_second_order_retained_memory_consistency [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_T > 0, ∀ (τ : ℝ) (N : ℕ), 0 ≤ τ → (N : ℝ) * τ ≤ T → ∀ n ≤ N,
      ‖retainedSecondOrderState L α z ψ₀ τ n 0 - fullSecondOrderState L α z ψ₀ τ n 0‖ ≤
        C_T * τ ^ 2 := by
  obtain ⟨C_φ, hCφ_pos, M₁, hM1_ge, _, hφ_lvl⟩ :=
    fullSecondOrderMidState_level_bound L α z ψ₀ hreg
  rw [nmqsdRegularity_iff] at hreg
  rcases hreg with ⟨hT, ⟨C_A, hCA_pos, hCA⟩, ⟨C_L, hCL_pos, hCL⟩, ⟨C_α, hCα_pos, hCα⟩, _⟩
  let M : ℝ := max M₁ C_L
  have hM1_le_M : M₁ ≤ M := le_max_left M₁ C_L; have hCL_le_M : C_L ≤ M := le_max_right M₁ C_L
  have hM_pos : 0 < M := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hM1_ge) hM1_le_M
  let r₀ : ℝ := (2 * M)⁻¹; let r₁ : ℝ := r₀ / 2
  have hr0_pos : 0 < r₀ := (by positivity); have hr1_pos : 0 < r₁ := by positivity
  have hr0M : r₀ * M = 1 / 2 := by dsimp [r₀]; field_simp [hM_pos.ne']
  have hr0CL_le : r₀ * C_L ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hCL_le_M hr0_pos.le, hr0M]
  have hr1CL_le : r₁ * C_L ≤ 1 := by dsimp [r₁]; linarith
  have hr1_div_r0 : r₁ / r₀ = 1 / 2 := by dsimp [r₁]; field_simp [hr0_pos.ne']
  let C_U : ℝ := (C_A / 2) * Real.exp (C_A * T / 2); have hCU_pos : 0 < C_U := by positivity
  let C₁ : ℝ := C_L * C_α * M⁻¹⁻¹ * ((r₀ / M⁻¹) / (1 - r₀ / M⁻¹) ^ 2) * C_φ
  have hC1_pos : 0 < C₁ := by dsimp only [C₁]; rw [inv_inv, div_inv_eq_mul, hr0M]; positivity
  let K_E : ℝ := C_L * (C_α * T) / r₀; let C₂ : ℝ := quadGrowthConst C_U K_E T
  let C₃ : ℝ := (1 + C_U * T) * C₁; let C_E : ℝ := C₃ * T * Real.exp (C₂ * T)
  have hCE_pos : 0 < C_E := by positivity
  let C₄ : ℝ := C_L * C_α * r₀⁻¹ * ((r₁ / r₀) / (1 - r₁ / r₀) ^ 2)
  have hC4_pos : 0 < C₄ := by dsimp only [C₄]; rw [hr1_div_r0]; positivity
  let K_F : ℝ := C_L * (C_α * T) / r₁; let C₅ : ℝ := quadGrowthConst C_U K_F T
  let C₆ : ℝ := (1 + C_U * T) ^ 2 * (C₄ * C_E)
  refine ⟨C₆ * T * Real.exp (C₅ * T), by positivity, fun τ N hτ hNT ↦ ?_⟩
  let e m σ := retainedSecondOrderState L α z ψ₀ τ m σ - fullSecondOrderState L α z ψ₀ τ m σ
  let eHat m σ :=
    retainedSecondOrderMidState L α z ψ₀ τ m σ - fullSecondOrderMidState L α z ψ₀ τ m σ
  let h0R := empty_mem_retainedSecondOrderFinset; let h0D := empty_mem_distinctSecondOrderFinset
  let E m := (retainedSecondOrderFinset m).sup' ⟨0, h0R m⟩ fun σ ↦ r₀ ^ σ.card * ‖e m σ‖
  let EHat m := (retainedSecondOrderFinset (m + 1)).sup' ⟨0, h0R _⟩ fun σ ↦
    r₀ ^ σ.card * ‖eHat m σ‖
  let F m := (distinctSecondOrderFinset m).sup' ⟨0, h0D m⟩ fun σ ↦ r₁ ^ σ.card * ‖e m σ‖
  let FHat m := (distinctSecondOrderFinset (m + 1)).sup' ⟨0, h0D _⟩ fun σ ↦
    r₁ ^ σ.card * ‖eHat m σ‖
  have hE0 : E 0 ≤ 0 := Finset.sup'_le _ _ fun σ hσ ↦ by
    rw [isFullSecondOrderConfig_zero.1 (isRetainedSecondOrderConfig_to_full
      (mem_retainedSecondOrderFinset.1 hσ))]; simp [e]
  have hF0 : F 0 ≤ 0 := Finset.sup'_le _ _ fun σ hσ ↦ by
    rw [isFullSecondOrderConfig_zero.1 ((isFullSecondOrderConfig_iff 0 σ).2
      ((isDistinctSecondOrderConfig_iff 0 σ).1 (mem_distinctSecondOrderFinset.1 hσ)).2)]; simp [e]
  have hsup_nn : ∀ {S : Finset (Multiset ℕ)} (h0 : 0 ∈ S) {w : ℝ} (hw : 0 ≤ w)
      (g : Multiset ℕ → H), 0 ≤ S.sup' ⟨0, h0⟩ fun σ ↦ w ^ σ.card * ‖g σ‖ := by
    intro S h0 w hw g; exact le_trans (by positivity) (Finset.le_sup' _ h0)
  have hE_nn m : 0 ≤ E m := hsup_nn (h0R m) hr0_pos.le _
  have hEHat_nn m : 0 ≤ EHat m := hsup_nn (h0R _) hr0_pos.le _
  have hF_nn m : 0 ≤ F m := hsup_nn (h0D m) hr1_pos.le _
  have hFHat_nn m : 0 ≤ FHat m := hsup_nn (h0D _) hr1_pos.le _
  have hmid_weighted : ∀ {w W : ℝ} {m : ℕ} {σ : Multiset ℕ},
      m < N → 0 ≤ w → w * C_L ≤ 1 → isRetainedSecondOrderConfig (m + 1) σ →
      w ^ (σ.filter (· ≠ m)).card * ‖e m (σ.filter (· ≠ m))‖ ≤ W →
      w ^ σ.card * ‖eHat m σ‖ ≤ (1 + C_U * τ) * W := by
    intro w W m σ hm hw hwCL hσ hη_le
    obtain ⟨hτT, _⟩ := step_le_horizon hτ hNT hm
    have ht_mid := midpointTime_mem_Icc hτ hNT hm le_rfl
    have heHat_eq : eHat m σ = (L (midpointTime τ m) ^ σ.count m)
        (halfStepPropagator L z τ m (e m (σ.filter (· ≠ m)))) := by
      dsimp [eHat, e]; rw [retainedSecondOrderMidState_def, fullSecondOrderMidState_def,
        if_true_eq hσ, if_true_eq (isRetainedSecondOrderConfig_to_full hσ), ← map_sub, ← map_sub]
    rw [heHat_eq, ← filter_ne_card_add_count σ m, pow_add]
    have hprop := norm_halfStepPropagator_apply_le hτ hτT hCA_pos.le (hCA _ ht_mid)
      (e m (σ.filter (· ≠ m)))
    refine (mul_le_mul_of_nonneg_left ((norm_pow_clm_apply_le hCL_pos.le (hCL _ ht_mid) _
      _).trans (mul_le_mul_of_nonneg_left hprop (by positivity))) (by positivity)).trans ?_
    exact (by rw [mul_pow]; ring :
      (w ^ (σ.filter (· ≠ m)).card * w ^ σ.count m) *
        (C_L ^ σ.count m * ((1 + C_U * τ) * ‖e m (σ.filter (· ≠ m))‖)) =
      (w * C_L) ^ σ.count m *
        ((1 + C_U * τ) * (w ^ (σ.filter (· ≠ m)).card * ‖e m (σ.filter (· ≠ m))‖))).le.trans
      ((mul_le_mul (pow_le_one₀ (by positivity) hwCL)
        (mul_le_mul_of_nonneg_left hη_le (by positivity)) (by positivity) zero_le_one).trans_eq
        (one_mul _))
  have hEHat_le : ∀ m < N, EHat m ≤ (1 + C_U * τ) * E m := fun m hm ↦ Finset.sup'_le _ _ fun σ h ↦
    hmid_weighted hm hr0_pos.le hr0CL_le (mem_retainedSecondOrderFinset.1 h)
      (Finset.le_sup' (fun η ↦ r₀ ^ η.card * ‖e m η‖) (mem_retainedSecondOrderFinset.2
        (filter_ne_self_retained (mem_retainedSecondOrderFinset.1 h))))
  have hFHat_le : ∀ m < N, FHat m ≤ (1 + C_U * τ) * F m := fun m hm ↦ Finset.sup'_le _ _ fun σ h ↦
    hmid_weighted hm hr1_pos.le hr1CL_le
      ((isRetainedSecondOrderConfig_iff_distinct_or_pair (m + 1) σ).2
        (Or.inl (mem_distinctSecondOrderFinset.1 h)))
      (Finset.le_sup' (fun η ↦ r₁ ^ η.card * ‖e m η‖) (mem_distinctSecondOrderFinset.2
        (filter_ne_self_distinct (mem_distinctSecondOrderFinset.1 h))))
  have hE_step : ∀ m < N, E (m + 1) ≤ (1 + C₂ * τ) * E m + C₃ * τ ^ 2 := fun m hm ↦ by
    obtain ⟨hτT, hm1T⟩ := step_le_horizon hτ hNT hm
    have ht_mid := midpointTime_mem_Icc hτ hNT hm le_rfl
    have hα_mid : ∀ j ∈ Finset.range (m + 1), ‖α (midpointTime τ m) (midpointTime τ j)‖ ≤ C_α :=
      fun j hj ↦ hCα _ ht_mid _
        (midpointTime_mem_Icc hτ hNT hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    refine Finset.sup'_le _ _ fun σ hσ_mem ↦ ?_
    have hσ := mem_retainedSecondOrderFinset.1 hσ_mem
    dsimp [e]; rw [retainedSecondOrderState_succ, fullSecondOrderState_succ, if_true_eq hσ,
      if_true_eq (isRetainedSecondOrderConfig_to_full hσ), ← map_sub]
    let dB := secondOrderFullMemoryOp L α τ m (fullSecondOrderMidState L α z ψ₀ τ m) σ -
      secondOrderRetainedMemoryOp L α τ m (fullSecondOrderMidState L α z ψ₀ τ m) σ
    rw [show (retainedSecondOrderMidState L α z ψ₀ τ m σ + (τ : ℂ) •
          secondOrderRetainedMemoryOp L α τ m (retainedSecondOrderMidState L α z ψ₀ τ m) σ) -
        (fullSecondOrderMidState L α z ψ₀ τ m σ + (τ : ℂ) •
          secondOrderFullMemoryOp L α τ m (fullSecondOrderMidState L α z ψ₀ τ m) σ) =
        eHat m σ + (τ : ℂ) • secondOrderRetainedMemoryOp L α τ m (eHat m) σ - (τ : ℂ) • dB by
      rw [← secondOrderRetainedMemoryOp_sub]; dsimp [eHat, dB]; rw [smul_sub, smul_sub]; abel]
    have hret : r₀ ^ σ.card * ‖(τ : ℂ) • secondOrderRetainedMemoryOp L α τ m (eHat m) σ‖ ≤
        K_E * τ * EHat m := by
      rw [secondOrderRetainedMemoryOp_eq_sum]
      refine weighted_horizon_mem_bound hCL_pos.le hCα_pos.le hτ hr0_pos (hEHat_nn m)
        (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (m + 1))) hm1T
        (norm_weighted_memory_sum_le _ (eHat m) σ hτ hCα_pos.le
          (div_nonneg (hEHat_nn m) (pow_nonneg hr0_pos.le (σ.card + 1))) (hCL _ ht_mid)
          (fun j hj ↦ hα_mid j (Finset.mem_filter.1 hj).1) fun j hj ↦
            (le_div_iff₀' (pow_pos hr0_pos (σ.card + 1))).2 <| by
              simpa [Multiset.card_cons] using Finset.le_sup' (fun η ↦ r₀ ^ η.card * ‖eHat m η‖)
                (mem_retainedSecondOrderFinset.2 (Finset.mem_filter.1 hj).2))
    have hdef : r₀ ^ σ.card * ‖(τ : ℂ) • dB‖ ≤ C₁ * τ ^ 2 := by
      dsimp [dB]; rw [secondOrderMemoryDefect_eq_sum]
      have hcard_le : (((Finset.range (m + 1)).filter
          fun j ↦ ¬ isRetainedSecondOrderConfig (m + 1) (j ::ₘ σ)).card : ℝ) ≤ (σ.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (omitted_filter_subset_toFinset hσ)).trans
          (Multiset.toFinset_card_le σ)
      refine (norm_omitted_memory_geom_le _ (fullSecondOrderMidState L α z ψ₀ τ m) σ hτ
        hCα_pos.le hr0_pos.le (inv_pos.2 hM_pos) hCφ_pos.le
        (by rw [div_inv_eq_mul, hr0M]; norm_num) hcard_le (hCL _ ht_mid)
        (fun j hj ↦ hα_mid j (Finset.mem_filter.1 hj).1) fun j hj ↦ ?_).trans_eq
        (by dsimp [C₁]; ring)
      refine (hφ_lvl τ N hτ hNT m hm (j ::ₘ σ) ((isFullSecondOrderConfig_iff _ _).2 fun x hx ↦ by
        rcases Multiset.mem_cons.1 hx with rfl | hx' <;>
          [exact Finset.mem_range.1 (Finset.mem_filter.1 hj).1;
           exact (isFullSecondOrderConfig_iff _ _).1
             (isRetainedSecondOrderConfig_to_full hσ) x hx'])).trans ?_
      rw [Multiset.card_cons, div_eq_mul_inv, inv_pow, inv_inv]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM1_le_M _) hCφ_pos.le
    have hcomb : r₀ ^ σ.card * ‖eHat m σ + (τ : ℂ) •
        secondOrderRetainedMemoryOp L α τ m (eHat m) σ - (τ : ℂ) • dB‖ ≤
        (1 + K_E * τ) * ((1 + C_U * τ) * E m) + C₁ * τ ^ 2 := by
      have htri := mul_le_mul_of_nonneg_left ((norm_sub_le (eHat m σ + (τ : ℂ) •
          secondOrderRetainedMemoryOp L α τ m (eHat m) σ) ((τ : ℂ) • dB)).trans
        (add_le_add (norm_add_le _ _) le_rfl)) (pow_nonneg hr0_pos.le σ.card)
      rw [mul_add, mul_add] at htri
      have hsup := Finset.le_sup' (fun η : Multiset ℕ ↦ r₀ ^ η.card * ‖eHat m η‖) hσ_mem
      linarith [mul_le_mul_of_nonneg_left (hEHat_le m hm) (show 0 ≤ 1 + K_E * τ by positivity)]
    exact (step_gronwall_combine hCU_pos.le (by positivity) (hE_nn m)
      (mul_nonneg hC1_pos.le (sq_nonneg τ)) hτ hτT
      ((mul_le_mul_of_nonneg_left (norm_halfStepPropagator_apply_le hτ hτT hCA_pos.le
        (hCA _ ht_mid) _) (pow_nonneg hr0_pos.le σ.card)).trans_eq (by ring))
      hcomb).trans_eq (by dsimp [C₂, C₃]; ring)
  have hE_bound := gronwall_exp_mul_pow
    (quadGrowthConst_pos hCU_pos (by positivity) hT).le (by positivity) hτ hNT hE0 hE_step
  have hF_step : ∀ m < N, F (m + 1) ≤ (1 + C₅ * τ) * F m + C₆ * τ ^ 3 := fun m hm ↦ by
    obtain ⟨hτT, hm1T⟩ := step_le_horizon hτ hNT hm
    have ht_mid := midpointTime_mem_Icc hτ hNT hm le_rfl
    have hα_mid : ∀ j ∈ Finset.range (m + 1), ‖α (midpointTime τ m) (midpointTime τ j)‖ ≤ C_α :=
      fun j hj ↦ hCα _ ht_mid _
        (midpointTime_mem_Icc hτ hNT hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    refine Finset.sup'_le _ _ fun σ hσ_mem ↦ ?_
    have hσ_dist := mem_distinctSecondOrderFinset.1 hσ_mem
    have hσ := (isRetainedSecondOrderConfig_iff_distinct_or_pair (m + 1) σ).2 (Or.inl hσ_dist)
    dsimp [e]; rw [retainedSecondOrderState_succ, fullSecondOrderState_succ, if_true_eq hσ,
      if_true_eq (isRetainedSecondOrderConfig_to_full hσ), ← map_sub]
    rw [show (retainedSecondOrderMidState L α z ψ₀ τ m σ + (τ : ℂ) •
          secondOrderRetainedMemoryOp L α τ m (retainedSecondOrderMidState L α z ψ₀ τ m) σ) -
        (fullSecondOrderMidState L α z ψ₀ τ m σ + (τ : ℂ) •
          secondOrderFullMemoryOp L α τ m (fullSecondOrderMidState L α z ψ₀ τ m) σ) =
        eHat m σ + (τ : ℂ) • secondOrderRetainedMemoryOp L α τ m (eHat m) σ by
      rw [secondOrderFullMemoryOp_eq_retained_of_distinct L α τ m _ hσ_dist,
        ← secondOrderRetainedMemoryOp_sub]; dsimp [eHat]; rw [smul_sub]; abel]
    let memPart (p : ℕ → Prop) [DecidablePred p] : H :=
      -(ContinuousLinearMap.adjoint (L (midpointTime τ m)))
        (∑ j ∈ (Finset.range (m + 1)).filter p, (((τ * midpointWeight m j : ℝ) : ℂ) *
          α (midpointTime τ m) (midpointTime τ j)) • eHat m (j ::ₘ σ))
    have hmem_split : secondOrderRetainedMemoryOp L α τ m (eHat m) σ =
        memPart (· ∉ σ) + memPart (· ∈ σ) := by
      dsimp [memPart]; rw [secondOrderRetainedMemoryOp_eq_sum, Finset.filter_eq_self.2
        fun j hj ↦ isRetainedSecondOrderConfig_cons_of_distinct hσ_dist
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
        ← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (· ∈ σ), map_add, neg_add]
      abel
    have hout : r₁ ^ σ.card * ‖(τ : ℂ) • memPart (· ∉ σ)‖ ≤ K_F * τ * FHat m :=
      weighted_horizon_mem_bound hCL_pos.le hCα_pos.le hτ hr1_pos (hFHat_nn m)
        (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (m + 1))) hm1T
        (norm_weighted_memory_sum_le _ (eHat m) σ hτ hCα_pos.le
          (div_nonneg (hFHat_nn m) (pow_nonneg hr1_pos.le (σ.card + 1))) (hCL _ ht_mid)
          (fun j hj ↦ hα_mid j (Finset.mem_filter.1 hj).1) fun j hj ↦
            (le_div_iff₀' (pow_pos hr1_pos (σ.card + 1))).2 <| by
              obtain ⟨hj_lt, hj_not⟩ := Finset.mem_filter.1 hj
              obtain ⟨hnd, hlt⟩ := (isDistinctSecondOrderConfig_iff _ _).1 hσ_dist
              simpa [Multiset.card_cons] using Finset.le_sup' (fun η ↦ r₁ ^ η.card * ‖eHat m η‖)
                (mem_distinctSecondOrderFinset.2 ((isDistinctSecondOrderConfig_iff _ _).2
                  ⟨Multiset.nodup_cons.2 ⟨hj_not, hnd⟩, fun x hx ↦ (Multiset.mem_cons.1 hx).elim
                    (fun e ↦ e ▸ Finset.mem_range.1 hj_lt) (hlt x)⟩)))
    have hin : r₁ ^ σ.card * ‖(τ : ℂ) • memPart (· ∈ σ)‖ ≤ C₄ * τ ^ 2 * EHat m := by
      have hcard_in : (((Finset.range (m + 1)).filter (· ∈ σ)).card : ℝ) ≤ (σ.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card fun j hj ↦
          Multiset.mem_toFinset.2 (Finset.mem_filter.1 hj).2).trans (Multiset.toFinset_card_le σ)
      exact (norm_omitted_memory_geom_le _ (eHat m) σ hτ hCα_pos.le hr1_pos.le hr0_pos
        (hEHat_nn m) (by rw [hr1_div_r0]; norm_num) hcard_in (hCL _ ht_mid)
        (fun j hj ↦ hα_mid j (Finset.mem_filter.1 hj).1) fun j hj ↦
          (le_div_iff₀' (pow_pos hr0_pos (σ.card + 1))).2 <| by
            simpa [Multiset.card_cons] using Finset.le_sup' (fun η ↦ r₀ ^ η.card * ‖eHat m η‖)
              (mem_retainedSecondOrderFinset.2 (isRetainedSecondOrderConfig_cons_of_distinct
                hσ_dist (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))))
        ).trans_eq (by dsimp [C₄])
    have hcomb : r₁ ^ σ.card * ‖eHat m σ + (τ : ℂ) •
        secondOrderRetainedMemoryOp L α τ m (eHat m) σ‖ ≤
        (1 + K_F * τ) * ((1 + C_U * τ) * F m) + C₄ * ((1 + C_U * T) * C_E) * τ ^ 3 := by
      have htri := mul_le_mul_of_nonneg_left ((norm_add_le (eHat m σ)
          ((τ : ℂ) • (memPart (· ∉ σ) + memPart (· ∈ σ)))).trans
        (add_le_add le_rfl ((congrArg norm (smul_add (τ : ℂ) _ _)).trans_le
          (norm_add_le _ _)))) (pow_nonneg hr1_pos.le σ.card)
      rw [mul_add, mul_add] at htri
      have hCU_T : 1 + C_U * τ ≤ 1 + C_U * T := by
        linarith [mul_le_mul_of_nonneg_left hτT hCU_pos.le]
      have hEHat_T : EHat m ≤ (1 + C_U * T) * C_E * τ :=
        ((hEHat_le m hm).trans (mul_le_mul hCU_T (hE_bound m hm.le) (hE_nn m)
          (by positivity))).trans_eq (by dsimp [C_E, C₂]; ring)
      have hsup := Finset.le_sup' (fun η : Multiset ℕ ↦ r₁ ^ η.card * ‖eHat m η‖) hσ_mem
      rw [hmem_split]
      linarith [mul_le_mul_of_nonneg_left (hFHat_le m hm) (show 0 ≤ 1 + K_F * τ by positivity),
        mul_le_mul_of_nonneg_left hEHat_T (show 0 ≤ C₄ * τ ^ 2 by positivity)]
    exact (step_gronwall_combine hCU_pos.le (by positivity) (hF_nn m) (mul_nonneg
      (mul_nonneg hC4_pos.le (mul_nonneg (by positivity) hCE_pos.le)) (pow_nonneg hτ 3)) hτ hτT
      ((mul_le_mul_of_nonneg_left (norm_halfStepPropagator_apply_le hτ hτT hCA_pos.le
        (hCA _ ht_mid) _) (pow_nonneg hr1_pos.le σ.card)).trans_eq (by ring))
      hcomb).trans_eq (by dsimp [C₅, C₆]; ring)
  intro n hn
  exact (show ‖e n 0‖ ≤ F n by
    simpa using Finset.le_sup' (fun σ : Multiset ℕ ↦ r₁ ^ σ.card * ‖e n σ‖)
      (empty_mem_distinctSecondOrderFinset n)).trans
    (gronwall_exp_mul_pow (quadGrowthConst_pos hCU_pos (by positivity) hT).le
      (by positivity) hτ hNT hF0 hF_step n hn)

/-- At step `n = 0`, the retained second-order configuration set `\mathcal{D}_0^{[2]}`
consists solely of the empty configuration. -/
@[simp] theorem retainedSecondOrderFinset_zero_eq : retainedSecondOrderFinset 0 = {0} := by
  ext σ; simp only [mem_retainedSecondOrderFinset, Finset.mem_singleton]
  exact ⟨fun h ↦ isFullSecondOrderConfig_zero.1 (isRetainedSecondOrderConfig_to_full h),
    fun h ↦ h ▸ mem_retainedSecondOrderFinset.1 (empty_mem_retainedSecondOrderFinset 0)⟩

/-- At step `n = 1`, the retained second-order configuration set `\mathcal{D}_1^{[2]}`
consists of `\emptyset`, `\{0\}`, and `\{0, 0\}`. -/
theorem retainedSecondOrderFinset_one_eq :
    retainedSecondOrderFinset 1 = insert 0 (insert {0} {0 ::ₘ {0}}) := by
  ext σ; simp only [mem_retainedSecondOrderFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases (isRetainedSecondOrderConfig_iff_distinct_or_pair 1 σ).1 h with
      ⟨hnd, hlt⟩ | ⟨η, s, ⟨_, hη⟩, hs, hnot, rfl⟩
    · have hother : ∀ a ≠ 0, σ.count a = 0 := fun a ha ↦
        Multiset.count_eq_zero.2 fun hm ↦ ha (Nat.lt_one_iff.1 (hlt a hm))
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Multiset.nodup_iff_count_le_one.1 hnd 0) with
        h0 | h1
      · refine Or.inl (Multiset.ext.2 fun a ↦ ?_)
        rcases eq_or_ne a 0 with rfl | ha <;> [simp [h0]; simp [hother a ha]]
      · refine Or.inr (Or.inl (Multiset.ext.2 fun a ↦ ?_))
        rcases eq_or_ne a 0 with rfl | ha <;>
          [simp [h1]; simp [hother a ha, Multiset.count_singleton, if_false_eq ha]]
    · obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
      obtain rfl : η = 0 := Multiset.eq_zero_iff_forall_notMem.2 fun j hj ↦
        hnot (Nat.lt_one_iff.1 (hη j hj) ▸ hj)
      exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact mem_retainedSecondOrderFinset.1 (empty_mem_retainedSecondOrderFinset 1)
    · exact isRetainedSecondOrderConfig_cons_self (by simp [isRetainedSecondOrderConfig_iff])
    · exact (isRetainedSecondOrderConfig_iff_distinct_or_pair 1 _).2
        (Or.inr ⟨0, 0, by simp [isDistinctSecondOrderConfig_iff], zero_lt_one, by simp, rfl⟩)

end PropagatorAndMemory

end Papers.arxiv_2607_25427

end
