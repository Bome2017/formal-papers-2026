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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Numerical Truncation and Computational Complexity for NMQSD

Formalization of Section 4 and Table `\ref{tab:complexity}`
of Zhenning Cai and Quanhui Zhu, *"A General First- and Second-Order Numerical Solver for
Non-Markovian Quantum State Diffusion"* (`arXiv:2607.25427v1`).

## Main declarations

* `Papers.arxiv_2607_25427.inMemoryWindow`, `Papers.arxiv_2607_25427.withinHierarchyLevel`.
* `Papers.arxiv_2607_25427.FirstOrderTruncConfig`,
  `Papers.arxiv_2607_25427.FirstOrderTruncConfig.empty`,
  `Papers.arxiv_2607_25427.FirstOrderTruncConfig.empty_def`,
  `Papers.arxiv_2607_25427.SecondOrderTruncConfig`,
  `Papers.arxiv_2607_25427.SecondOrderTruncConfig.empty`,
  `Papers.arxiv_2607_25427.SecondOrderTruncConfig.empty_def`,
  `Papers.arxiv_2607_25427.SecondOrderTruncConfig.multiplicity`,
  `Papers.arxiv_2607_25427.SecondOrderTruncConfig.multiplicity_def`,
  `Papers.arxiv_2607_25427.exists_nonempty_firstOrderTruncConfig`,
  `Papers.arxiv_2607_25427.exists_nonempty_secondOrderTruncConfig`.
* `Papers.arxiv_2607_25427.card_firstOrderUntruncConfig`,
  `Papers.arxiv_2607_25427.card_firstOrderTruncConfig`,
  `Papers.arxiv_2607_25427.card_secondOrderTruncConfig`,
  `Papers.arxiv_2607_25427.card_secondOrderUntruncConfig`,
  `Papers.arxiv_2607_25427.card_firstOrderTruncConfig_le`,
  `Papers.arxiv_2607_25427.card_secondOrderTruncConfig_le`.
* `Papers.arxiv_2607_25427.firstOrderStepCost`,
  `Papers.arxiv_2607_25427.firstOrderStepCost_def`,
  `Papers.arxiv_2607_25427.secondOrderStepCost`,
  `Papers.arxiv_2607_25427.secondOrderStepCost_def`,
  `Papers.arxiv_2607_25427.firstOrderStepCost_untrunc_le`,
  `Papers.arxiv_2607_25427.firstOrderStepCost_truncK_le`,
  `Papers.arxiv_2607_25427.firstOrderStepCost_trunc_le`,
  `Papers.arxiv_2607_25427.secondOrderStepCost_untrunc_le`,
  `Papers.arxiv_2607_25427.secondOrderStepCost_truncK_le`,
  `Papers.arxiv_2607_25427.secondOrderStepCost_trunc_le`.

## Source correspondence

* Section 4 & Table `\ref{tab:complexity}`:
  `inMemoryWindow` through `secondOrderStepCost_truncK_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2607_25427

/-! ### Section 4: Numerical Truncation and Complexity -/

/-- Sliding memory window condition $s \in [t - K\tau, t]$ with memory depth $K$ and step $\tau$. -/
def inMemoryWindow (t : ℝ) (K : ℕ) (τ s : ℝ) : Prop := t - (K : ℝ) * τ ≤ s ∧ s ≤ t

@[simp] theorem inMemoryWindow_def (t : ℝ) (K : ℕ) (τ s : ℝ) :
    inMemoryWindow t K τ s ↔ t - (K : ℝ) * τ ≤ s ∧ s ≤ t := Iff.rfl

/-- The current time `t` belongs to its own sliding memory window when `0 ≤ τ`. -/
theorem inMemoryWindow_self (t : ℝ) (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : inMemoryWindow t K τ t :=
  ⟨sub_le_self t (mul_nonneg (Nat.cast_nonneg K) hτ), le_rfl⟩

/-- Grid characterization of the sliding memory window for $t_n = n\tau$ and $s_j = j\tau$. -/
theorem inMemoryWindow_grid_iff {n K j : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    inMemoryWindow ((n : ℝ) * τ) K τ ((j : ℝ) * τ) ↔ n ≤ j + K ∧ j ≤ n := by
  rw [inMemoryWindow_def]
  have h1 : (n : ℝ) * τ - (K : ℝ) * τ ≤ (j : ℝ) * τ ↔ n ≤ j + K := by
    rw [show (n : ℝ) * τ - (K : ℝ) * τ = ((n : ℝ) - (K : ℝ)) * τ by ring,
      mul_le_mul_iff_left₀ hτ, sub_le_iff_le_add]; exact_mod_cast Iff.rfl
  exact and_congr h1 (by rw [mul_le_mul_iff_left₀ hτ]; exact_mod_cast Iff.rfl)

/-- Hierarchy-level truncation condition $|\sigma| \le M$. -/
def withinHierarchyLevel (k M : ℕ) : Prop := k ≤ M

@[simp] theorem withinHierarchyLevel_def (k M : ℕ) : withinHierarchyLevel k M ↔ k ≤ M := Iff.rfl

/-- Truncated first-order auxiliary-state configuration: a distinct subset of `Fin K` of
cardinality at most `M`. -/
@[ext]
structure FirstOrderTruncConfig (K M : ℕ) where
  /-- Distinct active time-step indices within the $K$-step memory window. -/
  labels : Finset (Fin K)
  /-- Hierarchy-level truncation bound $|\sigma| \le M$. -/
  card_le : labels.card ≤ M
  deriving DecidableEq

/-- Empty configuration $\sigma = \emptyset$ in `FirstOrderTruncConfig K M`. -/
def FirstOrderTruncConfig.empty (K M : ℕ) : FirstOrderTruncConfig K M := ⟨∅, Nat.zero_le M⟩

/-- Unfolding lemma for `FirstOrderTruncConfig.empty`. -/
theorem FirstOrderTruncConfig.empty_def (K M : ℕ) :
    FirstOrderTruncConfig.empty K M = ⟨∅, Nat.zero_le M⟩ := rfl

instance instInhabitedFirstOrderTruncConfig (K M : ℕ) :
    Inhabited (FirstOrderTruncConfig K M) :=
  ⟨FirstOrderTruncConfig.empty K M⟩

instance instFintypeFirstOrderTruncConfig (K M : ℕ) :
    Fintype (FirstOrderTruncConfig K M) :=
  Fintype.ofEquiv (Σ m : Fin (M + 1),
      { σ : Finset (Fin K) // σ ∈ (Finset.univ : Finset (Fin K)).powersetCard m.val })
    { toFun := fun ⟨m, σ⟩ =>
        ⟨σ.1, by rw [(Finset.mem_powersetCard.mp σ.2).2]; exact Nat.le_of_lt_succ m.isLt⟩
      invFun := fun c => ⟨⟨c.labels.card, Nat.lt_succ_of_le c.card_le⟩,
        ⟨c.labels, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩
      left_inv := fun ⟨⟨m, _⟩, ⟨σ, hσ⟩⟩ => by
        have hcard : σ.card = m := (Finset.mem_powersetCard.mp hσ).2; subst hcard; rfl
      right_inv := fun _ => FirstOrderTruncConfig.ext rfl }

/-- Non-degenerate configuration witness in `FirstOrderTruncConfig K M` with nonempty
`labels` for `2 ≤ K` and `1 ≤ M`. -/
theorem exists_nonempty_firstOrderTruncConfig {K M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) :
    ∃ c : FirstOrderTruncConfig K M, c.labels.Nonempty := by
  let s : Fin K := ⟨0, by omega⟩
  exact ⟨⟨{s}, by simpa using hM⟩, ⟨s, Finset.mem_singleton_self s⟩⟩

/-- Truncated second-order auxiliary-state configuration: a distinct subset
`labels : Finset (Fin K)` with `labels.card ≤ M`, plus at most one repeated label in `labels`. -/
@[ext]
structure SecondOrderTruncConfig (K M : ℕ) where
  /-- Distinct active time-step indices within the $K$-step memory window. -/
  labels : Finset (Fin K)
  /-- Hierarchy-level bound $m \le M$ on the number of distinct labels. -/
  card_le : labels.card ≤ M
  /-- Optional single repeated time-step index. -/
  repeated : Option (Fin K)
  /-- Any repeated index must belong to `labels`. -/
  repeated_mem : ∀ s, repeated = some s → s ∈ labels
  deriving DecidableEq

/-- Empty configuration $\sigma = \emptyset$ in `SecondOrderTruncConfig K M`. -/
def SecondOrderTruncConfig.empty (K M : ℕ) : SecondOrderTruncConfig K M :=
  ⟨∅, Nat.zero_le M, none, fun _ h => by simp at h⟩

/-- Unfolding lemma for `SecondOrderTruncConfig.empty`. -/
theorem SecondOrderTruncConfig.empty_def (K M : ℕ) :
    SecondOrderTruncConfig.empty K M = ⟨∅, Nat.zero_le M, none, fun _ h => by simp at h⟩ := rfl

instance instInhabitedSecondOrderTruncConfig (K M : ℕ) :
    Inhabited (SecondOrderTruncConfig K M) :=
  ⟨SecondOrderTruncConfig.empty K M⟩

/-- Total number of labels counted with multiplicity in a second-order configuration. -/
def SecondOrderTruncConfig.multiplicity {K M : ℕ} (c : SecondOrderTruncConfig K M) : ℕ :=
  c.labels.card + match c.repeated with | none => 0 | some _ => 1

/-- Unfolding lemma for `SecondOrderTruncConfig.multiplicity`. -/
@[simp] theorem SecondOrderTruncConfig.multiplicity_def {K M : ℕ}
    (c : SecondOrderTruncConfig K M) :
    c.multiplicity = c.labels.card + match c.repeated with | none => 0 | some _ => 1 := rfl

instance instFintypeSecondOrderTruncConfig (K M : ℕ) :
    Fintype (SecondOrderTruncConfig K M) :=
  Fintype.ofEquiv (Σ m : Fin (M + 1),
      Σ σ : { σ : Finset (Fin K) // σ ∈ (Finset.univ : Finset (Fin K)).powersetCard m.val },
        Option σ.1)
    { toFun := fun ⟨m, σ, rep⟩ =>
        ⟨σ.1, by rw [(Finset.mem_powersetCard.mp σ.2).2]; exact Nat.le_of_lt_succ m.isLt,
          rep.map Subtype.val, fun s hs => by
            rcases Option.map_eq_some_iff.mp hs with ⟨⟨s', hs'⟩, _, rfl⟩; exact hs'⟩
      invFun := fun c => ⟨⟨c.labels.card, Nat.lt_succ_of_le c.card_le⟩,
        ⟨c.labels, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
        match h : c.repeated with | none => none | some s => some ⟨s, c.repeated_mem s h⟩⟩
      left_inv := fun ⟨⟨m, _⟩, ⟨σ, hσ⟩, rep⟩ => by
        have hcard : σ.card = m := (Finset.mem_powersetCard.mp hσ).2
        subst hcard; rcases rep with _ | ⟨s, hs⟩ <;> rfl
      right_inv := fun ⟨_, _, rep, _⟩ => by rcases rep with _ | s <;> rfl }

/-- Non-degenerate configuration witness in `SecondOrderTruncConfig K M` with nonempty
`labels`, a repeated label `some s`, and total multiplicity at least `2` for `2 ≤ K` and
`1 ≤ M`. -/
theorem exists_nonempty_secondOrderTruncConfig {K M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) :
    ∃ c : SecondOrderTruncConfig K M,
      c.labels.Nonempty ∧ c.repeated.isSome ∧ 2 ≤ c.multiplicity := by
  let s : Fin K := ⟨0, by omega⟩
  refine ⟨⟨{s}, by simpa using hM, some s, fun t ht => by
    cases ht; exact Finset.mem_singleton_self s⟩, ⟨s, Finset.mem_singleton_self s⟩, rfl, ?_⟩
  simp

/-- Exact untruncated first-order configuration count $\mathcal{N}_1(q) = 2^q$. -/
theorem card_firstOrderUntruncConfig (q : ℕ) : Fintype.card (Finset (Fin q)) = 2 ^ q := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-- Exact truncated first-order configuration count
$\mathcal{N}_1(K, M) = \sum_{m=0}^M \binom{K}{m}$. -/
theorem card_firstOrderTruncConfig (K M : ℕ) :
    Fintype.card (FirstOrderTruncConfig K M) = ∑ m ∈ Finset.range (M + 1), Nat.choose K m := by
  let e : FirstOrderTruncConfig K M ≃ Σ m : Fin (M + 1),
      { σ : Finset (Fin K) // σ ∈ (Finset.univ : Finset (Fin K)).powersetCard m.val } :=
    { toFun := fun c => ⟨⟨c.labels.card, Nat.lt_succ_of_le c.card_le⟩,
        ⟨c.labels, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩
      invFun := fun x =>
        ⟨x.2.1, (Finset.mem_powersetCard.mp x.2.2).2.symm ▸ Nat.le_of_lt_succ x.1.isLt⟩
      left_inv := fun _ => FirstOrderTruncConfig.ext rfl
      right_inv := fun ⟨⟨m, _⟩, ⟨σ, hσ⟩⟩ => by
        have h : σ.card = m := (Finset.mem_powersetCard.mp hσ).2; subst h; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun m =>
    Fintype.card { σ : Finset (Fin K) // σ ∈ (Finset.univ : Finset (Fin K)).powersetCard m })]
  exact Finset.sum_congr rfl fun m _ => by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact truncated second-order configuration count
$\mathcal{N}_2(K, M) = \sum_{m=0}^M (m + 1)\binom{K}{m}$. -/
theorem card_secondOrderTruncConfig (K M : ℕ) :
    Fintype.card (SecondOrderTruncConfig K M) =
      ∑ m ∈ Finset.range (M + 1), (m + 1) * Nat.choose K m := by
  let e : SecondOrderTruncConfig K M ≃ Σ m : Fin (M + 1),
      Σ σ : { σ : Finset (Fin K) // σ ∈ (Finset.univ : Finset (Fin K)).powersetCard m.val },
        Option σ.1 :=
    { toFun := fun c => ⟨⟨c.labels.card, Nat.lt_succ_of_le c.card_le⟩,
        ⟨c.labels, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
        match h : c.repeated with | none => none | some s => some ⟨s, c.repeated_mem s h⟩⟩
      invFun := fun x => ⟨x.2.1.1,
        (Finset.mem_powersetCard.mp x.2.1.2).2.symm ▸ Nat.le_of_lt_succ x.1.isLt,
        x.2.2.map Subtype.val, fun s hs => by
          rcases Option.map_eq_some_iff.mp hs with ⟨⟨s', hs'⟩, _, rfl⟩; exact hs'⟩
      left_inv := fun ⟨_, _, rep, _⟩ => by rcases rep with _ | s <;> rfl
      right_inv := fun ⟨⟨m, _⟩, ⟨σ, hσ⟩, rep⟩ => by
        have h : σ.card = m := (Finset.mem_powersetCard.mp hσ).2
        subst h; rcases rep with _ | ⟨s, hs⟩ <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun m =>
    Fintype.card (Σ σ : { σ : Finset (Fin K) //
      σ ∈ (Finset.univ : Finset (Fin K)).powersetCard m }, Option σ.1))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.card_sigma]
  simp_rw [show ∀ σ : { σ : Finset (Fin K) //
      σ ∈ (Finset.univ : Finset (Fin K)).powersetCard m }, Fintype.card (Option σ.1) = m + 1
    from fun σ => by
      rw [Fintype.card_option, Fintype.card_coe, (Finset.mem_powersetCard.mp σ.2).2, add_comm]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private theorem two_mul_sum_mul_choose (K : ℕ) :
    2 * ∑ m ∈ Finset.range (K + 1), m * Nat.choose K m = K * 2 ^ K := by
  have hrefl : ∑ m ∈ Finset.range (K + 1), m * Nat.choose K m =
      ∑ m ∈ Finset.range (K + 1), (K - m) * Nat.choose K m := by
    rw [← Finset.sum_range_reflect (fun m => m * Nat.choose K m) (K + 1)]
    exact Finset.sum_congr rfl fun m hm => by
      simp only [Nat.add_succ_sub_one, add_zero]
      rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [two_mul]; nth_rw 2 [hrefl]; rw [← Finset.sum_add_distrib]
  rw [show ∑ m ∈ Finset.range (K + 1), (m * Nat.choose K m + (K - m) * Nat.choose K m) =
      ∑ m ∈ Finset.range (K + 1), K * Nat.choose K m from Finset.sum_congr rfl fun m hm => by
    rw [← add_mul, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]]
  rw [← Finset.mul_sum, Nat.sum_range_choose]

/-- Closed-form untruncated second-order configuration count
$2\,\mathcal{N}_2(K, K) = (K + 2) 2^K$ ($\mathcal{O}(K 2^K)$ in Table `\ref{tab:complexity}`). -/
theorem card_secondOrderUntruncConfig (K : ℕ) :
    2 * Fintype.card (SecondOrderTruncConfig K K) = (K + 2) * 2 ^ K := by
  rw [card_secondOrderTruncConfig, show ∑ m ∈ Finset.range (K + 1), (m + 1) * Nat.choose K m =
    (∑ m ∈ Finset.range (K + 1), m * Nat.choose K m) +
    (∑ m ∈ Finset.range (K + 1), Nat.choose K m) by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by ring,
    mul_add, two_mul_sum_mul_choose, Nat.sum_range_choose]; ring

private lemma two_pow_le_succ_factorial (k : ℕ) : 2 ^ k ≤ Nat.factorial (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma sum_range_pow_two_succ_le (M : ℕ) :
    ∑ k ∈ Finset.range M, 2 ^ (k + 1) ≤ 2 * 2 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by ring
    omega

private lemma sum_range_choose_le_three_mul_pow {K M : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.range (M + 1), Nat.choose K m ≤ 3 * K ^ M := by
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < 2) M)
  rw [Finset.mul_sum, Finset.sum_range_succ']
  have h0 : 2 ^ M * Nat.choose K 0 ≤ 2 ^ M * K ^ M := by
    simpa using Nat.le_mul_of_pos_right (2 ^ M) (pow_pos hK M)
  have hrest : ∑ k ∈ Finset.range M, 2 ^ M * Nat.choose K (k + 1) ≤
      (∑ k ∈ Finset.range M, 2 ^ (M - k)) * K ^ M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hsplit : 2 ^ M = 2 ^ (M - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
    have hfac : 2 ^ k * Nat.choose K (k + 1) ≤ K ^ (k + 1) := by
      calc 2 ^ k * Nat.choose K (k + 1)
          ≤ Nat.factorial (k + 1) * Nat.choose K (k + 1) :=
            Nat.mul_le_mul_right _ (two_pow_le_succ_factorial k)
        _ = K.descFactorial (k + 1) := (Nat.descFactorial_eq_factorial_mul_choose K (k + 1)).symm
        _ ≤ K ^ (k + 1) := Nat.descFactorial_le_pow K (k + 1)
    calc 2 ^ M * Nat.choose K (k + 1)
        = 2 ^ (M - k) * (2 ^ k * Nat.choose K (k + 1)) := by rw [hsplit, mul_assoc]
      _ ≤ 2 ^ (M - k) * K ^ (k + 1) := Nat.mul_le_mul_left _ hfac
      _ ≤ 2 ^ (M - k) * K ^ M :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (Nat.succ_le_of_lt hk_lt))
  have hrefl : ∑ k ∈ Finset.range M, 2 ^ (M - k) = ∑ k ∈ Finset.range M, 2 ^ (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => 2 ^ (k + 1)) M]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < M := Finset.mem_range.mp hk
    congr 1; omega
  have hsum_pow : ∑ k ∈ Finset.range M, 2 ^ (M - k) ≤ 2 * 2 ^ M := by
    rw [hrefl]; exact sum_range_pow_two_succ_le M
  calc (∑ k ∈ Finset.range M, 2 ^ M * Nat.choose K (k + 1)) + 2 ^ M * Nat.choose K 0
      ≤ (∑ k ∈ Finset.range M, 2 ^ (M - k)) * K ^ M + 2 ^ M * K ^ M := Nat.add_le_add hrest h0
    _ ≤ (2 * 2 ^ M) * K ^ M + 2 ^ M * K ^ M :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hsum_pow) _
    _ = 2 ^ M * (3 * K ^ M) := by ring

/-- Polynomial upper bound $\mathcal{N}_1(K, M) \le 3 K^M = \mathcal{O}(K^M)$ for
$1 \le K$. -/
theorem card_firstOrderTruncConfig_le {K M : ℕ} (hK : 1 ≤ K) :
    Fintype.card (FirstOrderTruncConfig K M) ≤ 3 * K ^ M := by
  rw [card_firstOrderTruncConfig]; exact sum_range_choose_le_three_mul_pow hK

/-- Polynomial upper bound $\mathcal{N}_2(K, M) \le 3(M + 1) K^M = \mathcal{O}(M K^M)$ for
$1 \le K$. -/
theorem card_secondOrderTruncConfig_le {K M : ℕ} (hK : 1 ≤ K) :
    Fintype.card (SecondOrderTruncConfig K M) ≤ 3 * (M + 1) * K ^ M := by
  rw [card_secondOrderTruncConfig]
  calc ∑ m ∈ Finset.range (M + 1), (m + 1) * Nat.choose K m
      ≤ ∑ m ∈ Finset.range (M + 1), (M + 1) * Nat.choose K m :=
        Finset.sum_le_sum fun m hm =>
          Nat.mul_le_mul_right _
            (Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) 1)
    _ = (M + 1) * ∑ m ∈ Finset.range (M + 1), Nat.choose K m := (Finset.mul_sum _ _ _).symm
    _ ≤ (M + 1) * (3 * K ^ M) := Nat.mul_le_mul_left _ (sum_range_choose_le_three_mul_pow hK)
    _ = 3 * (M + 1) * K ^ M := by ring

/-- Per-step transitions generated from a first-order configuration `c`:
1 propagation, 1 insertion, and `c.labels.card` pairings. -/
def FirstOrderTruncConfig.transitionCount {K M : ℕ} (c : FirstOrderTruncConfig K M) : ℕ :=
  c.labels.card + 2

@[simp] theorem FirstOrderTruncConfig.transitionCount_def {K M : ℕ}
    (c : FirstOrderTruncConfig K M) : c.transitionCount = c.labels.card + 2 := rfl

/-- Uniform upper bound `M + 2` on the per-step transition count of any first-order truncated
configuration. -/
theorem firstOrderTruncConfig_transitionCount_le {K M : ℕ} (c : FirstOrderTruncConfig K M) :
    c.transitionCount ≤ M + 2 := Nat.add_le_add_right c.card_le 2

/-- Per-step transitions generated from a second-order configuration `c`:
1 propagation/self-pairing, 1 single insertion, at most 1 double insertion, and
`2 * c.labels.card` ordinary/mixed pairings. -/
def SecondOrderTruncConfig.transitionCount {K M : ℕ} (c : SecondOrderTruncConfig K M) : ℕ :=
  2 * c.labels.card + if c.repeated.isSome then 2 else 3

@[simp] theorem SecondOrderTruncConfig.transitionCount_def {K M : ℕ}
    (c : SecondOrderTruncConfig K M) :
    c.transitionCount = 2 * c.labels.card + if c.repeated.isSome then 2 else 3 := rfl

/-- Uniform upper bound `2 * M + 3` on the per-step transition count of any second-order truncated
configuration. -/
theorem secondOrderTruncConfig_transitionCount_le {K M : ℕ} (c : SecondOrderTruncConfig K M) :
    c.transitionCount ≤ 2 * M + 3 := by
  rw [SecondOrderTruncConfig.transitionCount_def]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 c.card_le) (by split_ifs <;> omega)

/-- Total per-step transition count across `Ntraj` trajectories for the first-order scheme. -/
def firstOrderStepCost (Ntraj K M : ℕ) : ℕ :=
  Ntraj * ∑ c : FirstOrderTruncConfig K M, c.transitionCount

/-- Unfolding lemma for `firstOrderStepCost`. -/
theorem firstOrderStepCost_def (Ntraj K M : ℕ) :
    firstOrderStepCost Ntraj K M =
      Ntraj * ∑ c : FirstOrderTruncConfig K M, c.transitionCount := rfl

/-- Total per-step transition count across `Ntraj` trajectories for the second-order scheme. -/
def secondOrderStepCost (Ntraj K M : ℕ) : ℕ :=
  Ntraj * ∑ c : SecondOrderTruncConfig K M, c.transitionCount

/-- Unfolding lemma for `secondOrderStepCost`. -/
theorem secondOrderStepCost_def (Ntraj K M : ℕ) :
    secondOrderStepCost Ntraj K M =
      Ntraj * ∑ c : SecondOrderTruncConfig K M, c.transitionCount := rfl

private theorem stepCost_le_mul_card {α : Type*} [Fintype α] (Ntraj B : ℕ) (f : α → ℕ)
    (hf : ∀ a, f a ≤ B) : Ntraj * ∑ a : α, f a ≤ Ntraj * B * Fintype.card α := by
  rw [mul_assoc]; refine Nat.mul_le_mul_left Ntraj ((Finset.sum_le_sum fun a _ => hf a).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Untruncated / memory-truncated first-order step cost bound
$\mathcal{O}(N_{\mathrm{traj}} n 2^n)$ (and $\mathcal{O}(N_{\mathrm{traj}} K 2^K)$ for $n = K$). -/
theorem firstOrderStepCost_untrunc_le (Ntraj n : ℕ) :
    firstOrderStepCost Ntraj n n ≤ Ntraj * (n + 2) * 2 ^ n :=
  (stepCost_le_mul_card Ntraj (n + 2) _ firstOrderTruncConfig_transitionCount_le).trans
    (Nat.mul_le_mul_left _ (by rw [card_firstOrderTruncConfig, Nat.sum_range_choose]))

/-- Truncated first-order step cost bound
$\le 3 N_{\mathrm{traj}}(M + 2) K^M = \mathcal{O}(N_{\mathrm{traj}} M K^M)$ for $1 \le K$. -/
theorem firstOrderStepCost_trunc_le {Ntraj K M : ℕ} (hK : 1 ≤ K) :
    firstOrderStepCost Ntraj K M ≤ 3 * Ntraj * (M + 2) * K ^ M :=
  (show Ntraj * (M + 2) * (3 * K ^ M) = 3 * Ntraj * (M + 2) * K ^ M by ring) ▸
    (stepCost_le_mul_card Ntraj (M + 2) _ firstOrderTruncConfig_transitionCount_le).trans
      (Nat.mul_le_mul_left _ (card_firstOrderTruncConfig_le hK))

/-- Untruncated / memory-truncated second-order step cost bound
$\mathcal{O}(N_{\mathrm{traj}} n^2 2^n)$ (and $\mathcal{O}(N_{\mathrm{traj}} K^2 2^K)$ for
$n = K$). -/
theorem secondOrderStepCost_untrunc_le (Ntraj n : ℕ) :
    secondOrderStepCost Ntraj n n ≤ Ntraj * (2 * n + 3) * (n + 1) * 2 ^ n := by
  have hcard : Fintype.card (SecondOrderTruncConfig n n) ≤ (n + 1) * 2 ^ n := by
    have h := card_secondOrderUntruncConfig n
    have hle : (n + 2) * 2 ^ n ≤ 2 * ((n + 1) * 2 ^ n) :=
      (show 2 * ((n + 1) * 2 ^ n) = (2 * n + 2) * 2 ^ n by ring) ▸
        Nat.mul_le_mul_right _ (by omega)
    omega
  exact (mul_assoc (Ntraj * (2 * n + 3)) (n + 1) (2 ^ n)) ▸
    (stepCost_le_mul_card Ntraj (2 * n + 3) _
      secondOrderTruncConfig_transitionCount_le).trans (Nat.mul_le_mul_left _ hcard)

/-- Truncated second-order step cost bound
$\le 3 N_{\mathrm{traj}}(2M + 3)(M + 1) K^M = \mathcal{O}(N_{\mathrm{traj}} M^2 K^M)$ for
$1 \le K$. -/
theorem secondOrderStepCost_trunc_le {Ntraj K M : ℕ} (hK : 1 ≤ K) :
    secondOrderStepCost Ntraj K M ≤ 3 * Ntraj * (2 * M + 3) * (M + 1) * K ^ M :=
  (show Ntraj * (2 * M + 3) * (3 * (M + 1) * K ^ M) =
      3 * Ntraj * (2 * M + 3) * (M + 1) * K ^ M by ring) ▸
    (stepCost_le_mul_card Ntraj (2 * M + 3) _
      secondOrderTruncConfig_transitionCount_le).trans
      (Nat.mul_le_mul_left _ (card_secondOrderTruncConfig_le hK))

/-- Memory-truncated (`Trunc. K`, $M = K$) first-order step cost bound
$\le 3 N_{\mathrm{traj}} K 2^K = \mathcal{O}(N_{\mathrm{traj}} K 2^K)$ in
Table `\ref{tab:complexity}` for $1 \le K$. -/
theorem firstOrderStepCost_truncK_le {Ntraj K : ℕ} (hK : 1 ≤ K) :
    firstOrderStepCost Ntraj K K ≤ 3 * Ntraj * K * 2 ^ K := by
  calc firstOrderStepCost Ntraj K K
      ≤ Ntraj * (K + 2) * 2 ^ K := firstOrderStepCost_untrunc_le Ntraj K
    _ ≤ Ntraj * (3 * K) * 2 ^ K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 3 * Ntraj * K * 2 ^ K := by ring

/-- Memory-truncated (`Trunc. K`, $M = K$) second-order step cost bound
$\le 10 N_{\mathrm{traj}} K^2 2^K = \mathcal{O}(N_{\mathrm{traj}} K^2 2^K)$ in
Table `\ref{tab:complexity}` for $1 \le K$. -/
theorem secondOrderStepCost_truncK_le {Ntraj K : ℕ} (hK : 1 ≤ K) :
    secondOrderStepCost Ntraj K K ≤ 10 * Ntraj * K ^ 2 * 2 ^ K := by
  have hk_sq : K ≤ K ^ 2 := by nlinarith
  have hpoly : (2 * K + 3) * (K + 1) ≤ 10 * K ^ 2 := by nlinarith
  calc secondOrderStepCost Ntraj K K
      ≤ Ntraj * (2 * K + 3) * (K + 1) * 2 ^ K := secondOrderStepCost_untrunc_le Ntraj K
    _ = Ntraj * ((2 * K + 3) * (K + 1)) * 2 ^ K := by ring
    _ ≤ Ntraj * (10 * K ^ 2) * 2 ^ K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
    _ = 10 * Ntraj * K ^ 2 * 2 ^ K := by ring

end Papers.arxiv_2607_25427
