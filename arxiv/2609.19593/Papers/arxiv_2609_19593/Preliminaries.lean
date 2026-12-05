module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daichi Kawashima, Noriyoshi Sukegawa,
   "Condorcet-type properties of the linear ordering problem with ties", arXiv:2609.19593 (v1),
   https://arxiv.org/abs/2609.19593. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for the Linear Ordering Problem with Ties

This module formalizes the foundational objects, objective functions, reductions, weight
normalization, and extended majority graph from Section 2 (and the tie-dominant component definition
from Section 3) of Daichi Kawashima and Noriyoshi Sukegawa, *"Condorcet-type properties of the
linear ordering problem with ties"* (`arXiv:2609.19593v1`):

1. **Unordered pairs of distinct candidates ($\mathcal{U}$)**:
   `unorderedPairs V` as the finite set of non-diagonal elements of `Sym2 V`, its cardinality
   $\binom{|V|}{2}$, and summation bridges between `unorderedPairs V` and `Finset.univ.offDiag`.
2. **Strict rankings, Kendall tau distance, `KP`, and `LOP`**:
   bijective rankings `StrictRanking V` onto $[n] = \{1, \ldots, n\}$, rank-compression constructor
   `StrictRanking.ofScore`, strict preference relation `StrictRanking.Prefers`, real-valued integer
   sign function `intSgn`, Kendall tau distance `kendallTauDist` and its disagreement-count
   characterization, the Kemeny problem (`kpObjective`, `IsKemenyRanking`), the linear ordering
   problem (`LOPWeights`, `lopObjective`, `IsOptimalLOP`, `exists_isOptimalLOP`), and the reduction
   `kpToLOPWeights` (`kpObjective_add_lopObjective_eq`, `isKemenyRanking_iff_isOptimalLOP`).
3. **Rankings with ties, Kemeny–Snell distance, `KPT`, `LOPT`, and weight normalization**:
   surjective rankings with ties `RankingWithTies V` onto $[p] = \{1, \ldots, p\}$ with $p \le n$,
   preference and tie relations (`Prefers`, `Tied`, `WeaklyPrefers`), rank-compression constructor
   `RankingWithTies.ofScore`, strict-ranking embedding `StrictRanking.toRankingWithTies`,
   Kemeny–Snell distance `kemenySnellDist` (`kemenySnellDist_toRankingWithTies`), the Kemeny
   problem with ties (`kptObjective`, `IsKemenyRankingWithTies`), the linear ordering problem with
   ties (`LOPTWeights`, `loptObjective`, `IsOptimalLOPT`, `exists_isOptimalLOPT`), the reduction
   `kptToLOPTWeights` (`kptObjective_add_loptObjective_eq`,
   `isKemenyRankingWithTies_iff_isOptimalLOPT`), and pair-minimum weight normalization
   (`LOPTWeights.pairMin`, `LOPTWeights.IsNormalized`, `LOPTWeights.normalize`,
   `loptObjective_eq_loptObjective_normalize_add`, `isOptimalLOPT_normalize_iff`).
4. **Extended majority graph $H_W = (V, B_W)$ and tie-dominant components**:
   `ExactlyTwoAttainMax`, the extended majority digraph `extendedMajorityGraph W` defined by
   conditions (C1)–(C4), arc and non-arc characterizations (`isLoopless_extendedMajorityGraph`,
   `not_adj_and_not_adj_iff`, `weights_eq_zero_of_not_adj_of_isNormalized`, `adj_and_not_adj_iff`,
   `extendedMajorityGraph_normalize`), and tie-dominant strongly connected components
   (`IsTieDominant`, `adj_symm_of_isTieDominant`).

## Main declarations

- `Papers.arxiv_2609_19593.unorderedPairs`, `card_unorderedPairs`, `two_mul_card_unorderedPairs`,
  `sum_unorderedPairs_lift_add`, `sum_unorderedPairs_lift`
- `Papers.arxiv_2609_19593.StrictRanking`, `StrictRanking.ofScore`, `StrictRanking.Prefers`,
  `intSgn`, `kendallTauDist`, `kendallTauDist_eq_card_disagreements`, `kpObjective`,
  `IsKemenyRanking`, `LOPWeights`, `lopObjective`, `IsOptimalLOP`, `exists_isOptimalLOP`,
  `kpToLOPWeights`, `kpObjective_add_lopObjective_eq`, `isKemenyRanking_iff_isOptimalLOP`
- `Papers.arxiv_2609_19593.RankingWithTies`, `RankingWithTies.Tied`, `RankingWithTies.Prefers`,
  `RankingWithTies.WeaklyPrefers`, `RankingWithTies.ofScore`, `StrictRanking.toRankingWithTies`,
  `kemenySnellDist`, `kemenySnellDist_toRankingWithTies`, `kptObjective`,
  `IsKemenyRankingWithTies`, `LOPTWeights`, `loptObjective`, `IsOptimalLOPT`,
  `exists_isOptimalLOPT`, `kptToLOPTWeights`, `kptObjective_add_loptObjective_eq`,
  `isKemenyRankingWithTies_iff_isOptimalLOPT`
- `Papers.arxiv_2609_19593.LOPTWeights.pairMin`, `LOPTWeights.IsNormalized`,
  `LOPTWeights.normalize`, `LOPTWeights.isNormalized_normalize`,
  `loptObjective_eq_loptObjective_normalize_add`, `isOptimalLOPT_normalize_iff`
- `Papers.arxiv_2609_19593.ExactlyTwoAttainMax`, `extendedMajorityGraph`,
  `isLoopless_extendedMajorityGraph`, `not_adj_and_not_adj_iff`,
  `weights_eq_zero_of_not_adj_of_isNormalized`, `adj_and_not_adj_iff`,
  `extendedMajorityGraph_normalize`, `IsTieDominant`, `adj_symm_of_isTieDominant`

## Source correspondence

- `final_KS_v2.tex`, Section 2:
  - Section 2.1 (lines 147–206): `unorderedPairs`, `StrictRanking`, `kendallTauDist`,
    `kendallTauDist_eq_card_disagreements`, `kpObjective`, `IsKemenyRanking`, `LOPWeights`,
    `lopObjective`, `IsOptimalLOP`, `kpToLOPWeights`, `kpObjective_add_lopObjective_eq`,
    `isKemenyRanking_iff_isOptimalLOP`.
  - Section 2.3 (lines 374–482, , ):
    `RankingWithTies`, `kemenySnellDist`, `kemenySnellDist_toRankingWithTies`, `kptObjective`,
    `IsKemenyRankingWithTies`, `LOPTWeights`, `loptObjective`, `IsOptimalLOPT`, `kptToLOPTWeights`,
    `kptObjective_add_loptObjective_eq`, `isKemenyRankingWithTies_iff_isOptimalLOPT`,
    `LOPTWeights.pairMin`, `LOPTWeights.IsNormalized`, `LOPTWeights.normalize`,
    `loptObjective_eq_loptObjective_normalize_add`, `isOptimalLOPT_normalize_iff`.
  - Section 2.4 & Section 3 (lines 483–536): `ExactlyTwoAttainMax`, `extendedMajorityGraph`,
    `not_adj_and_not_adj_iff`, `weights_eq_zero_of_not_adj_of_isNormalized`,
    `adj_and_not_adj_iff`, `IsTieDominant`, `adj_symm_of_isTieDominant`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2609_19593

/-! ### 1. Unordered pairs of distinct candidates $\mathcal{U}$ -/

/-- The finite set $\mathcal{U} = \{\{u, v\} : u, v \in V, u \neq v\}$ of unordered pairs of
distinct candidates in `V`. -/
def unorderedPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag

/-- Definitional unfolding of `unorderedPairs`. -/
lemma unorderedPairs_def (V : Type*) [Fintype V] [DecidableEq V] :
    unorderedPairs V = Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag := rfl

/-- An unordered pair belongs to `unorderedPairs V` if and only if it is not diagonal. -/
@[simp, grind =]
theorem mem_unorderedPairs {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ unorderedPairs V ↔ ¬ e.IsDiag := by
  simp [unorderedPairs]

/-- The pair `s(u, v)` belongs to `unorderedPairs V` if and only if `u ≠ v`. -/
@[grind =]
theorem mk_mem_unorderedPairs {V : Type*} [Fintype V] [DecidableEq V] {u v : V} :
    s(u, v) ∈ unorderedPairs V ↔ u ≠ v := by
  simp [unorderedPairs]

private lemma filter_offDiag_mk_eq {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (Finset.univ : Finset V).offDiag.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) =
      {(u, v), (v, u)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Sym2.eq,
    Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by tauto, by tauto⟩⟩

/-- Summing a symmetrized binary function `g u v + g v u` over `unorderedPairs V` equals summing
`g p.1 p.2` over ordered off-diagonal pairs `(Finset.univ : Finset V).offDiag`. -/
theorem sum_unorderedPairs_lift_add {V : Type*} [Fintype V] [DecidableEq V] (g : V → V → ℝ) :
    ∑ e ∈ unorderedPairs V,
        Sym2.lift ⟨fun u v ↦ g u v + g v u, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, g p.1 p.2 := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      (s(p.1, p.2) : Sym2 V) ∈ unorderedPairs V := fun p hp ↦
    mk_mem_unorderedPairs.mpr (Finset.mem_offDiag.mp hp).2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mk_mem_unorderedPairs.mp he
    have hne : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.ext_iff.mp h).1
    rw [filter_offDiag_mk_eq huv, Finset.sum_pair hne]
    rfl

/-- Twice the sum of a symmetric binary function `f` over `unorderedPairs V` equals the sum of
`f` over ordered off-diagonal pairs `(Finset.univ : Finset V).offDiag`. -/
theorem two_mul_sum_unorderedPairs_lift {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * ∑ e ∈ unorderedPairs V, Sym2.lift ⟨f, hf⟩ e =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, f p.1 p.2 := by
  rw [← sum_unorderedPairs_lift_add f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun u v ↦ ?_) e
  change 2 * f u v = f u v + f v u
  rw [hf v u, two_mul]

/-- The sum of a symmetric binary function `f` over `unorderedPairs V` is half its sum over ordered
off-diagonal pairs `(Finset.univ : Finset V).offDiag`. -/
theorem sum_unorderedPairs_lift {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    ∑ e ∈ unorderedPairs V, Sym2.lift ⟨f, hf⟩ e =
      (1 / 2 : ℝ) * ∑ p ∈ (Finset.univ : Finset V).offDiag, f p.1 p.2 := by
  rw [← two_mul_sum_unorderedPairs_lift f hf]
  ring

/-- Twice the cardinality of `unorderedPairs V` equals `|V| * (|V| - 1)`. -/
theorem two_mul_card_unorderedPairs (V : Type*) [Fintype V] [DecidableEq V] :
    2 * (unorderedPairs V).card = Fintype.card V * (Fintype.card V - 1) := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      (s(p.1, p.2) : Sym2 V) ∈ unorderedPairs V := fun p hp ↦
    mk_mem_unorderedPairs.mpr (Finset.mem_offDiag.mp hp).2.2
  have hcard : (Finset.univ : Finset V).offDiag.card = 2 * (unorderedPairs V).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hinner : ∀ e ∈ unorderedPairs V,
        (∑ _p ∈ (Finset.univ : Finset V).offDiag with s(_p.1, _p.2) = e, 1) = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := mk_mem_unorderedPairs.mp he
        have hne : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.ext_iff.mp h).1
        rw [filter_offDiag_mk_eq huv, Finset.sum_pair hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcard, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]

/-- The number of unordered pairs of distinct candidates is $\binom{|V|}{2}$. -/
theorem card_unorderedPairs (V : Type*) [Fintype V] [DecidableEq V] :
    (unorderedPairs V).card = (Fintype.card V).choose 2 := by
  rw [Nat.choose_two_right, ← two_mul_card_unorderedPairs V, Nat.mul_div_right _ (by omega)]

/-! ### 2. Strict rankings, Kendall tau distance, `KP`, and `LOP` -/

/-- A strict ranking on a finite candidate set `V` is a bijection $\pi : V \to [n]$, where
$[n] = \{1, 2, \ldots, |V|\}$. -/
structure StrictRanking (V : Type*) [Fintype V] where
  /-- The rank $\pi(u) \in \{1, \ldots, |V|\}$ assigned to candidate $u$. -/
  rank : V → ℕ
  /-- Every candidate receives a rank in $\{1, \ldots, |V|\}$. -/
  rank_mem_Icc : ∀ u : V, rank u ∈ Finset.Icc 1 (Fintype.card V)
  /-- Distinct candidates receive distinct ranks. -/
  injective : Function.Injective rank

namespace StrictRanking

variable {V : Type*} [Fintype V]

instance : CoeFun (StrictRanking V) (fun _ ↦ V → ℕ) := ⟨StrictRanking.rank⟩

@[ext]
theorem ext {π ρ : StrictRanking V} (h : ∀ u : V, π u = ρ u) : π = ρ := by
  cases π; cases ρ; simp only [mk.injEq]; exact funext h

/-- The rank $\pi(u)$ lies between $1$ and $|V|$. -/
theorem one_le_rank (π : StrictRanking V) (u : V) : 1 ≤ π u :=
  (Finset.mem_Icc.mp (π.rank_mem_Icc u)).1

/-- The rank $\pi(u)$ is positive. -/
theorem rank_pos (π : StrictRanking V) (u : V) : 0 < π u :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (π.one_le_rank u)

/-- The rank $\pi(u)$ is at most $|V|$. -/
theorem rank_le_card (π : StrictRanking V) (u : V) : π u ≤ Fintype.card V :=
  (Finset.mem_Icc.mp (π.rank_mem_Icc u)).2

/-- The image of `Finset.univ` under a strict ranking is `Finset.Icc 1 (Fintype.card V)`. -/
theorem image_univ_rank (π : StrictRanking V) :
    Finset.univ.image π = Finset.Icc 1 (Fintype.card V) := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk; rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩; exact π.rank_mem_Icc u
  · rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ, Nat.card_Icc]; omega

/-- A strict ranking surjects onto `Finset.Icc 1 (Fintype.card V)`. -/
theorem surjective_on_Icc (π : StrictRanking V) :
    ∀ k ∈ Finset.Icc 1 (Fintype.card V), ∃ u : V, π u = k := by
  intro k hk; rw [← π.image_univ_rank] at hk
  rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩

/-- The range of a strict ranking is `Set.Icc 1 (Fintype.card V)`. -/
theorem range_rank (π : StrictRanking V) :
    Set.range π = Set.Icc 1 (Fintype.card V) := by
  ext k; simp only [Set.mem_range, Set.mem_Icc, ← Finset.mem_Icc]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ π.rank_mem_Icc u, π.surjective_on_Icc k⟩

instance : Finite (StrictRanking V) := by
  refine Finite.of_injective
    (fun (π : StrictRanking V) (u : V) ↦
      (⟨π u, Nat.lt_succ_of_le (π.rank_le_card u)⟩ : Fin (Fintype.card V + 1))) ?_
  intro π ρ h; ext u; exact Fin.ext_iff.mp (congrFun h u)

/-- Strict preference $u \succ_\pi v$, meaning $\pi(u) < \pi(v)$ ($u$ is ranked above $v$). -/
def Prefers (π : StrictRanking V) (u v : V) : Prop := π u < π v

/-- Definitional unfolding of `StrictRanking.Prefers`. -/
lemma prefers_def (π : StrictRanking V) (u v : V) : π.Prefers u v = (π u < π v) := rfl

/-- Candidate `u` is preferred to `v` under `π` if and only if `π u < π v`. -/
@[simp, grind =]
theorem prefers_iff {π : StrictRanking V} {u v : V} : π.Prefers u v ↔ π u < π v := .rfl

@[reducible]
instance (π : StrictRanking V) (u v : V) : Decidable (π.Prefers u v) :=
  inferInstanceAs (Decidable (π u < π v))

theorem prefers_irrefl (π : StrictRanking V) (u : V) : ¬ π.Prefers u u := Nat.lt_irrefl (π u)
theorem prefers_asymm (π : StrictRanking V) {u v : V} (h : π.Prefers u v) : ¬ π.Prefers v u :=
  Nat.lt_asymm h
theorem prefers_trans (π : StrictRanking V) {u v w : V}
    (huv : π.Prefers u v) (hvw : π.Prefers v w) : π.Prefers u w := Nat.lt_trans huv hvw
theorem ne_of_prefers (π : StrictRanking V) {u v : V} (h : π.Prefers u v) : u ≠ v :=
  fun huv ↦ π.prefers_irrefl u (huv ▸ h)
theorem prefers_or_prefers_of_ne (π : StrictRanking V) {u v : V} (huv : u ≠ v) :
    π.Prefers u v ∨ π.Prefers v u := Nat.lt_or_gt_of_ne (π.injective.ne huv)

private lemma card_filter_lt_lt_of_lt (f : V → ℕ) {u v : V} (huv : f u < f v) :
    (Finset.univ.filter fun y : V ↦ f y < f u).card <
      (Finset.univ.filter fun y : V ↦ f y < f v).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩,
      fun h ↦ Nat.lt_irrefl (f u) (Finset.mem_filter.mp h).2⟩
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, Nat.lt_trans (Finset.mem_filter.mp hy).2 huv⟩

/-- Construct a `StrictRanking V` from any injective score function `f : V → ℕ` via rank
compression $u \mapsto 1 + |\{y \in V : f(y) < f(u)\}|$. -/
def ofScore (f : V → ℕ) (hf : Function.Injective f) : StrictRanking V where
  rank u := 1 + (Finset.univ.filter fun y : V ↦ f y < f u).card
  rank_mem_Icc u := by
    rw [Finset.mem_Icc]; refine ⟨Nat.le_add_right 1 _, ?_⟩
    have hlt : (Finset.univ.filter fun y : V ↦ f y < f u).card < (Finset.univ : Finset V).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨u, Finset.mem_univ u, fun h ↦ Nat.lt_irrefl (f u) (Finset.mem_filter.mp h).2⟩
    rw [Finset.card_univ] at hlt; omega
  injective u v huv := by
    dsimp only at huv; by_contra hne
    rcases Nat.lt_or_gt_of_ne (hf.ne hne) with hlt | hgt
    · have := card_filter_lt_lt_of_lt f hlt; omega
    · have := card_filter_lt_lt_of_lt f hgt; omega

/-- Rank compression `StrictRanking.ofScore` preserves and reflects strict inequalities. -/
@[simp]
theorem ofScore_lt_iff (f : V → ℕ) (hf : Function.Injective f) {u v : V} :
    ofScore f hf u < ofScore f hf v ↔ f u < f v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
    · exact hnot hlt
    · rw [hf heq] at h; exact Nat.lt_irrefl _ h
    · have hcard := card_filter_lt_lt_of_lt f hgt
      change 1 + (Finset.univ.filter fun y : V ↦ f y < f u).card <
        1 + (Finset.univ.filter fun y : V ↦ f y < f v).card at h
      omega
  · have hcard := card_filter_lt_lt_of_lt f h
    change 1 + (Finset.univ.filter fun y : V ↦ f y < f u).card <
      1 + (Finset.univ.filter fun y : V ↦ f y < f v).card
    omega

/-- Rank compression `StrictRanking.ofScore` preserves and reflects weak inequalities. -/
@[simp]
theorem ofScore_le_iff (f : V → ℕ) (hf : Function.Injective f) {u v : V} :
    ofScore f hf u ≤ ofScore f hf v ↔ f u ≤ f v := by
  rw [← not_lt, ofScore_lt_iff, not_lt]

/-- Preference under `StrictRanking.ofScore f hf` agrees with `f u < f v`. -/
theorem ofScore_prefers_iff (f : V → ℕ) (hf : Function.Injective f) {u v : V} :
    (ofScore f hf).Prefers u v ↔ f u < f v := ofScore_lt_iff f hf

instance : Nonempty (StrictRanking V) := by
  classical
  let e := Fintype.equivFin V
  exact ⟨ofScore (fun u ↦ (e u).1) (fun u v h ↦ e.injective (Fin.ext h))⟩

end StrictRanking

/-- The real-valued sign function $\mathrm{sgn}(x) \in \{-1, 0, 1\}$ on integers
$x \in \mathbb{Z}$. -/
def intSgn (x : ℤ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `intSgn`. -/
lemma intSgn_def (x : ℤ) : intSgn x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

@[simp] theorem intSgn_zero : intSgn 0 = 0 := rfl
@[simp] theorem intSgn_of_pos {x : ℤ} (hx : 0 < x) : intSgn x = 1 := by simp [intSgn, hx]
@[simp] theorem intSgn_of_neg {x : ℤ} (hx : x < 0) : intSgn x = -1 := by
  have hnot : ¬ (0 < x) := by omega
  simp [intSgn, hnot, hx]

@[simp]
theorem intSgn_neg (x : ℤ) : intSgn (-x) = -intSgn x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [intSgn_of_pos (by omega), intSgn_of_neg hx, neg_neg]
  · simp
  · rw [intSgn_of_neg (by omega), intSgn_of_pos hx]

theorem intSgn_sub_comm (a b : ℤ) : intSgn (a - b) = -intSgn (b - a) := by
  rw [← intSgn_neg, neg_sub]

theorem abs_intSgn_sub_intSgn_comm (a₁ a₂ b₁ b₂ : ℤ) :
    |intSgn (a₁ - a₂) - intSgn (b₁ - b₂)| = |intSgn (a₂ - a₁) - intSgn (b₂ - b₁)| := by
  rw [intSgn_sub_comm a₁ a₂, intSgn_sub_comm b₁ b₂,
    show -intSgn (a₂ - a₁) - -intSgn (b₂ - b₁) = -(intSgn (a₂ - a₁) - intSgn (b₂ - b₁)) by ring,
    abs_neg]

/-- The Kendall tau distance between two strict rankings $\pi, \rho$:
$$d_{\mathrm{K}}(\pi, \rho) = \frac{1}{2} \sum_{\{u, v\} \in \mathcal{U}}
|\mathrm{sgn}(\pi(u) - \pi(v)) - \mathrm{sgn}(\rho(u) - \rho(v))|.$$ -/
noncomputable def kendallTauDist {V : Type*} [Fintype V] [DecidableEq V]
    (π ρ : StrictRanking V) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ e ∈ unorderedPairs V,
      Sym2.lift ⟨fun u v ↦ |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))|,
        fun _ _ ↦ abs_intSgn_sub_intSgn_comm _ _ _ _⟩ e

/-- Definitional unfolding of `kendallTauDist`. -/
lemma kendallTauDist_def {V : Type*} [Fintype V] [DecidableEq V] (π ρ : StrictRanking V) :
    kendallTauDist π ρ =
      (1 / 2 : ℝ) *
        ∑ e ∈ unorderedPairs V,
          Sym2.lift ⟨fun u v ↦ |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))|,
            fun _ _ ↦ abs_intSgn_sub_intSgn_comm _ _ _ _⟩ e := rfl

@[simp]
theorem kendallTauDist_self {V : Type*} [Fintype V] [DecidableEq V] (π : StrictRanking V) :
    kendallTauDist π π = 0 := by
  unfold kendallTauDist
  suffices h : ∑ e ∈ unorderedPairs V,
      Sym2.lift ⟨fun u v ↦ |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((π u : ℤ) - (π v : ℤ))|,
        fun _ _ ↦ abs_intSgn_sub_intSgn_comm _ _ _ _⟩ e = 0 by rw [h, mul_zero]
  exact Finset.sum_eq_zero fun e _ ↦ Sym2.ind (fun _ _ ↦ by simp) e

theorem kendallTauDist_comm {V : Type*} [Fintype V] [DecidableEq V] (π ρ : StrictRanking V) :
    kendallTauDist π ρ = kendallTauDist ρ π := by
  unfold kendallTauDist; congr 1
  exact Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun _ _ ↦ abs_sub_comm _ _) e

theorem kendallTauDist_nonneg {V : Type*} [Fintype V] [DecidableEq V] (π ρ : StrictRanking V) :
    0 ≤ kendallTauDist π ρ := by
  unfold kendallTauDist
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun e _ ↦ Sym2.ind (fun _ _ ↦ abs_nonneg _) e)

/-- Two strict rankings $\pi$ and $\rho$ disagree on $\{u, v\}$ if one ranks $u$ above $v$ and the
other ranks $v$ above $u$. -/
def StrictRanking.DisagreesOn {V : Type*} [Fintype V]
    (π ρ : StrictRanking V) (u v : V) : Prop :=
  (π.Prefers u v ∧ ρ.Prefers v u) ∨ (π.Prefers v u ∧ ρ.Prefers u v)

theorem StrictRanking.disagreesOn_symm {V : Type*} [Fintype V]
    (π ρ : StrictRanking V) (u v : V) :
    π.DisagreesOn ρ u v ↔ π.DisagreesOn ρ v u := by
  unfold StrictRanking.DisagreesOn; tauto

@[reducible]
instance {V : Type*} [Fintype V] (π ρ : StrictRanking V) (u v : V) :
    Decidable (π.DisagreesOn ρ u v) :=
  inferInstanceAs (Decidable ((π u < π v ∧ ρ v < ρ u) ∨ (π v < π u ∧ ρ u < ρ v)))

/-- Symmetric lifting of `StrictRanking.DisagreesOn` to unordered pairs `Sym2 V`. -/
def StrictRanking.DisagreesOnSym2 {V : Type*} [Fintype V]
    (π ρ : StrictRanking V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ π.DisagreesOn ρ u v,
    fun u v ↦ propext (π.disagreesOn_symm ρ u v)⟩ e

instance {V : Type*} [Fintype V] (π ρ : StrictRanking V) (e : Sym2 V) :
    Decidable (π.DisagreesOnSym2 ρ e) :=
  Quot.recOnSubsingleton e fun ⟨u, v⟩ ↦ inferInstanceAs (Decidable (π.DisagreesOn ρ u v))

private lemma half_abs_intSgn_strictRanking {V : Type*} [Fintype V]
    (π ρ : StrictRanking V) {u v : V} (huv : u ≠ v) :
    (1 / 2 : ℝ) * |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))| =
      if π.DisagreesOn ρ u v then 1 else 0 := by
  unfold StrictRanking.DisagreesOn; simp only [StrictRanking.prefers_iff]
  rcases π.prefers_or_prefers_of_ne huv with hπ | hπ <;>
    rcases ρ.prefers_or_prefers_of_ne huv with hρ | hρ <;>
    change _ < _ at hπ hρ
  · rw [intSgn_of_neg (by omega), intSgn_of_neg (by omega)]; split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_neg (by omega), intSgn_of_pos (by omega)]; split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_pos (by omega), intSgn_of_neg (by omega)]; split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_pos (by omega), intSgn_of_pos (by omega)]; split_ifs <;> first | omega | norm_num

/-- The Kendall tau distance $d_{\mathrm{K}}(\pi, \rho)$ equals the number of unordered pairs in
$\mathcal{U}$ on which $\pi$ and $\rho$ disagree. -/
theorem kendallTauDist_eq_card_disagreements {V : Type*} [Fintype V] [DecidableEq V]
    (π ρ : StrictRanking V) :
    kendallTauDist π ρ =
      (((unorderedPairs V).filter (π.DisagreesOnSym2 ρ)).card : ℝ) := by
  unfold kendallTauDist
  rw [Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mk_mem_unorderedPairs.mp he
    change (1 / 2 : ℝ) * |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))| =
      ((if π.DisagreesOn ρ u v then 1 else 0 : ℕ) : ℝ)
    rw [half_abs_intSgn_strictRanking π ρ huv]; split_ifs <;> simp

/-- The objective function $f^{\texttt{KP}}_P(\pi) = \sum_{\rho \in P} d_{\mathrm{K}}(\pi, \rho)$
of the Kemeny problem (\texttt{KP}). -/
noncomputable def kpObjective {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (StrictRanking V)) (π : StrictRanking V) : ℝ :=
  ∑ ρ ∈ P, kendallTauDist π ρ

/-- Definitional unfolding of `kpObjective`. -/
lemma kpObjective_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (StrictRanking V)) (π : StrictRanking V) :
    kpObjective P π = ∑ ρ ∈ P, kendallTauDist π ρ := rfl

/-- A strict ranking $\pi$ is a Kemeny ranking for a profile $P$ if it minimizes
$f^{\texttt{KP}}_P$ over all strict rankings on $V$. -/
def IsKemenyRanking {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (StrictRanking V)) (π : StrictRanking V) : Prop :=
  ∀ σ : StrictRanking V, kpObjective P π ≤ kpObjective P σ

/-- Pairwise nonnegative strict preference weights $W = (w^\succ_{uv})$ for an instance of the
linear ordering problem (\texttt{LOP}). -/
structure LOPWeights (V : Type*) where
  /-- Weight $w^\succ_{uv}$ assigned when $u$ is ranked strictly above $v$. -/
  wStrict : V → V → ℝ
  /-- All pairwise weights in an \texttt{LOP} instance are nonnegative. -/
  wStrict_nonneg : ∀ u v : V, 0 ≤ wStrict u v

/-- The objective function
$$f^{\texttt{LOP}}_W(\pi) = \sum_{\{u, v\} \in \mathcal{U}}
(w^\succ_{uv} \mathbf{1}[u \succ_\pi v] + w^\succ_{vu} \mathbf{1}[v \succ_\pi u])$$
of the linear ordering problem $\texttt{LOP}(W)$. -/
noncomputable def lopObjective {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPWeights V) (π : StrictRanking V) : ℝ :=
  ∑ e ∈ unorderedPairs V,
    Sym2.lift ⟨fun u v ↦
      (if π.Prefers u v then W.wStrict u v else 0) +
        (if π.Prefers v u then W.wStrict v u else 0),
      fun _ _ ↦ add_comm _ _⟩ e

/-- Definitional unfolding of `lopObjective`. -/
lemma lopObjective_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPWeights V) (π : StrictRanking V) :
    lopObjective W π =
      ∑ e ∈ unorderedPairs V,
        Sym2.lift ⟨fun u v ↦
          (if π.Prefers u v then W.wStrict u v else 0) +
            (if π.Prefers v u then W.wStrict v u else 0),
          fun _ _ ↦ add_comm _ _⟩ e := rfl

/-- Reformulation of `lopObjective` as a sum over ordered pairs in `Finset.univ.offDiag`. -/
theorem lopObjective_eq_sum_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPWeights V) (π : StrictRanking V) :
    lopObjective W π =
      ∑ p ∈ (Finset.univ : Finset V).offDiag,
        if π.Prefers p.1 p.2 then W.wStrict p.1 p.2 else 0 :=
  sum_unorderedPairs_lift_add (fun u v ↦ if π.Prefers u v then W.wStrict u v else 0)

/-- A strict ranking $\pi$ is optimal for $\texttt{LOP}(W)$ if it maximizes $f^{\texttt{LOP}}_W$
over all strict rankings on $V$. -/
def IsOptimalLOP {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPWeights V) (π : StrictRanking V) : Prop :=
  ∀ σ : StrictRanking V, lopObjective W σ ≤ lopObjective W π

/-- Every instance $\texttt{LOP}(W)$ admits at least one optimal strict ranking. -/
theorem exists_isOptimalLOP {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPWeights V) : ∃ π : StrictRanking V, IsOptimalLOP W π := by
  classical
  let : Fintype (StrictRanking V) := Fintype.ofFinite (StrictRanking V)
  obtain ⟨π, _, hπ⟩ :=
    Finset.exists_max_image Finset.univ (lopObjective W) Finset.univ_nonempty
  exact ⟨π, fun σ ↦ hπ σ (Finset.mem_univ σ)⟩

/-- The \texttt{LOP} weights induced by a profile $P$ of strict rankings:
$w^\succ_{uv} = |\{\rho \in P : u \succ_\rho v\}|$. -/
noncomputable def kpToLOPWeights {V : Type*} [Fintype V]
    (P : Finset (StrictRanking V)) : LOPWeights V where
  wStrict u v := ((P.filter fun ρ ↦ ρ.Prefers u v).card : ℝ)
  wStrict_nonneg _ _ := Nat.cast_nonneg _

/-- For every strict ranking $\pi$,
$f^{\texttt{KP}}_P(\pi) + f^{\texttt{LOP}}_W(\pi) = |P| |\mathcal{U}|$. -/
theorem kpObjective_add_lopObjective_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (StrictRanking V)) (π : StrictRanking V) :
    kpObjective P π + lopObjective (kpToLOPWeights P) π =
      (P.card : ℝ) * ((unorderedPairs V).card : ℝ) := by
  unfold kpObjective kendallTauDist lopObjective kpToLOPWeights
  simp only [Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hpair : ∀ e ∈ unorderedPairs V,
      (∑ x ∈ P,
        (1 / 2 : ℝ) *
          Sym2.lift ⟨fun u v ↦
            |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((x u : ℤ) - (x v : ℤ))|,
            fun _ _ ↦ abs_intSgn_sub_intSgn_comm _ _ _ _⟩ e) +
      Sym2.lift ⟨fun u v ↦
        (if π.Prefers u v then ∑ x ∈ P, ((if x.Prefers u v then 1 else 0 : ℕ) : ℝ) else 0) +
          (if π.Prefers v u then ∑ x ∈ P, ((if x.Prefers v u then 1 else 0 : ℕ) : ℝ) else 0),
        fun _ _ ↦ add_comm _ _⟩ e = (P.card : ℝ) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := mk_mem_unorderedPairs.mp he
      change (∑ ρ ∈ P,
          (1 / 2 : ℝ) * |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))|) +
        ((if π.Prefers u v then ∑ ρ ∈ P, ((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ) else 0) +
          (if π.Prefers v u then ∑ ρ ∈ P, ((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ) else 0)) =
        (P.card : ℝ)
      have hite1 :
          (if π.Prefers u v then ∑ ρ ∈ P, ((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ) else 0) =
            ∑ ρ ∈ P, if π.Prefers u v then ((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ) else 0 := by
        split_ifs <;> simp
      have hite2 :
          (if π.Prefers v u then ∑ ρ ∈ P, ((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ) else 0) =
            ∑ ρ ∈ P, if π.Prefers v u then ((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ) else 0 := by
        split_ifs <;> simp
      rw [hite1, hite2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ ρ ∈ P,
          (1 / 2 : ℝ) * |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))| +
            ((if π.Prefers u v then ((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ) else 0) +
              (if π.Prefers v u then ((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ) else 0)) = 1 := by
        intro ρ _
        rw [half_abs_intSgn_strictRanking π ρ huv]
        unfold StrictRanking.DisagreesOn; simp only [StrictRanking.prefers_iff]
        rcases π.prefers_or_prefers_of_ne huv with hπ | hπ <;>
          rcases ρ.prefers_or_prefers_of_ne huv with hρ | hρ <;>
          change _ < _ at hπ hρ <;>
          (split_ifs <;> first | omega | norm_num)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A strict ranking minimizes the \texttt{KP} objective if and only if it maximizes the
corresponding \texttt{LOP} objective. -/
theorem isKemenyRanking_iff_isOptimalLOP {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (StrictRanking V)) (π : StrictRanking V) :
    IsKemenyRanking P π ↔ IsOptimalLOP (kpToLOPWeights P) π := by
  unfold IsKemenyRanking IsOptimalLOP
  refine ⟨fun h σ ↦ ?_, fun h σ ↦ ?_⟩ <;>
  · have hπ := kpObjective_add_lopObjective_eq P π
    have hσ := kpObjective_add_lopObjective_eq P σ
    linarith [h σ]

/-! ### 3. Rankings with ties, Kemeny–Snell distance, `KPT`, `LOPT`, and weight normalization -/

/-- A ranking with ties on a finite candidate set $V$ is a surjection $\pi : V \to [p]$ for some
$p \le |V|$, where $[p] = \{1, 2, \ldots, p\}$. -/
structure RankingWithTies (V : Type*) [Fintype V] where
  /-- The number of distinct rank levels $p$. -/
  numRanks : ℕ
  /-- The number of rank levels is at most $|V|$. -/
  numRanks_le : numRanks ≤ Fintype.card V
  /-- The rank function $\pi : V \to \mathbb{N}$. -/
  rank : V → ℕ
  /-- The rank function surjects onto $[p] = \{1, \ldots, p\}$. -/
  range_rank : Set.range rank = Set.Icc 1 numRanks

namespace RankingWithTies

variable {V : Type*} [Fintype V]

instance : CoeFun (RankingWithTies V) (fun _ ↦ V → ℕ) := ⟨RankingWithTies.rank⟩

private lemma eq_of_Icc_eq {p q : ℕ} (h : Set.Icc 1 p = Set.Icc 1 q) : p = q := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · rfl
    · have h1 : 1 ∈ Set.Icc 1 q := ⟨le_rfl, hq⟩
      rw [← h] at h1; exact absurd h1.2 (by omega)
  · have hp_mem : p ∈ Set.Icc 1 p := ⟨hp, le_rfl⟩
    rw [h] at hp_mem
    have hq_mem : q ∈ Set.Icc 1 q := ⟨Nat.le_trans hp hp_mem.2, le_rfl⟩
    rw [← h] at hq_mem
    exact Nat.le_antisymm hp_mem.2 hq_mem.2

@[ext]
theorem ext {π ρ : RankingWithTies V} (h : ∀ u : V, π u = ρ u) : π = ρ := by
  have hrank : π.rank = ρ.rank := funext h
  have hnum : π.numRanks = ρ.numRanks :=
    eq_of_Icc_eq (π.range_rank.symm.trans (hrank ▸ ρ.range_rank))
  cases π; cases ρ; simp only [mk.injEq]; exact ⟨hnum, hrank⟩

/-- Every candidate's rank belongs to `Finset.Icc 1 π.numRanks`. -/
theorem rank_mem_Icc (π : RankingWithTies V) (u : V) : π u ∈ Finset.Icc 1 π.numRanks := by
  rw [Finset.mem_Icc, ← Set.mem_Icc, ← π.range_rank]; exact ⟨u, rfl⟩

/-- Every candidate's rank is at least $1$. -/
theorem one_le_rank (π : RankingWithTies V) (u : V) : 1 ≤ π u :=
  (Finset.mem_Icc.mp (π.rank_mem_Icc u)).1

/-- Every candidate's rank is positive. -/
theorem rank_pos (π : RankingWithTies V) (u : V) : 0 < π u :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (π.one_le_rank u)

/-- Every candidate's rank is at most `π.numRanks`. -/
theorem rank_le_numRanks (π : RankingWithTies V) (u : V) : π u ≤ π.numRanks :=
  (Finset.mem_Icc.mp (π.rank_mem_Icc u)).2

/-- Every candidate's rank is at most `Fintype.card V`. -/
theorem rank_le_card (π : RankingWithTies V) (u : V) : π u ≤ Fintype.card V :=
  Nat.le_trans (π.rank_le_numRanks u) π.numRanks_le

/-- A ranking with ties surjects onto `Finset.Icc 1 π.numRanks`. -/
theorem surjective_on_Icc (π : RankingWithTies V) :
    ∀ k ∈ Finset.Icc 1 π.numRanks, ∃ u : V, π u = k := by
  intro k hk; rw [Finset.mem_Icc, ← Set.mem_Icc, ← π.range_rank] at hk; exact hk

instance : Finite (RankingWithTies V) := by
  refine Finite.of_injective
    (fun (π : RankingWithTies V) (u : V) ↦
      (⟨π u, Nat.lt_succ_of_le (π.rank_le_card u)⟩ : Fin (Fintype.card V + 1))) ?_
  intro π ρ h; ext u; exact Fin.ext_iff.mp (congrFun h u)

/-- Tie relation $u \sim_\pi v$, meaning $\pi(u) = \pi(v)$. -/
def Tied (π : RankingWithTies V) (u v : V) : Prop := π u = π v

/-- Strict preference $u \succ_\pi v$, meaning $\pi(u) < \pi(v)$. -/
def Prefers (π : RankingWithTies V) (u v : V) : Prop := π u < π v

/-- Weak preference $u \succsim_\pi v$, meaning $\pi(u) \le \pi(v)$. -/
def WeaklyPrefers (π : RankingWithTies V) (u v : V) : Prop := π u ≤ π v

lemma tied_def (π : RankingWithTies V) (u v : V) : π.Tied u v = (π u = π v) := rfl
lemma prefers_def (π : RankingWithTies V) (u v : V) : π.Prefers u v = (π u < π v) := rfl
lemma weaklyPrefers_def (π : RankingWithTies V) (u v : V) :
    π.WeaklyPrefers u v = (π u ≤ π v) := rfl

@[simp, grind =] theorem tied_iff {π : RankingWithTies V} {u v : V} : π.Tied u v ↔ π u = π v := .rfl
@[simp, grind =] theorem prefers_iff {π : RankingWithTies V} {u v : V} :
    π.Prefers u v ↔ π u < π v := .rfl
@[simp, grind =] theorem weaklyPrefers_iff {π : RankingWithTies V} {u v : V} :
    π.WeaklyPrefers u v ↔ π u ≤ π v := .rfl

@[reducible] instance (π : RankingWithTies V) (u v : V) : Decidable (π.Tied u v) :=
  inferInstanceAs (Decidable (π u = π v))
@[reducible] instance (π : RankingWithTies V) (u v : V) : Decidable (π.Prefers u v) :=
  inferInstanceAs (Decidable (π u < π v))
@[reducible] instance (π : RankingWithTies V) (u v : V) : Decidable (π.WeaklyPrefers u v) :=
  inferInstanceAs (Decidable (π u ≤ π v))

theorem weaklyPrefers_refl (π : RankingWithTies V) (u : V) : π.WeaklyPrefers u u :=
  Nat.le_refl (π u)
theorem weaklyPrefers_trans (π : RankingWithTies V) {u v w : V}
    (huv : π.WeaklyPrefers u v) (hvw : π.WeaklyPrefers v w) : π.WeaklyPrefers u w :=
  Nat.le_trans huv hvw
theorem weaklyPrefers_total (π : RankingWithTies V) (u v : V) :
    π.WeaklyPrefers u v ∨ π.WeaklyPrefers v u := Nat.le_total (π u) (π v)
theorem tied_refl (π : RankingWithTies V) (u : V) : π.Tied u u := rfl
theorem tied_symm (π : RankingWithTies V) {u v : V} (h : π.Tied u v) : π.Tied v u := h.symm
theorem tied_comm (π : RankingWithTies V) (u v : V) : π.Tied u v ↔ π.Tied v u := eq_comm
theorem tied_trans (π : RankingWithTies V) {u v w : V}
    (huv : π.Tied u v) (hvw : π.Tied v w) : π.Tied u w := huv.trans hvw
theorem prefers_irrefl (π : RankingWithTies V) (u : V) : ¬ π.Prefers u u := Nat.lt_irrefl (π u)
theorem prefers_asymm (π : RankingWithTies V) {u v : V} (h : π.Prefers u v) : ¬ π.Prefers v u :=
  Nat.lt_asymm h
theorem prefers_trans (π : RankingWithTies V) {u v w : V}
    (huv : π.Prefers u v) (hvw : π.Prefers v w) : π.Prefers u w := Nat.lt_trans huv hvw
theorem prefers_or_tied_or_prefers (π : RankingWithTies V) (u v : V) :
    π.Prefers u v ∨ π.Tied u v ∨ π.Prefers v u := lt_trichotomy (π u) (π v)

private lemma score_filter_card_lt_of_lt (f : V → ℕ) {a b : ℕ}
    (ha : a ∈ (Finset.univ : Finset V).image f) (hab : a < b) :
    (((Finset.univ : Finset V).image f).filter (· < a)).card <
      (((Finset.univ : Finset V).image f).filter (· < b)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩,
      fun h ↦ Nat.lt_irrefl a (Finset.mem_filter.mp h).2⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxa⟩
    exact Finset.mem_filter.mpr ⟨hxS, Nat.lt_trans hxa hab⟩

/-- Construct a `RankingWithTies V` from any score function `f : V → ℕ` by compressing the image
`Finset.univ.image f` onto $\{1, \ldots, p\}$ via
$u \mapsto 1 + |\{s \in f(V) : s < f(u)\}|$. -/
def ofScore (f : V → ℕ) : RankingWithTies V where
  numRanks := ((Finset.univ : Finset V).image f).card
  numRanks_le := Finset.card_image_le
  rank u := 1 + (((Finset.univ : Finset V).image f).filter (· < f u)).card
  range_rank := by
    have hsub :
        ((Finset.univ : Finset V).image f).image
          (fun a ↦ 1 + (((Finset.univ : Finset V).image f).filter (· < a)).card) ⊆
        Finset.Icc 1 ((Finset.univ : Finset V).image f).card := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨a, haS, rfl⟩
      rw [Finset.mem_Icc]; refine ⟨Nat.le_add_right 1 _, ?_⟩
      have hlt : (((Finset.univ : Finset V).image f).filter (· < a)).card <
          ((Finset.univ : Finset V).image f).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨a, haS, fun h ↦ Nat.lt_irrefl a (Finset.mem_filter.mp h).2⟩
      omega
    have hinj : Set.InjOn
        (fun a ↦ 1 + (((Finset.univ : Finset V).image f).filter (· < a)).card)
        ((Finset.univ : Finset V).image f) := by
      intro a ha b hb hab; dsimp only at hab; by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := score_filter_card_lt_of_lt f ha hlt; omega
      · have := score_filter_card_lt_of_lt f hb hgt; omega
    have himg :
        ((Finset.univ : Finset V).image f).image
          (fun a ↦ 1 + (((Finset.univ : Finset V).image f).filter (· < a)).card) =
        Finset.Icc 1 ((Finset.univ : Finset V).image f).card := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
    ext k
    simp only [Set.mem_range, Set.mem_Icc, ← Finset.mem_Icc, ← himg, Finset.mem_image,
      Finset.mem_univ, true_and, exists_exists_eq_and]

/-- Rank compression `RankingWithTies.ofScore` preserves and reflects strict inequalities. -/
@[simp]
theorem ofScore_lt_iff (f : V → ℕ) {u v : V} :
    ofScore f u < ofScore f v ↔ f u < f v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
    · exact hnot hlt
    · change 1 + (((Finset.univ : Finset V).image f).filter (· < f u)).card <
        1 + (((Finset.univ : Finset V).image f).filter (· < f v)).card at h
      rw [heq] at h; exact Nat.lt_irrefl _ h
    · have hcard := score_filter_card_lt_of_lt f (Finset.mem_image_of_mem f (Finset.mem_univ v)) hgt
      change 1 + (((Finset.univ : Finset V).image f).filter (· < f u)).card <
        1 + (((Finset.univ : Finset V).image f).filter (· < f v)).card at h
      omega
  · have hcard := score_filter_card_lt_of_lt f (Finset.mem_image_of_mem f (Finset.mem_univ u)) h
    change 1 + (((Finset.univ : Finset V).image f).filter (· < f u)).card <
      1 + (((Finset.univ : Finset V).image f).filter (· < f v)).card
    omega

/-- Rank compression `RankingWithTies.ofScore` preserves and reflects weak inequalities. -/
@[simp]
theorem ofScore_le_iff (f : V → ℕ) {u v : V} :
    ofScore f u ≤ ofScore f v ↔ f u ≤ f v := by
  rw [← not_lt, ofScore_lt_iff, not_lt]

/-- Rank compression `RankingWithTies.ofScore` preserves and reflects score equality. -/
@[simp]
theorem ofScore_eq_iff (f : V → ℕ) {u v : V} :
    ofScore f u = ofScore f v ↔ f u = f v := by
  rw [Nat.le_antisymm_iff, ofScore_le_iff, ofScore_le_iff, ← Nat.le_antisymm_iff]

theorem ofScore_prefers_iff (f : V → ℕ) {u v : V} :
    (ofScore f).Prefers u v ↔ f u < f v := ofScore_lt_iff f
theorem ofScore_tied_iff (f : V → ℕ) {u v : V} :
    (ofScore f).Tied u v ↔ f u = f v := ofScore_eq_iff f
theorem ofScore_weaklyPrefers_iff (f : V → ℕ) {u v : V} :
    (ofScore f).WeaklyPrefers u v ↔ f u ≤ f v := ofScore_le_iff f

instance : Nonempty (RankingWithTies V) := ⟨ofScore (fun _ ↦ 1)⟩

end RankingWithTies

/-- Embed a strict ranking $\pi : V \to [n]$ as a ranking with ties with $p = n$. -/
def StrictRanking.toRankingWithTies {V : Type*} [Fintype V]
    (π : StrictRanking V) : RankingWithTies V where
  numRanks := Fintype.card V
  numRanks_le := le_rfl
  rank := π.rank
  range_rank := π.range_rank

@[simp] theorem StrictRanking.toRankingWithTies_apply {V : Type*} [Fintype V]
    (π : StrictRanking V) (u : V) : π.toRankingWithTies u = π u := rfl
@[simp] theorem StrictRanking.toRankingWithTies_numRanks {V : Type*} [Fintype V]
    (π : StrictRanking V) : π.toRankingWithTies.numRanks = Fintype.card V := rfl
theorem StrictRanking.toRankingWithTies_prefers_iff {V : Type*} [Fintype V]
    (π : StrictRanking V) {u v : V} : π.toRankingWithTies.Prefers u v ↔ π.Prefers u v := .rfl

/-- The Kemeny–Snell distance between two rankings with ties $\pi, \rho$:
$$d_{\mathrm{KS}}(\pi, \rho) = \sum_{\{u, v\} \in \mathcal{U}}
|\mathrm{sgn}(\pi(u) - \pi(v)) - \mathrm{sgn}(\rho(u) - \rho(v))|.$$ -/
noncomputable def kemenySnellDist {V : Type*} [Fintype V] [DecidableEq V]
    (π ρ : RankingWithTies V) : ℝ :=
  ∑ e ∈ unorderedPairs V,
    Sym2.lift ⟨fun u v ↦ |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))|,
      fun _ _ ↦ abs_intSgn_sub_intSgn_comm _ _ _ _⟩ e

/-- Definitional unfolding of `kemenySnellDist`. -/
lemma kemenySnellDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (π ρ : RankingWithTies V) :
    kemenySnellDist π ρ =
      ∑ e ∈ unorderedPairs V,
        Sym2.lift ⟨fun u v ↦ |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))|,
          fun _ _ ↦ abs_intSgn_sub_intSgn_comm _ _ _ _⟩ e := rfl

@[simp]
theorem kemenySnellDist_self {V : Type*} [Fintype V] [DecidableEq V]
    (π : RankingWithTies V) : kemenySnellDist π π = 0 := by
  unfold kemenySnellDist; exact Finset.sum_eq_zero fun e _ ↦ Sym2.ind (fun _ _ ↦ by simp) e

theorem kemenySnellDist_comm {V : Type*} [Fintype V] [DecidableEq V]
    (π ρ : RankingWithTies V) : kemenySnellDist π ρ = kemenySnellDist ρ π := by
  unfold kemenySnellDist
  exact Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun _ _ ↦ abs_sub_comm _ _) e

theorem kemenySnellDist_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (π ρ : RankingWithTies V) : 0 ≤ kemenySnellDist π ρ := by
  unfold kemenySnellDist; exact Finset.sum_nonneg fun e _ ↦ Sym2.ind (fun _ _ ↦ abs_nonneg _) e

/-- On strict rankings, the Kemeny–Snell distance is twice the Kendall tau distance. -/
theorem kemenySnellDist_toRankingWithTies {V : Type*} [Fintype V] [DecidableEq V]
    (π ρ : StrictRanking V) :
    kemenySnellDist π.toRankingWithTies ρ.toRankingWithTies = 2 * kendallTauDist π ρ := by
  unfold kemenySnellDist kendallTauDist; dsimp only [StrictRanking.toRankingWithTies]; ring

/-- The objective function $f^{\texttt{KPT}}_P(\pi) = \sum_{\rho \in P} d_{\mathrm{KS}}(\pi, \rho)$
of the Kemeny problem with ties (\texttt{KPT}). -/
noncomputable def kptObjective {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (RankingWithTies V)) (π : RankingWithTies V) : ℝ :=
  ∑ ρ ∈ P, kemenySnellDist π ρ

/-- Definitional unfolding of `kptObjective`. -/
lemma kptObjective_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (RankingWithTies V)) (π : RankingWithTies V) :
    kptObjective P π = ∑ ρ ∈ P, kemenySnellDist π ρ := rfl

/-- A ranking with ties $\pi$ is a Kemeny ranking with ties for $P$ if it minimizes
$f^{\texttt{KPT}}_P$ over all rankings with ties on $V$. -/
def IsKemenyRankingWithTies {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (RankingWithTies V)) (π : RankingWithTies V) : Prop :=
  ∀ σ : RankingWithTies V, kptObjective P π ≤ kptObjective P σ

/-- Pairwise real-valued strict preference and tie weights $W = (w^\succ_{uv}, w^\sim_{uv})$ for an
instance of the linear ordering problem with ties (\texttt{LOPT}), satisfying the symmetry
convention $w^\sim_{uv} = w^\sim_{vu}$. -/
structure LOPTWeights (V : Type*) where
  /-- Weight $w^\succ_{uv}$ assigned when candidate $u$ is ranked strictly above $v$. -/
  wStrict : V → V → ℝ
  /-- Weight $w^\sim_{uv}$ assigned when candidates $u$ and $v$ are tied. -/
  wTie : V → V → ℝ
  /-- Symmetry convention $w^\sim_{uv} = w^\sim_{vu}$. -/
  wTie_symm : ∀ u v : V, wTie u v = wTie v u

/-- The contribution of an unordered candidate pair $\{u, v\}$ to the \texttt{LOPT} objective:
$w^\succ_{uv} \mathbf{1}[u \succ_\pi v] + w^\succ_{vu} \mathbf{1}[v \succ_\pi u] +
w^\sim_{uv} \mathbf{1}[u \sim_\pi v]$. -/
def loptPairContrib {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) (u v : V) : ℝ :=
  (if π.Prefers u v then W.wStrict u v else 0) +
    (if π.Prefers v u then W.wStrict v u else 0) +
    (if π.Tied u v then W.wTie u v else 0)

theorem loptPairContrib_symm {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) (u v : V) :
    loptPairContrib W π u v = loptPairContrib W π v u := by
  simp only [loptPairContrib, W.wTie_symm u v, π.tied_comm u v]; ring

theorem loptPairContrib_of_prefers {V : Type*} [Fintype V]
    (W : LOPTWeights V) {π : RankingWithTies V} {u v : V} (h : π.Prefers u v) :
    loptPairContrib W π u v = W.wStrict u v := by
  unfold loptPairContrib RankingWithTies.Prefers RankingWithTies.Tied at *
  have h1 : ¬ (π v < π u) := Nat.lt_asymm h
  have h2 : ¬ (π u = π v) := Nat.ne_of_lt h
  simp [h, h1, h2]

theorem loptPairContrib_of_prefers_rev {V : Type*} [Fintype V]
    (W : LOPTWeights V) {π : RankingWithTies V} {u v : V} (h : π.Prefers v u) :
    loptPairContrib W π u v = W.wStrict v u := by
  rw [loptPairContrib_symm]; exact loptPairContrib_of_prefers W h

theorem loptPairContrib_of_tied {V : Type*} [Fintype V]
    (W : LOPTWeights V) {π : RankingWithTies V} {u v : V} (h : π.Tied u v) :
    loptPairContrib W π u v = W.wTie u v := by
  unfold loptPairContrib RankingWithTies.Prefers RankingWithTies.Tied at *; simp [h]

/-- The objective function
$$f^{\texttt{LOPT}}_W(\pi) = \sum_{\{u, v\} \in \mathcal{U}}
(w^\succ_{uv} \mathbf{1}[u \succ_\pi v] + w^\succ_{vu} \mathbf{1}[v \succ_\pi u] +
w^\sim_{uv} \mathbf{1}[u \sim_\pi v])$$
of the linear ordering problem with ties $\texttt{LOPT}(W)$. -/
noncomputable def loptObjective {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (π : RankingWithTies V) : ℝ :=
  ∑ e ∈ unorderedPairs V,
    Sym2.lift ⟨loptPairContrib W π, loptPairContrib_symm W π⟩ e

/-- Definitional unfolding of `loptObjective`. -/
lemma loptObjective_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    loptObjective W π =
      ∑ e ∈ unorderedPairs V,
        Sym2.lift ⟨loptPairContrib W π, loptPairContrib_symm W π⟩ e := rfl

/-- A ranking with ties $\pi$ is optimal for $\texttt{LOPT}(W)$ if it maximizes
$f^{\texttt{LOPT}}_W$ over all rankings with ties on $V$. -/
def IsOptimalLOPT {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (π : RankingWithTies V) : Prop :=
  ∀ σ : RankingWithTies V, loptObjective W σ ≤ loptObjective W π

/-- Every instance $\texttt{LOPT}(W)$ admits at least one optimal ranking with ties. -/
theorem exists_isOptimalLOPT {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) : ∃ π : RankingWithTies V, IsOptimalLOPT W π := by
  classical
  let : Fintype (RankingWithTies V) := Fintype.ofFinite (RankingWithTies V)
  obtain ⟨π, _, hπ⟩ :=
    Finset.exists_max_image Finset.univ (loptObjective W) Finset.univ_nonempty
  exact ⟨π, fun σ ↦ hπ σ (Finset.mem_univ σ)⟩

/-- The \texttt{LOPT} weights induced by a profile $P$ of rankings with ties:
$w^\succ_{uv} = p_{uv} - p_{vu}$ and $w^\sim_{uv} = t_{uv}$, where
$p_{uv} = |\{\rho \in P : u \succ_\rho v\}|$ and $t_{uv} = |\{\rho \in P : u \sim_\rho v\}|$. -/
noncomputable def kptToLOPTWeights {V : Type*} [Fintype V]
    (P : Finset (RankingWithTies V)) : LOPTWeights V where
  wStrict u v :=
    ((P.filter fun ρ ↦ ρ.Prefers u v).card : ℝ) -
      ((P.filter fun ρ ↦ ρ.Prefers v u).card : ℝ)
  wTie u v := ((P.filter fun ρ ↦ ρ.Tied u v).card : ℝ)
  wTie_symm u v := by simp only [RankingWithTies.tied_iff, eq_comm]

private lemma kpt_lopt_single_pair_identity {V : Type*} [Fintype V]
    (π ρ : RankingWithTies V) (u v : V) :
    |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))| +
      ((if π.Prefers u v then
          (((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ) -
            ((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ))
        else 0) +
      (if π.Prefers v u then
          (((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ) -
            ((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ))
        else 0) +
      (if π.Tied u v then ((if ρ.Tied u v then 1 else 0 : ℕ) : ℝ) else 0)) = 1 := by
  simp only [RankingWithTies.prefers_iff, RankingWithTies.tied_iff]
  rcases lt_trichotomy (π u) (π v) with hπ | hπ | hπ <;>
    rcases lt_trichotomy (ρ u) (ρ v) with hρ | hρ | hρ
  · rw [intSgn_of_neg (by omega), intSgn_of_neg (by omega)]; split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_neg (by omega), show ((ρ u : ℤ) - (ρ v : ℤ)) = 0 by omega, intSgn_zero]
    split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_neg (by omega), intSgn_of_pos (by omega)]; split_ifs <;> first | omega | norm_num
  · rw [show ((π u : ℤ) - (π v : ℤ)) = 0 by omega, intSgn_zero, intSgn_of_neg (by omega)]
    split_ifs <;> first | omega | norm_num
  · rw [show ((π u : ℤ) - (π v : ℤ)) = 0 by omega,
      show ((ρ u : ℤ) - (ρ v : ℤ)) = 0 by omega, intSgn_zero]
    split_ifs <;> first | omega | norm_num
  · rw [show ((π u : ℤ) - (π v : ℤ)) = 0 by omega, intSgn_zero, intSgn_of_pos (by omega)]
    split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_pos (by omega), intSgn_of_neg (by omega)]; split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_pos (by omega), show ((ρ u : ℤ) - (ρ v : ℤ)) = 0 by omega, intSgn_zero]
    split_ifs <;> first | omega | norm_num
  · rw [intSgn_of_pos (by omega), intSgn_of_pos (by omega)]; split_ifs <;> first | omega | norm_num

/-- For every ranking with ties $\pi$,
$f^{\texttt{KPT}}_P(\pi) + f^{\texttt{LOPT}}_W(\pi) = |P| |\mathcal{U}|$. -/
theorem kptObjective_add_loptObjective_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (RankingWithTies V)) (π : RankingWithTies V) :
    kptObjective P π + loptObjective (kptToLOPTWeights P) π =
      (P.card : ℝ) * ((unorderedPairs V).card : ℝ) := by
  unfold kptObjective kemenySnellDist loptObjective
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hpair : ∀ e ∈ unorderedPairs V,
      (∑ ρ ∈ P,
        Sym2.lift ⟨fun u v ↦
          |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))|,
          fun _ _ ↦ abs_intSgn_sub_intSgn_comm _ _ _ _⟩ e) +
      Sym2.lift ⟨loptPairContrib (kptToLOPTWeights P) π,
        loptPairContrib_symm (kptToLOPTWeights P) π⟩ e = (P.card : ℝ) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      change (∑ ρ ∈ P, |intSgn ((π u : ℤ) - (π v : ℤ)) - intSgn ((ρ u : ℤ) - (ρ v : ℤ))|) +
        loptPairContrib (kptToLOPTWeights P) π u v = (P.card : ℝ)
      unfold loptPairContrib kptToLOPTWeights
      simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
      have hite1 :
          (if π.Prefers u v then
            ∑ ρ ∈ P, (((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ) -
              ((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ))
          else 0) =
          ∑ ρ ∈ P, if π.Prefers u v then
            (((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ) -
              ((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ))
          else 0 := by split_ifs <;> simp
      have hite2 :
          (if π.Prefers v u then
            ∑ ρ ∈ P, (((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ) -
              ((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ))
          else 0) =
          ∑ ρ ∈ P, if π.Prefers v u then
            (((if ρ.Prefers v u then 1 else 0 : ℕ) : ℝ) -
              ((if ρ.Prefers u v then 1 else 0 : ℕ) : ℝ))
          else 0 := by split_ifs <;> simp
      have hite3 :
          (if π.Tied u v then ∑ ρ ∈ P, ((if ρ.Tied u v then 1 else 0 : ℕ) : ℝ) else 0) =
          ∑ ρ ∈ P, if π.Tied u v then ((if ρ.Tied u v then 1 else 0 : ℕ) : ℝ) else 0 := by
        split_ifs <;> simp
      rw [hite1, hite2, hite3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun ρ _ ↦ kpt_lopt_single_pair_identity π ρ u v),
        Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A ranking with ties minimizes the \texttt{KPT} objective if and only if it maximizes the
corresponding \texttt{LOPT} objective. -/
theorem isKemenyRankingWithTies_iff_isOptimalLOPT {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (RankingWithTies V)) (π : RankingWithTies V) :
    IsKemenyRankingWithTies P π ↔ IsOptimalLOPT (kptToLOPTWeights P) π := by
  unfold IsKemenyRankingWithTies IsOptimalLOPT
  refine ⟨fun h σ ↦ ?_, fun h σ ↦ ?_⟩ <;>
  · have hπ := kptObjective_add_loptObjective_eq P π
    have hσ := kptObjective_add_loptObjective_eq P σ
    linarith [h σ]

namespace LOPTWeights

variable {V : Type*}

/-- The minimum of the three weights $\min\{w^\succ_{uv}, w^\succ_{vu}, w^\sim_{uv}\}$ associated
with a pair of candidates $\{u, v\}$. -/
def pairMin (W : LOPTWeights V) (u v : V) : ℝ :=
  min (W.wStrict u v) (min (W.wStrict v u) (W.wTie u v))

lemma pairMin_def (W : LOPTWeights V) (u v : V) :
    W.pairMin u v = min (W.wStrict u v) (min (W.wStrict v u) (W.wTie u v)) := rfl

theorem pairMin_symm (W : LOPTWeights V) (u v : V) :
    W.pairMin u v = W.pairMin v u := by
  unfold pairMin; rw [W.wTie_symm u v, min_left_comm (W.wStrict u v)]

theorem pairMin_le_wStrict (W : LOPTWeights V) (u v : V) : W.pairMin u v ≤ W.wStrict u v :=
  min_le_left _ _
theorem pairMin_le_wStrict_rev (W : LOPTWeights V) (u v : V) : W.pairMin u v ≤ W.wStrict v u :=
  le_trans (min_le_right _ _) (min_le_left _ _)
theorem pairMin_le_wTie (W : LOPTWeights V) (u v : V) : W.pairMin u v ≤ W.wTie u v :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- An instance $\texttt{LOPT}(W)$ is normalized if
$\min\{w^\succ_{uv}, w^\succ_{vu}, w^\sim_{uv}\} = 0$ for every distinct pair
$\{u, v\} \in \mathcal{U}$. -/
def IsNormalized (W : LOPTWeights V) : Prop := ∀ u v : V, u ≠ v → W.pairMin u v = 0

lemma isNormalized_def (W : LOPTWeights V) :
    W.IsNormalized = ∀ u v : V, u ≠ v → W.pairMin u v = 0 := rfl

theorem IsNormalized.wStrict_nonneg {W : LOPTWeights V} (hW : W.IsNormalized)
    {u v : V} (huv : u ≠ v) : 0 ≤ W.wStrict u v := by
  rw [← hW u v huv]; exact W.pairMin_le_wStrict u v

theorem IsNormalized.wTie_nonneg {W : LOPTWeights V} (hW : W.IsNormalized)
    {u v : V} (huv : u ≠ v) : 0 ≤ W.wTie u v := by
  rw [← hW u v huv]; exact W.pairMin_le_wTie u v

/-- Normalize an instance $\texttt{LOPT}(W)$ by subtracting
$\min\{w^\succ_{uv}, w^\succ_{vu}, w^\sim_{uv}\}$ from all three weights of each pair. -/
def normalize (W : LOPTWeights V) : LOPTWeights V where
  wStrict u v := W.wStrict u v - W.pairMin u v
  wTie u v := W.wTie u v - W.pairMin u v
  wTie_symm u v := by rw [W.wTie_symm u v, W.pairMin_symm u v]

@[simp] theorem normalize_wStrict (W : LOPTWeights V) (u v : V) :
    W.normalize.wStrict u v = W.wStrict u v - W.pairMin u v := rfl
@[simp] theorem normalize_wTie (W : LOPTWeights V) (u v : V) :
    W.normalize.wTie u v = W.wTie u v - W.pairMin u v := rfl

theorem normalize_wStrict_nonneg (W : LOPTWeights V) (u v : V) : 0 ≤ W.normalize.wStrict u v :=
  sub_nonneg.mpr (W.pairMin_le_wStrict u v)
theorem normalize_wTie_nonneg (W : LOPTWeights V) (u v : V) : 0 ≤ W.normalize.wTie u v :=
  sub_nonneg.mpr (W.pairMin_le_wTie u v)

@[simp]
theorem pairMin_normalize (W : LOPTWeights V) (u v : V) :
    W.normalize.pairMin u v = 0 := by
  apply le_antisymm
  · rcases min_choice (W.wStrict u v) (min (W.wStrict v u) (W.wTie u v)) with h | h
    · refine le_trans (W.normalize.pairMin_le_wStrict u v) ?_
      rw [normalize_wStrict, pairMin_def, h, sub_self]
    · rcases min_choice (W.wStrict v u) (W.wTie u v) with h' | h'
      · refine le_trans (W.normalize.pairMin_le_wStrict_rev u v) ?_
        rw [normalize_wStrict, W.pairMin_symm v u, pairMin_def, h, h', sub_self]
      · refine le_trans (W.normalize.pairMin_le_wTie u v) ?_
        rw [normalize_wTie, pairMin_def, h, h', sub_self]
  · exact le_min (W.normalize_wStrict_nonneg u v)
      (le_min (W.normalize_wStrict_nonneg v u) (W.normalize_wTie_nonneg u v))

/-- The normalized weights `W.normalize` always satisfy `IsNormalized`. -/
theorem isNormalized_normalize (W : LOPTWeights V) : W.normalize.IsNormalized :=
  fun u v _ ↦ W.pairMin_normalize u v

end LOPTWeights

/-- Subtracting `W.pairMin u v` from all three weights shifts `loptPairContrib` by
`W.pairMin u v`. -/
theorem loptPairContrib_eq_normalize_add {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) (u v : V) :
    loptPairContrib W π u v = loptPairContrib W.normalize π u v + W.pairMin u v := by
  rcases π.prefers_or_tied_or_prefers u v with h | h | h
  · rw [loptPairContrib_of_prefers W h, loptPairContrib_of_prefers W.normalize h,
      LOPTWeights.normalize_wStrict, sub_add_cancel]
  · rw [loptPairContrib_of_tied W h, loptPairContrib_of_tied W.normalize h,
      LOPTWeights.normalize_wTie, sub_add_cancel]
  · rw [loptPairContrib_of_prefers_rev W h, loptPairContrib_of_prefers_rev W.normalize h,
      LOPTWeights.normalize_wStrict, W.pairMin_symm v u, sub_add_cancel]

/-- Subtracting `W.pairMin u v` from all three weights shifts `loptObjective` by a constant
independent of the ranking $\pi$. -/
theorem loptObjective_eq_loptObjective_normalize_add {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    loptObjective W π =
      loptObjective W.normalize π +
        ∑ e ∈ unorderedPairs V, Sym2.lift ⟨W.pairMin, W.pairMin_symm⟩ e := by
  unfold loptObjective; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦
    Sym2.ind (fun u v ↦ loptPairContrib_eq_normalize_add W π u v) e

/-- Weight normalization preserves the set of optimal rankings with ties. -/
theorem isOptimalLOPT_normalize_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    IsOptimalLOPT W.normalize π ↔ IsOptimalLOPT W π := by
  unfold IsOptimalLOPT
  refine ⟨fun h σ ↦ ?_, fun h σ ↦ ?_⟩ <;>
  · have hσ := loptObjective_eq_loptObjective_normalize_add W σ
    have hπ := loptObjective_eq_loptObjective_normalize_add W π
    linarith [h σ]

/-! ### 4. Extended majority graph $H_W = (V, B_W)$ and tie-dominant components -/

/-- Predicate expressing that among three real weights $a, b, c \in \mathbb{R}$, exactly two attain
the maximum. -/
def ExactlyTwoAttainMax (a b c : ℝ) : Prop :=
  (a = b ∧ c < a) ∨ (a = c ∧ b < a) ∨ (b = c ∧ a < b)

lemma exactlyTwoAttainMax_def (a b c : ℝ) :
    ExactlyTwoAttainMax a b c = ((a = b ∧ c < a) ∨ (a = c ∧ b < a) ∨ (b = c ∧ a < b)) := rfl

theorem exactlyTwoAttainMax_swap_first_two {a b c : ℝ} :
    ExactlyTwoAttainMax a b c ↔ ExactlyTwoAttainMax b a c := by
  unfold ExactlyTwoAttainMax
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact .inl ⟨h1.symm, h1 ▸ h2⟩
  · exact .inr (.inr ⟨h1, h2⟩)
  · exact .inr (.inl ⟨h1, h2⟩)
  · exact .inl ⟨h1.symm, h1 ▸ h2⟩
  · exact .inr (.inr ⟨h1, h2⟩)
  · exact .inr (.inl ⟨h1, h2⟩)

theorem exactlyTwoAttainMax_add_const (a b c d : ℝ) :
    ExactlyTwoAttainMax (a - d) (b - d) (c - d) ↔ ExactlyTwoAttainMax a b c := by
  unfold ExactlyTwoAttainMax
  simp

/-- The extended majority graph $H_W = (V, B_W)$ of an instance $\texttt{LOPT}(W)$,
where for distinct candidates $x \neq y$, the arc $(x, y) \in B_W$ is present when:
- (C1) $w^\succ_{xy} > \max\{w^\succ_{yx}, w^\sim_{xy}\}$, or
- (C3) $w^\sim_{xy} > \max\{w^\succ_{xy}, w^\succ_{yx}\}$, or
- (C4) `ExactlyTwoAttainMax (W.wStrict x y) (W.wStrict y x) (W.wTie x y)`.
Condition (C2) corresponds to $(y, x) \in B_W$. -/
def extendedMajorityGraph {V : Type*} (W : LOPTWeights V) : Digraph V where
  Adj x y :=
    x ≠ y ∧
      (max (W.wStrict y x) (W.wTie x y) < W.wStrict x y ∨
        max (W.wStrict x y) (W.wStrict y x) < W.wTie x y ∨
        ExactlyTwoAttainMax (W.wStrict x y) (W.wStrict y x) (W.wTie x y))

/-- Definitional unfolding of `extendedMajorityGraph`. -/
lemma extendedMajorityGraph_adj {V : Type*} (W : LOPTWeights V) (x y : V) :
    (extendedMajorityGraph W).Adj x y ↔
      x ≠ y ∧
        (max (W.wStrict y x) (W.wTie x y) < W.wStrict x y ∨
          max (W.wStrict x y) (W.wStrict y x) < W.wTie x y ∨
          ExactlyTwoAttainMax (W.wStrict x y) (W.wStrict y x) (W.wTie x y)) := .rfl

/-- The extended majority graph $H_W$ is loopless. -/
theorem isLoopless_extendedMajorityGraph {V : Type*} (W : LOPTWeights V) :
    (extendedMajorityGraph W).IsLoopless :=
  fun _ h ↦ h.1 rfl

private def arcWeightCond (a b c : ℝ) : Prop :=
  max b c < a ∨ max a b < c ∨ ExactlyTwoAttainMax a b c

private lemma not_arcWeightCond_and_not_iff (a b c : ℝ) :
    ¬ arcWeightCond a b c ∧ ¬ arcWeightCond b a c ↔ a = b ∧ b = c := by
  unfold arcWeightCond ExactlyTwoAttainMax
  simp only [max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy a b with hab | hab | hab <;>
      rcases lt_trichotomy b c with hbc | hbc | hbc
    · exact absurd (.inr (.inl ⟨by linarith, hbc⟩)) h1
    · exact absurd (.inr (.inr (.inr (.inr ⟨hbc, hab⟩)))) h1
    · exact absurd (.inl ⟨hab, hbc⟩) h2
    · exact absurd (.inr (.inl ⟨by linarith, hbc⟩)) h1
    · exact ⟨hab, hbc⟩
    · exact absurd (.inr (.inr (.inl ⟨hab, by linarith⟩))) h1
    · rcases lt_trichotomy a c with hac | hac | hac
      · exact absurd (.inr (.inl ⟨hac, hbc⟩)) h1
      · exact absurd (.inr (.inr (.inr (.inl ⟨hac, hab⟩)))) h1
      · exact absurd (.inl ⟨hab, hac⟩) h1
    · exact absurd (.inl ⟨hab, by linarith⟩) h1
    · exact absurd (.inl ⟨hab, by linarith⟩) h1
  · rintro ⟨rfl, rfl⟩
    constructor <;> rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma arcWeightCond_and_not_iff (a b c : ℝ) :
    arcWeightCond a b c ∧ ¬ arcWeightCond b a c ↔ max b c < a := by
  unfold arcWeightCond ExactlyTwoAttainMax
  simp only [max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | ⟨hac, hbc⟩ | ⟨hab, hca⟩ | ⟨hac, hba⟩ | ⟨hbc, hba⟩
    · exact h1
    · exact absurd (.inr (.inl ⟨hbc, hac⟩)) h2
    · exact absurd (.inr (.inr (.inl ⟨hab.symm, hab ▸ hca⟩))) h2
    · exact absurd (.inr (.inr (.inr (.inr ⟨hac, hba⟩)))) h2
    · exact absurd (.inr (.inr (.inr (.inl ⟨hbc, hba⟩)))) h2
  · rintro ⟨hba, hca⟩
    refine ⟨.inl ⟨hba, hca⟩, ?_⟩
    rintro (⟨hab, _⟩ | ⟨_, hac⟩ | ⟨hab, _⟩ | ⟨_, hab⟩ | ⟨_, hab⟩) <;> linarith

private lemma arcWeightCond_and_iff (a b c : ℝ) :
    arcWeightCond a b c ∧ arcWeightCond b a c ↔
      max a b < c ∨ ExactlyTwoAttainMax a b c := by
  unfold arcWeightCond
  rw [max_comm b a, ← exactlyTwoAttainMax_swap_first_two]
  constructor
  · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩
    · rw [max_lt_iff] at h1 h2; linarith
    · exact .inl h2
    · exact .inr h2
    · exact .inl h1
    · exact .inl h1
    · exact .inl h1
    · exact .inr h1
    · exact .inl h2
    · exact .inr h1
  · rintro (h | h)
    · exact ⟨.inr (.inl h), .inr (.inl h)⟩
    · exact ⟨.inr (.inr h), .inr (.inr h)⟩

/-- For distinct candidates $x \neq y$, neither $(x, y)$ nor $(y, x)$ is an arc of $H_W$ if and
only if all three weights $w^\succ_{xy}, w^\succ_{yx}, w^\sim_{xy}$ are equal. -/
theorem not_adj_and_not_adj_iff {V : Type*} (W : LOPTWeights V) {x y : V} (hxy : x ≠ y) :
    ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x ↔
      W.wStrict x y = W.wStrict y x ∧ W.wStrict y x = W.wTie x y := by
  change ¬ (x ≠ y ∧ arcWeightCond (W.wStrict x y) (W.wStrict y x) (W.wTie x y)) ∧
      ¬ (y ≠ x ∧ arcWeightCond (W.wStrict y x) (W.wStrict x y) (W.wTie y x)) ↔ _
  rw [W.wTie_symm y x, and_iff_right hxy, and_iff_right hxy.symm]
  exact not_arcWeightCond_and_not_iff _ _ _

/-- For a normalized instance $\texttt{LOPT}(W)$ and distinct candidates $x \neq y$ with neither
$(x, y)$ nor $(y, x)$ in $B_W$, all three weights $w^\succ_{xy}, w^\succ_{yx}, w^\sim_{xy}$ are
zero. -/
theorem weights_eq_zero_of_not_adj_of_isNormalized {V : Type*} {W : LOPTWeights V}
    (hW : W.IsNormalized) {x y : V} (hxy : x ≠ y)
    (h1 : ¬ (extendedMajorityGraph W).Adj x y) (h2 : ¬ (extendedMajorityGraph W).Adj y x) :
    W.wStrict x y = 0 ∧ W.wStrict y x = 0 ∧ W.wTie x y = 0 := by
  obtain ⟨hab, hbc⟩ := (not_adj_and_not_adj_iff W hxy).mp ⟨h1, h2⟩
  have hmin : W.pairMin x y = 0 := hW x y hxy
  unfold LOPTWeights.pairMin at hmin
  rw [← hbc, ← hab, min_self, min_self] at hmin
  exact ⟨hmin, hab.symm.trans hmin, hbc.symm.trans (hab.symm.trans hmin)⟩

/-- For distinct candidates $x \neq y$, $H_W$ has the directed arc $(x, y)$ without the reverse arc
$(y, x)$ if and only if $w^\succ_{xy} > \max\{w^\succ_{yx}, w^\sim_{xy}\}$ (Condition (C1)). -/
theorem adj_and_not_adj_iff {V : Type*} (W : LOPTWeights V) {x y : V} (hxy : x ≠ y) :
    (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x ↔
      max (W.wStrict y x) (W.wTie x y) < W.wStrict x y := by
  change (x ≠ y ∧ arcWeightCond (W.wStrict x y) (W.wStrict y x) (W.wTie x y)) ∧
      ¬ (y ≠ x ∧ arcWeightCond (W.wStrict y x) (W.wStrict x y) (W.wTie y x)) ↔ _
  rw [W.wTie_symm y x, and_iff_right hxy, and_iff_right hxy.symm]
  exact arcWeightCond_and_not_iff _ _ _

/-- For distinct candidates $x \neq y$, both $(x, y)$ and $(y, x)$ belong to $B_W$ if and only if
Condition (C3) or Condition (C4) holds. -/
theorem adj_and_adj_iff {V : Type*} (W : LOPTWeights V) {x y : V} (hxy : x ≠ y) :
    (extendedMajorityGraph W).Adj x y ∧ (extendedMajorityGraph W).Adj y x ↔
      max (W.wStrict x y) (W.wStrict y x) < W.wTie x y ∨
        ExactlyTwoAttainMax (W.wStrict x y) (W.wStrict y x) (W.wTie x y) := by
  change (x ≠ y ∧ arcWeightCond (W.wStrict x y) (W.wStrict y x) (W.wTie x y)) ∧
      (y ≠ x ∧ arcWeightCond (W.wStrict y x) (W.wStrict x y) (W.wTie y x)) ↔ _
  rw [W.wTie_symm y x, and_iff_right hxy, and_iff_right hxy.symm]
  exact arcWeightCond_and_iff _ _ _

/-- Weight normalization leaves the extended majority graph $H_W$ unchanged. -/
@[simp]
theorem extendedMajorityGraph_normalize {V : Type*} (W : LOPTWeights V) :
    extendedMajorityGraph W.normalize = extendedMajorityGraph W := by
  ext x y
  simp only [extendedMajorityGraph_adj, LOPTWeights.normalize_wStrict, LOPTWeights.normalize_wTie,
    W.pairMin_symm y x, max_lt_iff, sub_lt_sub_iff_right, exactlyTwoAttainMax_add_const]

/-- A strongly connected component $Y \in \mathcal{Q}_W$ of the extended majority graph $H_W$ is
*tie-dominant* if $w^\sim_{xy} \ge \max\{w^\succ_{xy}, w^\succ_{yx}\}$
for all distinct $x, y \in Y$. -/
def IsTieDominant {V : Type*} (W : LOPTWeights V) (Y : (extendedMajorityGraph W).SCC) : Prop :=
  ∀ x ∈ Y.carrier, ∀ y ∈ Y.carrier, x ≠ y →
    max (W.wStrict x y) (W.wStrict y x) ≤ W.wTie x y

lemma isTieDominant_def {V : Type*} (W : LOPTWeights V) (Y : (extendedMajorityGraph W).SCC) :
    IsTieDominant W Y =
      (∀ x ∈ Y.carrier, ∀ y ∈ Y.carrier, x ≠ y →
        max (W.wStrict x y) (W.wStrict y x) ≤ W.wTie x y) := rfl

/-- Within any tie-dominant component $Y \in \mathcal{Q}_W$, adjacency in $H_W$ is symmetric:
$(x, y) \in B_W$ if and only if $(y, x) \in B_W$ (and hence whenever one arc is present, both
are). -/
theorem adj_symm_of_isTieDominant {V : Type*} {W : LOPTWeights V}
    {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {x y : V} (hx : x ∈ Y.carrier) (hy : y ∈ Y.carrier) :
    (extendedMajorityGraph W).Adj x y ↔ (extendedMajorityGraph W).Adj y x := by
  suffices h : ∀ {u v : V}, u ∈ Y.carrier → v ∈ Y.carrier →
      (extendedMajorityGraph W).Adj u v → (extendedMajorityGraph W).Adj v u from
    ⟨h hx hy, h hy hx⟩
  intro u v hu hv hadj
  rw [extendedMajorityGraph_adj] at hadj ⊢
  rcases hadj with ⟨huv, h1 | h3 | h4⟩
  · have hle := hY u hu v hv huv
    rw [max_le_iff] at hle
    rw [max_lt_iff] at h1
    linarith
  · refine ⟨huv.symm, .inr (.inl ?_)⟩
    rwa [W.wTie_symm v u, max_comm]
  · refine ⟨huv.symm, .inr (.inr ?_)⟩
    rwa [W.wTie_symm v u, ← exactlyTwoAttainMax_swap_first_two]

end Papers.arxiv_2609_19593
