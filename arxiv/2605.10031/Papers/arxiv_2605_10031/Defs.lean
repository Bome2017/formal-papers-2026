module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Min Sum Set Cover: Problem Definitions, KC LP Relaxation, and Kernels

This module formalizes the core combinatorial, linear-programming, and kernel definitions from
Sections 1–2 of Amey Bhangale and Yezhou Zhang, *"A 4.509-Approximation Algorithm for Generalized
Min Sum Set Cover"* (`arXiv:2605.10031`), including:

- Generalized Min Sum Set Cover (`GMSSCInstance`) and its Min Latency Set Cover special case
  (`IsMLSC`), schedules, cover times `Cov_σ(e)`, and optimal integral cover time.
- The Knapsack Cover (KC) linear program relaxation (`LPFeasible`, `IsNormalizedLP`, `lpEdgeCost`,
  `lpTotalCost`), integral feasibility, normalization to tight `u_{e,t}`, and existence of an
  optimal LP solution (`exists_lpOptimal`).
- Prefix sums (`prefixLt`, `prefixLe`) and causal kernel transforms (`kernelApply`, `gmsscKernel`,
  `mlscKernel`, `zV`, `zE`, `thresholdTime`).
-/

public section

namespace Papers.arxiv_2605_10031

open Set
open scoped BigOperators

/-! ### GMSSC Problem Instances and Integral Schedules -/

/-- A finite instance of the Generalized Min Sum Set Cover (GMSSC) problem on vertex type `V`
and hyperedge index type `E`, where each hyperedge `e` has vertex set `edge e` and covering
requirement `1 ≤ req e ≤ |edge e|`. -/
@[ext]
structure GMSSCInstance (V E : Type*) where
  /-- The finite vertex subset belonging to each hyperedge. -/
  edge : E → Finset V
  /-- The covering requirement `k_e` of each hyperedge. -/
  req : E → ℕ
  /-- Every hyperedge has a positive covering requirement `k_e ≥ 1`. -/
  req_pos : ∀ e, 1 ≤ req e
  /-- Every hyperedge has covering requirement at most its cardinality `k_e ≤ |e|`. -/
  req_le_card : ∀ e, req e ≤ (edge e).card

/-- The Min Latency Set Cover (MLSC) special case of GMSSC, where `k_e = |e|` for every edge. -/
@[expose]
def GMSSCInstance.IsMLSC {V E : Type*} (H : GMSSCInstance V E) : Prop :=
  ∀ e, H.req e = (H.edge e).card

/-- A schedule (ordering) of a finite vertex set `V` is a bijection `V ≃ Fin (Fintype.card V)`. -/
abbrev Schedule (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- The 1-based time slot `σ(v) ∈ {1, …, |V|}` assigned to vertex `v` by schedule `σ`. -/
@[expose]
def schedTime {V : Type*} [Fintype V] (σ : Schedule V) (v : V) : ℕ :=
  (σ v : ℕ) + 1

/-- Explicit formula `schedTime σ v = (σ v : ℕ) + 1`. -/
theorem schedTime_eq_succ {V : Type*} [Fintype V] (σ : Schedule V) (v : V) :
    schedTime σ v = (σ v : ℕ) + 1 := rfl

/-- Every scheduled time is at least `1`. -/
theorem schedTime_pos {V : Type*} [Fintype V] (σ : Schedule V) (v : V) :
    1 ≤ schedTime σ v :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every scheduled time is at most `|V|`. -/
theorem schedTime_le_card {V : Type*} [Fintype V] (σ : Schedule V) (v : V) :
    schedTime σ v ≤ Fintype.card V :=
  (σ v).isLt

/-- Distinct vertices receive distinct schedule times. -/
theorem schedTime_injective {V : Type*} [Fintype V] (σ : Schedule V) :
    Function.Injective (schedTime σ) := by
  intro u v h
  exact σ.injective (Fin.ext (Nat.succ.inj h))

private lemma exists_cover_slot {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) :
    ∃ t : ℕ, 1 ≤ t ∧ H.req e ≤ ((H.edge e).filter fun v ↦ schedTime σ v ≤ t).card := by
  refine ⟨Fintype.card V, ?_, ?_⟩
  · have h1 := H.req_pos e
    have h2 := H.req_le_card e
    have h3 : (H.edge e).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  · have hfilt : (H.edge e).filter (fun v ↦ schedTime σ v ≤ Fintype.card V) = H.edge e := by
      rw [Finset.filter_eq_self]
      intro v _
      exact schedTime_le_card σ v
    rw [hfilt]
    exact H.req_le_card e

/-- The cover time `Cov_σ(e)` of hyperedge `e` under schedule `σ`: the earliest 1-based time
`t ≥ 1` at which at least `k_e` vertices of `e` have been scheduled. -/
noncomputable def GMSSCInstance.coverTime {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) : ℕ := by
  classical
  exact Nat.find (exists_cover_slot H σ e)

/-- `Cov_σ(e) ≥ 1`. -/
theorem GMSSCInstance.one_le_coverTime {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) :
    1 ≤ H.coverTime σ e := by
  classical
  exact (Nat.find_spec (exists_cover_slot H σ e)).1

/-- At least `k_e` vertices of `e` are scheduled at or before `Cov_σ(e)`. -/
theorem GMSSCInstance.req_le_card_coverTime {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) :
    H.req e ≤ ((H.edge e).filter fun v ↦ schedTime σ v ≤ H.coverTime σ e).card := by
  classical
  exact (Nat.find_spec (exists_cover_slot H σ e)).2

/-- `Cov_σ(e) ≤ t` iff at least `k_e` vertices of `e` are scheduled by time `t` (for `t ≥ 1`). -/
theorem GMSSCInstance.coverTime_le_iff {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) {t : ℕ} (ht : 1 ≤ t) :
    H.coverTime σ e ≤ t ↔
      H.req e ≤ ((H.edge e).filter fun v ↦ schedTime σ v ≤ t).card := by
  classical
  constructor
  · intro hle
    exact le_trans (H.req_le_card_coverTime σ e)
      (Finset.card_le_card fun v hv ↦ by
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, le_trans hv.2 hle⟩)
  · intro hcard
    exact Nat.find_min' (exists_cover_slot H σ e) ⟨ht, hcard⟩

/-- `t ≤ Cov_σ(e)` iff strictly fewer than `k_e` vertices of `e` are scheduled strictly before
time `t` (for `t ≥ 1`). -/
theorem GMSSCInstance.le_coverTime_iff {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) {t : ℕ} (ht : 1 ≤ t) :
    t ≤ H.coverTime σ e ↔
      ((H.edge e).filter fun v ↦ schedTime σ v < t).card < H.req e := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp only [H.one_le_coverTime σ e, true_iff]
    have hfilt : (H.edge e).filter (fun v ↦ schedTime σ v < 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      have := schedTime_pos σ v
      omega
    rw [hfilt, Finset.card_empty]
    exact H.req_pos e
  · have ht1 : 1 ≤ t - 1 := by omega
    have hiff := H.coverTime_le_iff σ e ht1
    have hfilt : (H.edge e).filter (fun v ↦ schedTime σ v < t) =
        (H.edge e).filter (fun v ↦ schedTime σ v ≤ t - 1) := by
      congr 1; ext v; omega
    rw [hfilt]
    constructor
    · intro h
      by_contra hge
      push Not at hge
      have := hiff.mpr hge
      omega
    · intro hlt
      by_contra hgt
      push Not at hgt
      have hle : H.coverTime σ e ≤ t - 1 := by omega
      have := hiff.mp hle
      omega

/-- `Cov_σ(e) ≤ |V|`. -/
theorem GMSSCInstance.coverTime_le_card {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) :
    H.coverTime σ e ≤ Fintype.card V := by
  classical
  have hpos : 1 ≤ Fintype.card V := by
    have h1 := H.req_pos e
    have h2 := H.req_le_card e
    have h3 : (H.edge e).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  rw [H.coverTime_le_iff σ e hpos]
  have hfilt : (H.edge e).filter (fun v ↦ schedTime σ v ≤ Fintype.card V) = H.edge e := by
    rw [Finset.filter_eq_self]
    intro v _
    exact schedTime_le_card σ v
  rw [hfilt]
  exact H.req_le_card e

/-- The total cover time `∑_{e ∈ E} Cov_σ(e)` of schedule `σ`. -/
@[expose]
noncomputable def GMSSCInstance.totalCoverTime {V E : Type*} [Fintype V] [Fintype E]
    (H : GMSSCInstance V E) (σ : Schedule V) : ℕ :=
  ∑ e : E, H.coverTime σ e

/-- Sum representation of `H.totalCoverTime σ`. -/
theorem GMSSCInstance.totalCoverTime_eq_sum {V E : Type*} [Fintype V] [Fintype E]
    (H : GMSSCInstance V E) (σ : Schedule V) :
    H.totalCoverTime σ = ∑ e : E, H.coverTime σ e := rfl

/-- The optimal integral total cover time `OPT` of a GMSSC instance `H`. -/
noncomputable def GMSSCInstance.optCoverTime {V E : Type*} [Fintype V] [Fintype E]
    (H : GMSSCInstance V E) : ℕ := by
  classical
  have hne : (Finset.univ : Finset (Schedule V)).Nonempty :=
    ⟨Fintype.equivFin V, Finset.mem_univ _⟩
  exact (Finset.univ : Finset (Schedule V)).inf' hne (fun σ ↦ H.totalCoverTime σ)

/-- Every schedule has total cover time at least `H.optCoverTime`. -/
theorem GMSSCInstance.optCoverTime_le {V E : Type*} [Fintype V] [Fintype E]
    (H : GMSSCInstance V E) (σ : Schedule V) :
    H.optCoverTime ≤ H.totalCoverTime σ := by
  classical
  exact Finset.inf'_le (f := fun σ ↦ H.totalCoverTime σ) (Finset.mem_univ σ)

/-- There exists a schedule attaining `H.optCoverTime`. -/
theorem GMSSCInstance.exists_optSchedule {V E : Type*} [Fintype V] [Fintype E]
    (H : GMSSCInstance V E) :
    ∃ σ : Schedule V, H.totalCoverTime σ = H.optCoverTime := by
  classical
  have hne : (Finset.univ : Finset (Schedule V)).Nonempty :=
    ⟨Fintype.equivFin V, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' hne (fun σ ↦ H.totalCoverTime σ)
  exact ⟨σ, hσ.symm⟩

/-! ### Prefix Sums and the Knapsack Cover (KC) Linear Program -/

/-- Strict prefix sum `f_{< t} = ∑_{1 ≤ s < t} f_s`. -/
@[expose]
def prefixLt (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 t, f s

/-- Finite-sum representation of `prefixLt f t`. -/
theorem prefixLt_eq_sum (f : ℕ → ℝ) (t : ℕ) :
    prefixLt f t = ∑ s ∈ Finset.Ico 1 t, f s := rfl

/-- Non-strict prefix sum `f_{≤ t} = ∑_{1 ≤ s ≤ t} f_s`. -/
@[expose]
def prefixLe (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, f s

/-- Finite-sum representation of `prefixLe f t`. -/
theorem prefixLe_eq_sum (f : ℕ → ℝ) (t : ℕ) :
    prefixLe f t = ∑ s ∈ Finset.Icc 1 t, f s := rfl

@[simp]
theorem prefixLt_zero (f : ℕ → ℝ) : prefixLt f 0 = 0 := by
  simp [prefixLt]

@[simp]
theorem prefixLt_one (f : ℕ → ℝ) : prefixLt f 1 = 0 := by
  simp [prefixLt]

@[simp]
theorem prefixLe_zero (f : ℕ → ℝ) : prefixLe f 0 = 0 := by
  simp [prefixLe]

/-- `f_{≤ t} = f_{< t + 1}`. -/
theorem prefixLe_eq_prefixLt_succ (f : ℕ → ℝ) (t : ℕ) :
    prefixLe f t = prefixLt f (t + 1) :=
  rfl

/-- `f_{< t + 1} = f_{< t} + f_t` for `t ≥ 1`. -/
theorem prefixLt_succ_of_pos (f : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    prefixLt f (t + 1) = prefixLt f t + f t := by
  simp only [prefixLt, Finset.sum_Ico_succ_top ht]

/-- `f_{≤ t + 1} = f_{≤ t} + f_{t + 1}`. -/
theorem prefixLe_succ (f : ℕ → ℝ) (t : ℕ) :
    prefixLe f (t + 1) = prefixLe f t + f (t + 1) := by
  rw [prefixLe_eq_prefixLt_succ, prefixLt_succ_of_pos f (Nat.succ_le_succ (Nat.zero_le t)),
    ← prefixLe_eq_prefixLt_succ]

/-- Prefix sums of nonnegative sequences are nonnegative. -/
theorem prefixLt_nonneg {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) (t : ℕ) :
    0 ≤ prefixLt f t :=
  Finset.sum_nonneg fun s _ ↦ hf s

/-- Non-strict prefix sums of nonnegative sequences are nonnegative. -/
theorem prefixLe_nonneg {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) (t : ℕ) :
    0 ≤ prefixLe f t :=
  Finset.sum_nonneg fun s _ ↦ hf s

/-- Strict prefix sums of nonnegative sequences are monotone. -/
theorem prefixLt_mono {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) :
    Monotone (prefixLt f) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hab)
    fun s _ _ ↦ hf s

/-- Non-strict prefix sums of nonnegative sequences are monotone. -/
theorem prefixLe_mono {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) :
    Monotone (prefixLe f) := by
  intro a b hab
  rw [prefixLe_eq_prefixLt_succ, prefixLe_eq_prefixLt_succ]
  exact prefixLt_mono hf (Nat.succ_le_succ hab)

/-- Splitting a strict prefix sum at an intermediate time `1 ≤ a ≤ b`. -/
theorem prefixLt_eq_add_Ico {f : ℕ → ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    prefixLt f b = prefixLt f a + ∑ s ∈ Finset.Ico a b, f s := by
  simp only [prefixLt]
  exact (Finset.sum_Ico_consecutive f ha hab).symm

/-- Feasibility of a fractional schedule `(x, u)` for the Knapsack Cover LP relaxation
(Section 2.1, equations `(1)–(4)` of `arXiv:2605.10031`), supported on the finite horizon
`{1, …, |V|}`. -/
structure LPFeasible {V E : Type*} [Fintype V] [DecidableEq V] (H : GMSSCInstance V E)
    (x : V → ℕ → ℝ) (u : E → ℕ → ℝ) : Prop where
  /-- Nonnegativity of vertex assignment variables `x_{v,t} ≥ 0`. -/
  x_nonneg : ∀ v t, 0 ≤ x v t
  /-- Nonnegativity of uncoveredness variables `u_{e,t} ≥ 0`. -/
  u_nonneg : ∀ e t, 0 ≤ u e t
  /-- Time is 1-based (`x_{v,0} = 0`). -/
  x_zero : ∀ v, x v 0 = 0
  /-- Vertex variables vanish beyond the finite horizon `|V|`. -/
  x_support : ∀ v t, Fintype.card V < t → x v t = 0
  /-- Time is 1-based (`u_{e,0} = 0`). -/
  u_zero : ∀ e, u e 0 = 0
  /-- Uncoveredness vanishes beyond the finite horizon `|V|`. -/
  u_support : ∀ e t, Fintype.card V < t → u e t = 0
  /-- Unit capacity constraint `∑_v x_{v,t} ≤ 1` for all `t`. -/
  capacity : ∀ t, ∑ v : V, x v t ≤ 1
  /-- Knapsack Cover (KC) inequalities `(k_e - |S|) u_{e,t} + ∑_{v ∈ e \ S} x_{v,<t} ≥ k_e - |S|`
  for all `e`, `t ≥ 1`, and `S ⊆ e` with `|S| < k_e`. -/
  kc : ∀ e (t : ℕ), 1 ≤ t → ∀ S : Finset V, S ⊆ H.edge e → S.card < H.req e →
    ((H.req e - S.card : ℕ) : ℝ) * u e t + ∑ v ∈ H.edge e \ S, prefixLt (x v) t ≥
      ((H.req e - S.card : ℕ) : ℝ)

/-- A normalized feasible LP solution additionally satisfies `u_{e,1} = 1` and monotonicity
`u_{e,t+1} ≤ u_{e,t}` for all `t ≥ 1` (automatically enjoyed by every optimal LP solution). -/
structure IsNormalizedLP {V E : Type*} [Fintype V] [DecidableEq V] (H : GMSSCInstance V E)
    (x : V → ℕ → ℝ) (u : E → ℕ → ℝ) : Prop extends LPFeasible H x u where
  /-- Every edge starts uncovered at `t = 1`: `u_{e,1} = 1`. -/
  u_one : ∀ e, u e 1 = 1
  /-- Uncoveredness is non-increasing in time: `u_{e,t+1} ≤ u_{e,t}` for `t ≥ 1`. -/
  u_antitone : ∀ e t, 1 ≤ t → u e (t + 1) ≤ u e t

/-- The LP fractional cover time `c_x(e) = ∑_{t=1}^{|V|} u_{e,t}` of hyperedge `e`. -/
@[expose]
def lpEdgeCost {V E : Type*} [Fintype V] (u : E → ℕ → ℝ) (e : E) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (Fintype.card V), u e t

/-- The total LP objective value `∑_{e ∈ E} c_x(e)`. -/
@[expose]
def lpTotalCost {V E : Type*} [Fintype V] [Fintype E] (u : E → ℕ → ℝ) : ℝ :=
  ∑ e : E, lpEdgeCost (V := V) u e

/-- The fractional covering increment `x_{e,t} = u_{e,t} - u_{e,t+1}` for `t ≥ 1` (`0` at `0`). -/
@[expose]
def edgeIncr {E : Type*} (u : E → ℕ → ℝ) (e : E) (t : ℕ) : ℝ :=
  if 1 ≤ t then u e t - u e (t + 1) else 0

/-- Edge increments of a normalized LP solution are nonnegative. -/
theorem edgeIncr_nonneg {V E : Type*} [Fintype V] [DecidableEq V] {H : GMSSCInstance V E}
    {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : IsNormalizedLP H x u) (e : E) (t : ℕ) :
    0 ≤ edgeIncr u e t := by
  simp only [edgeIncr]
  split_ifs with ht
  · linarith [h.u_antitone e t ht]
  · exact le_rfl

/-- Edge increments vanish beyond the horizon `|V|`. -/
theorem edgeIncr_support {V E : Type*} [Fintype V] [DecidableEq V] {H : GMSSCInstance V E}
    {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : LPFeasible H x u) (e : E) {t : ℕ}
    (ht : Fintype.card V < t) :
    edgeIncr u e t = 0 := by
  simp only [edgeIncr, h.u_support e t ht, h.u_support e (t + 1) (by omega), sub_self, ite_self]

/-- For a normalized LP solution, `x_{e,<t} = 1 - u_{e,t}` for all `t ≥ 1`. -/
theorem prefixLt_edgeIncr {V E : Type*} [Fintype V] [DecidableEq V] {H : GMSSCInstance V E}
    {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : IsNormalizedLP H x u) (e : E) {t : ℕ} (ht : 1 ≤ t) :
    prefixLt (edgeIncr u e) t = 1 - u e t := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp [h.u_one e]
  | succ k hk ih =>
    rw [prefixLt_succ_of_pos _ hk, ih]
    simp only [edgeIncr, hk, ↓reduceIte]
    ring

/-- For a normalized LP solution, `∑_{t=1}^{|V|} x_{e,t} = 1`. -/
theorem sum_edgeIncr_eq_one {V E : Type*} [Fintype V] [DecidableEq V] {H : GMSSCInstance V E}
    {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : IsNormalizedLP H x u) (e : E) :
    ∑ t ∈ Finset.Icc 1 (Fintype.card V), edgeIncr u e t = 1 := by
  have h1 : ∑ t ∈ Finset.Icc 1 (Fintype.card V), edgeIncr u e t =
      prefixLt (edgeIncr u e) (Fintype.card V + 1) := by
    rw [← prefixLe_eq_prefixLt_succ, prefixLe]
  rw [h1, prefixLt_edgeIncr h e (Nat.succ_le_succ (Nat.zero_le _)),
    h.u_support e (Fintype.card V + 1) (Nat.lt_succ_self _), sub_zero]

/-- Summation by parts: `c_x(e) = ∑_{t=1}^{|V|} u_{e,t} = ∑_{t=1}^{|V|} t * x_{e,t}`
(Section 2.3 of `arXiv:2605.10031`). -/
theorem lpEdgeCost_eq_sum_mul_edgeIncr {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : LPFeasible H x u) (e : E) :
    lpEdgeCost (V := V) u e =
      ∑ t ∈ Finset.Icc 1 (Fintype.card V), (t : ℝ) * edgeIncr u e t := by
  have aux : ∀ n : ℕ,
      ∑ t ∈ Finset.Icc 1 n, (t : ℝ) * (u e t - u e (t + 1)) =
        (∑ t ∈ Finset.Icc 1 n, u e t) - (n : ℝ) * u e (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)),
        Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ih]
      push_cast
      ring
  have heq : ∑ t ∈ Finset.Icc 1 (Fintype.card V), (t : ℝ) * edgeIncr u e t =
      ∑ t ∈ Finset.Icc 1 (Fintype.card V), (t : ℝ) * (u e t - u e (t + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Finset.mem_Icc] at ht
    simp [edgeIncr, ht.1]
  rw [heq, aux, h.u_support e (Fintype.card V + 1) (Nat.lt_succ_self _), mul_zero, sub_zero]
  rfl

/-- Reformulated KC inequality for normalized LP solutions:
`∑_{v ∈ e \ S} x_{v,<t} ≥ (k_e - |S|) x_{e,<t}` for all `t ≥ 1` and `S ⊆ e` with `|S| < k_e`. -/
theorem kc_prefixLt {V E : Type*} [Fintype V] [DecidableEq V] {H : GMSSCInstance V E}
    {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : IsNormalizedLP H x u)
    (e : E) {t : ℕ} (ht : 1 ≤ t) {S : Finset V} (hS : S ⊆ H.edge e) (hcard : S.card < H.req e) :
    ((H.req e - S.card : ℕ) : ℝ) * prefixLt (edgeIncr u e) t ≤
      ∑ v ∈ H.edge e \ S, prefixLt (x v) t := by
  rw [prefixLt_edgeIncr h e ht]
  have hkc := h.kc e t ht S hS hcard
  linarith

/-- Non-strict prefix version of the KC inequality:
`∑_{v ∈ e \ S} x_{v,≤t} ≥ (k_e - |S|) x_{e,≤t}` for all `t`. -/
theorem kc_prefixLe {V E : Type*} [Fintype V] [DecidableEq V] {H : GMSSCInstance V E}
    {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : IsNormalizedLP H x u)
    (e : E) (t : ℕ) {S : Finset V} (hS : S ⊆ H.edge e) (hcard : S.card < H.req e) :
    ((H.req e - S.card : ℕ) : ℝ) * prefixLe (edgeIncr u e) t ≤
      ∑ v ∈ H.edge e \ S, prefixLe (x v) t := by
  simp only [prefixLe_eq_prefixLt_succ]
  exact kc_prefixLt h e (Nat.succ_le_succ (Nat.zero_le t)) hS hcard

/-- Canonical tight uncoveredness `ũ_{e,t}` associated with fractional vertex assignments `x`. -/
noncomputable def tightU {V E : Type*} [Fintype V] [DecidableEq V] (H : GMSSCInstance V E)
    (x : V → ℕ → ℝ) (e : E) (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ Fintype.card V then
    max (0 : ℝ) (((H.edge e).powerset.filter (fun S ↦ S.card < H.req e)).sup'
      ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          by rw [Finset.card_empty]; have := H.req_pos e; omega⟩⟩
      fun S ↦ 1 - (∑ v ∈ H.edge e \ S, prefixLt (x v) t) / ((H.req e - S.card : ℕ) : ℝ))
  else 0

/-- Given any feasible LP solution `(x, u)`, replacing `u` by `tightU H x` preserves feasibility,
normalizes `u`, and does not increase any edge cost. -/
theorem isNormalizedLP_tightU {V E : Type*} [Fintype V] [DecidableEq V] {H : GMSSCInstance V E}
    {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (h : LPFeasible H x u) :
    IsNormalizedLP H x (tightU H x) ∧ ∀ e t, tightU H x e t ≤ u e t := by
  have hempty : ∀ e, ∅ ∈ (H.edge e).powerset.filter (fun S ↦ S.card < H.req e) := fun e ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        by rw [Finset.card_empty]; have := H.req_pos e; omega⟩
  have hle : ∀ e t, tightU H x e t ≤ u e t := by
    intro e t
    simp only [tightU]
    split_ifs with ht
    · apply max_le (h.u_nonneg e t)
      refine Finset.sup'_le _ _ fun S hS ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hpos : (0 : ℝ) < ((H.req e - S.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hS.2
      have hkc := h.kc e t ht.1 S hS.1 hS.2
      have hdiv : 1 - u e t ≤
          (∑ v ∈ H.edge e \ S, prefixLt (x v) t) / ((H.req e - S.card : ℕ) : ℝ) :=
        (le_div_iff₀ hpos).mpr (by linarith)
      linarith
    · exact h.u_nonneg e t
  have hu_nonneg : ∀ e t, 0 ≤ tightU H x e t := by
    intro e t
    simp only [tightU]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hu_zero : ∀ e, tightU H x e 0 = 0 := by
    intro e; simp [tightU]
  have hu_supp : ∀ e t, Fintype.card V < t → tightU H x e t = 0 := by
    intro e t ht
    simp only [tightU, ite_eq_right_iff]
    intro ⟨_, hle⟩; omega
  have hkc' : ∀ e (t : ℕ), 1 ≤ t → ∀ S : Finset V, S ⊆ H.edge e → S.card < H.req e →
      ((H.req e - S.card : ℕ) : ℝ) * tightU H x e t + ∑ v ∈ H.edge e \ S, prefixLt (x v) t ≥
        ((H.req e - S.card : ℕ) : ℝ) := by
    intro e t ht S hS hcard
    by_cases htn : t ≤ Fintype.card V
    · have hpos : (0 : ℝ) < ((H.req e - S.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hcard
      have hmem : S ∈ (H.edge e).powerset.filter (fun S ↦ S.card < H.req e) := by
        simp [hS, hcard]
      have hge : 1 - (∑ v ∈ H.edge e \ S, prefixLt (x v) t) / ((H.req e - S.card : ℕ) : ℝ) ≤
          tightU H x e t := by
        simp only [tightU, ht, htn, and_self, ↓reduceIte]
        exact le_trans (Finset.le_sup' (f := fun S ↦
          1 - (∑ v ∈ H.edge e \ S, prefixLt (x v) t) / ((H.req e - S.card : ℕ) : ℝ)) hmem)
          (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hpos)
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul
      linarith
    · push Not at htn
      have := h.kc e t ht S hS hcard
      rw [h.u_support e t htn, mul_zero, zero_add] at this
      rw [hu_supp e t htn, mul_zero, zero_add]
      exact this
  have hu_one : ∀ e, tightU H x e 1 = 1 := by
    intro e
    have hcard_pos : 1 ≤ Fintype.card V := by
      have h1 := H.req_pos e
      have h2 := H.req_le_card e
      have h3 : (H.edge e).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    simp only [tightU, le_refl, hcard_pos, and_self, ↓reduceIte]
    have hsup : ((H.edge e).powerset.filter (fun S ↦ S.card < H.req e)).sup' ⟨∅, hempty e⟩
        (fun S ↦ 1 - (∑ v ∈ H.edge e \ S, prefixLt (x v) 1) / ((H.req e - S.card : ℕ) : ℝ)) =
        1 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun S _ ↦ by simp
      · have := Finset.le_sup' (f := fun S ↦
          1 - (∑ v ∈ H.edge e \ S, prefixLt (x v) 1) / ((H.req e - S.card : ℕ) : ℝ)) (hempty e)
        simpa using this
    rw [hsup]
    norm_num
  have hu_anti : ∀ e t, 1 ≤ t → tightU H x e (t + 1) ≤ tightU H x e t := by
    intro e t ht
    by_cases ht1 : t + 1 ≤ Fintype.card V
    · have htn : t ≤ Fintype.card V := by omega
      simp only [tightU, ht, htn, Nat.le_add_left 1 t, ht1, and_self, ↓reduceIte]
      apply max_le (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      refine Finset.sup'_le _ _ fun S hS ↦ ?_
      refine le_trans ?_ (Finset.le_sup' (f := fun S ↦
        1 - (∑ v ∈ H.edge e \ S, prefixLt (x v) t) / ((H.req e - S.card : ℕ) : ℝ)) hS)
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hpos : (0 : ℝ) < ((H.req e - S.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hS.2
      have hsum : ∑ v ∈ H.edge e \ S, prefixLt (x v) t ≤
          ∑ v ∈ H.edge e \ S, prefixLt (x v) (t + 1) :=
        Finset.sum_le_sum fun v _ ↦ prefixLt_mono (h.x_nonneg v) (Nat.le_succ t)
      have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hpos)
      linarith
    · push Not at ht1
      rw [hu_supp e (t + 1) ht1]
      exact hu_nonneg e t
  exact ⟨⟨⟨h.x_nonneg, hu_nonneg, h.x_zero, h.x_support, hu_zero, hu_supp, h.capacity, hkc'⟩,
    hu_one, hu_anti⟩, hle⟩

/-- Integral LP assignment `x^σ_{v,t} = 1[σ(v) = t]` induced by schedule `σ`. -/
def integralX {V : Type*} [Fintype V] (σ : Schedule V) (v : V) (t : ℕ) : ℝ :=
  if schedTime σ v = t then 1 else 0

/-- Integral LP uncoveredness `u^σ_{e,t} = 1[t ≤ Cov_σ(e)]` induced by schedule `σ`. -/
noncomputable def integralU {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (σ : Schedule V) (e : E) (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ H.coverTime σ e then 1 else 0

/-- Every integral schedule `σ` yields a normalized feasible LP solution whose edge costs equal
`Cov_σ(e)` and whose total LP cost equals `totalCoverTime H σ`. -/
theorem isNormalizedLP_integral {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : GMSSCInstance V E) (σ : Schedule V) :
    IsNormalizedLP H (integralX σ) (integralU H σ) ∧
      (∀ e, lpEdgeCost (V := V) (integralU H σ) e = (H.coverTime σ e : ℝ)) ∧
      lpTotalCost (V := V) (integralU H σ) = (H.totalCoverTime σ : ℝ) := by
  have hprefix : ∀ v t, prefixLt (integralX σ v) t = if schedTime σ v < t then 1 else 0 := by
    intro v t
    simp only [prefixLt, integralX]
    split_ifs with hlt
    · have hmem : schedTime σ v ∈ Finset.Ico 1 t :=
        Finset.mem_Ico.mpr ⟨schedTime_pos σ v, hlt⟩
      rw [Finset.sum_ite_eq _ (schedTime σ v)]
      exact ite_eq_left_iff.mpr fun nh ↦ absurd hmem nh
    · rw [Finset.sum_eq_zero]
      intro s hs
      simp only [Finset.mem_Ico] at hs
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hs.2) hlt
  have hx_nonneg : ∀ v t, 0 ≤ integralX σ v t := by
    intro v t; simp only [integralX]; split_ifs <;> norm_num
  have hu_nonneg : ∀ e t, 0 ≤ integralU H σ e t := by
    intro e t; simp only [integralU]; split_ifs <;> norm_num
  have hx_zero : ∀ v, integralX σ v 0 = 0 := by
    intro v
    simp only [integralX, ite_eq_right_iff]
    intro h
    have := schedTime_pos σ v
    omega
  have hx_supp : ∀ v t, Fintype.card V < t → integralX σ v t = 0 := by
    intro v t ht
    simp only [integralX, ite_eq_right_iff]
    intro h
    have := schedTime_le_card σ v
    omega
  have hu_zero : ∀ e, integralU H σ e 0 = 0 := by
    intro e; simp [integralU]
  have hu_supp : ∀ e t, Fintype.card V < t → integralU H σ e t = 0 := by
    intro e t ht
    simp only [integralU, ite_eq_right_iff]
    intro ⟨_, hle⟩
    have := H.coverTime_le_card σ e
    omega
  have hcap : ∀ t, ∑ v : V, integralX σ v t ≤ 1 := by
    intro t
    by_cases ht : 1 ≤ t ∧ t ≤ Fintype.card V
    · let i : Fin (Fintype.card V) := ⟨t - 1, by omega⟩
      have heq : ∀ v : V, integralX σ v t = if v = σ.symm i then 1 else 0 := by
        intro v
        simp only [integralX]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h
          apply σ.injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simp [schedTime] at h; simp [i]; omega)
        · intro h
          subst h
          simp [schedTime, i]; omega
      simp [heq]
    · have hzero : ∀ v : V, integralX σ v t = 0 := by
        intro v
        simp only [integralX, ite_eq_right_iff]
        intro h
        exfalso
        apply ht
        rw [← h]
        exact ⟨schedTime_pos σ v, schedTime_le_card σ v⟩
      simp [hzero]
  have hkc : ∀ e (t : ℕ), 1 ≤ t → ∀ S : Finset V, S ⊆ H.edge e → S.card < H.req e →
      ((H.req e - S.card : ℕ) : ℝ) * integralU H σ e t +
          ∑ v ∈ H.edge e \ S, prefixLt (integralX σ v) t ≥
        ((H.req e - S.card : ℕ) : ℝ) := by
    intro e t ht S hS hcard
    by_cases hcov : t ≤ H.coverTime σ e
    · simp only [integralU, ht, hcov, and_self, ↓reduceIte, mul_one]
      have hsum : 0 ≤ ∑ v ∈ H.edge e \ S, prefixLt (integralX σ v) t :=
        Finset.sum_nonneg fun v _ ↦ prefixLt_nonneg (hx_nonneg v) t
      linarith
    · push Not at hcov
      have hge : H.req e ≤ ((H.edge e).filter fun v ↦ schedTime σ v < t).card := by
        by_contra hlt
        push Not at hlt
        exact absurd ((H.le_coverTime_iff σ e ht).mpr hlt) (not_le_of_gt hcov)
      have hsum_eq : ∑ v ∈ H.edge e \ S, prefixLt (integralX σ v) t =
          (((H.edge e \ S).filter fun v ↦ schedTime σ v < t).card : ℝ) := by
        simp [hprefix]
      have hcard_le : H.req e - S.card ≤
          ((H.edge e \ S).filter fun v ↦ schedTime σ v < t).card := by
        have hsub : (H.edge e).filter (fun v ↦ schedTime σ v < t) ⊆
            ((H.edge e \ S).filter (fun v ↦ schedTime σ v < t)) ∪ S := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
          by_cases hvS : v ∈ S
          · exact Or.inr hvS
          · exact Or.inl ⟨⟨hv.1, hvS⟩, hv.2⟩
        have hcu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
      have hcast : ((H.req e - S.card : ℕ) : ℝ) ≤
          (((H.edge e \ S).filter fun v ↦ schedTime σ v < t).card : ℝ) := by
        exact_mod_cast hcard_le
      rw [hsum_eq]
      have hu0 : 0 ≤ ((H.req e - S.card : ℕ) : ℝ) * integralU H σ e t :=
        mul_nonneg (Nat.cast_nonneg _) (hu_nonneg e t)
      linarith
  have hu_one : ∀ e, integralU H σ e 1 = 1 := by
    intro e
    simp [integralU, H.one_le_coverTime σ e]
  have hu_anti : ∀ e t, 1 ≤ t → integralU H σ e (t + 1) ≤ integralU H σ e t := by
    intro e t ht
    simp only [integralU]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨ht, Nat.le_of_succ_le h1.2⟩
    · norm_num
    · exact le_rfl
  have hedge : ∀ e, lpEdgeCost (V := V) (integralU H σ) e = (H.coverTime σ e : ℝ) := by
    intro e
    simp only [lpEdgeCost, integralU]
    have hfilt : (Finset.Icc 1 (Fintype.card V)).filter (fun t ↦ 1 ≤ t ∧ t ≤ H.coverTime σ e) =
        Finset.Icc 1 (H.coverTime σ e) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hle := H.coverTime_le_card σ e
      omega
    rw [Finset.sum_boole, hfilt, Nat.card_Icc]
    have := H.one_le_coverTime σ e
    norm_cast
  refine ⟨⟨⟨hx_nonneg, hu_nonneg, hx_zero, hx_supp, hu_zero, hu_supp, hcap, hkc⟩,
    hu_one, hu_anti⟩, hedge, ?_⟩
  simp [lpTotalCost, GMSSCInstance.totalCoverTime, hedge]

/-- Existence of a normalized optimal solution to the KC linear program relaxation, with total LP
cost at most `H.optCoverTime`. -/
theorem exists_lpOptimal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : GMSSCInstance V E) :
    ∃ x u, IsNormalizedLP H x u ∧
      (∀ x' u', LPFeasible H x' u' → lpTotalCost (V := V) u ≤ lpTotalCost (V := V) u') ∧
      lpTotalCost (V := V) u ≤ (H.optCoverTime : ℝ) := by
  let n := Fintype.card V
  let embX : (V × Fin n → ℝ) → (V → ℕ → ℝ) :=
    fun p v t ↦ if h : 1 ≤ t ∧ t ≤ n then p (v, ⟨t - 1, by omega⟩) else 0
  let embU : (E × Fin n → ℝ) → (E → ℕ → ℝ) :=
    fun q e t ↦ if h : 1 ≤ t ∧ t ≤ n then q (e, ⟨t - 1, by omega⟩) else 0
  let S : Set ((V × Fin n → ℝ) × (E × Fin n → ℝ)) :=
    {pq | LPFeasible H (embX pq.1) (embU pq.2) ∧
      (∀ p, 0 ≤ pq.1 p ∧ pq.1 p ≤ 1) ∧ (∀ q, 0 ≤ pq.2 q ∧ pq.2 q ≤ 1)}
  have hS_sub : S ⊆ (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    intro pq hpq
    exact ⟨fun i _ ↦ hpq.2.1 i, fun j _ ↦ hpq.2.2 j⟩
  have hS_closed : IsClosed S := by
    have hclosed_x : IsClosed {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) |
        ∀ p, 0 ≤ pq.1 p ∧ pq.1 p ≤ 1} := by
      have : {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) | ∀ p, 0 ≤ pq.1 p ∧ pq.1 p ≤ 1} =
          ⋂ p, {pq | 0 ≤ pq.1 p} ∩ {pq | pq.1 p ≤ 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun p ↦
        (isClosed_le continuous_const ((continuous_apply p).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply p).comp continuous_fst) continuous_const)
    have hclosed_u : IsClosed {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) |
        ∀ q, 0 ≤ pq.2 q ∧ pq.2 q ≤ 1} := by
      have : {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) | ∀ q, 0 ≤ pq.2 q ∧ pq.2 q ≤ 1} =
          ⋂ q, {pq | 0 ≤ pq.2 q} ∩ {pq | pq.2 q ≤ 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun q ↦
        (isClosed_le continuous_const ((continuous_apply q).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply q).comp continuous_snd) continuous_const)
    have hcont_embX : ∀ v t, Continuous fun pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) ↦
        embX pq.1 v t := by
      intro v t
      simp only [embX]
      split_ifs
      · exact (continuous_apply _).comp continuous_fst
      · exact continuous_const
    have hcont_embU : ∀ e t, Continuous fun pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) ↦
        embU pq.2 e t := by
      intro e t
      simp only [embU]
      split_ifs
      · exact (continuous_apply _).comp continuous_snd
      · exact continuous_const
    have hsumV : ∀ (s : Finset V) (f : V → (V × Fin n → ℝ) × (E × Fin n → ℝ) → ℝ),
        (∀ v ∈ s, Continuous (f v)) → Continuous fun pq ↦ ∑ v ∈ s, f v pq := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        have : (fun pq ↦ ∑ v ∈ insert a s, f v pq) = fun pq ↦ f a pq + ∑ v ∈ s, f v pq := by
          ext pq; exact Finset.sum_insert ha
        rw [this]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))
    have hsumN : ∀ (s : Finset ℕ) (f : ℕ → (V × Fin n → ℝ) × (E × Fin n → ℝ) → ℝ),
        (∀ k ∈ s, Continuous (f k)) → Continuous fun pq ↦ ∑ k ∈ s, f k pq := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        have : (fun pq ↦ ∑ k ∈ insert a s, f k pq) = fun pq ↦ f a pq + ∑ k ∈ s, f k pq := by
          ext pq; exact Finset.sum_insert ha
        rw [this]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    have hclosed_cap : IsClosed {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) |
        ∀ t, ∑ v : V, embX pq.1 v t ≤ 1} := by
      have : {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) | ∀ t, ∑ v : V, embX pq.1 v t ≤ 1} =
          ⋂ t, {pq | ∑ v : V, embX pq.1 v t ≤ 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun t ↦
        isClosed_le (hsumV Finset.univ (fun v pq ↦ embX pq.1 v t) fun v _ ↦ hcont_embX v t)
          continuous_const
    have hclosed_kc : IsClosed {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) |
        ∀ e (t : ℕ), 1 ≤ t → ∀ A : Finset V, A ⊆ H.edge e → A.card < H.req e →
          ((H.req e - A.card : ℕ) : ℝ) ≤
            ((H.req e - A.card : ℕ) : ℝ) * embU pq.2 e t +
              ∑ v ∈ H.edge e \ A, prefixLt (embX pq.1 v) t} := by
      have hrewrite : {pq : (V × Fin n → ℝ) × (E × Fin n → ℝ) |
          ∀ e (t : ℕ), 1 ≤ t → ∀ A : Finset V, A ⊆ H.edge e → A.card < H.req e →
            ((H.req e - A.card : ℕ) : ℝ) ≤
              ((H.req e - A.card : ℕ) : ℝ) * embU pq.2 e t +
                ∑ v ∈ H.edge e \ A, prefixLt (embX pq.1 v) t} =
          ⋂ e, ⋂ t, ⋂ (_ : 1 ≤ t), ⋂ A, ⋂ (_ : A ⊆ H.edge e), ⋂ (_ : A.card < H.req e),
            {pq | ((H.req e - A.card : ℕ) : ℝ) ≤
              ((H.req e - A.card : ℕ) : ℝ) * embU pq.2 e t +
                ∑ v ∈ H.edge e \ A, prefixLt (embX pq.1 v) t} := by
        ext pq; simp
      rw [hrewrite]
      refine isClosed_iInter fun e ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
      refine isClosed_le continuous_const ?_
      refine (continuous_const.mul (hcont_embU e t)).add ?_
      exact hsumV (H.edge e \ A) (fun v pq ↦ prefixLt (embX pq.1 v) t) fun v _ ↦
        hsumN (Finset.Ico 1 t) (fun s pq ↦ embX pq.1 v s) fun s _ ↦ hcont_embX v s
    have hS_eq : S = {pq | ∀ p, 0 ≤ pq.1 p ∧ pq.1 p ≤ 1} ∩
        {pq | ∀ q, 0 ≤ pq.2 q ∧ pq.2 q ≤ 1} ∩
        {pq | ∀ t, ∑ v : V, embX pq.1 v t ≤ 1} ∩
        {pq | ∀ e (t : ℕ), 1 ≤ t → ∀ A : Finset V, A ⊆ H.edge e → A.card < H.req e →
          ((H.req e - A.card : ℕ) : ℝ) ≤
            ((H.req e - A.card : ℕ) : ℝ) * embU pq.2 e t +
              ∑ v ∈ H.edge e \ A, prefixLt (embX pq.1 v) t} := by
      ext pq
      constructor
      · intro ⟨hfeas, h1, h2⟩
        exact ⟨⟨⟨h1, h2⟩, hfeas.capacity⟩, fun e t ht A hA hc ↦ hfeas.kc e t ht A hA hc⟩
      · intro ⟨⟨⟨h1, h2⟩, hcap⟩, hkc⟩
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hcap, fun e t ht A hA hc ↦ hkc e t ht A hA hc⟩, h1, h2⟩
        · intro v t; simp only [embX]; split_ifs
          · exact (h1 _).1
          · exact le_rfl
        · intro e t; simp only [embU]; split_ifs
          · exact (h2 _).1
          · exact le_rfl
        · intro v; simp [embX]
        · intro v t ht
          simp only [embX]
          exact dite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt ht)
        · intro e; simp [embU]
        · intro e t ht
          simp only [embU]
          exact dite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt ht)
    rw [hS_eq]
    exact ((hclosed_x.inter hclosed_u).inter hclosed_cap).inter hclosed_kc
  have hS_compact : IsCompact S :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset hS_closed hS_sub
  obtain ⟨σ₀, hσ₀⟩ := H.exists_optSchedule
  have hint := isNormalizedLP_integral H σ₀
  have hS_ne : S.Nonempty := by
    let p₀ : V × Fin n → ℝ := fun vi ↦ integralX σ₀ vi.1 (vi.2.1 + 1)
    let q₀ : E × Fin n → ℝ := fun ei ↦ integralU H σ₀ ei.1 (ei.2.1 + 1)
    have hXeq : embX p₀ = integralX σ₀ := by
      ext v t
      simp only [embX, p₀]
      split_ifs with ht
      · congr 1; omega
      · by_cases ht0 : t = 0
        · subst ht0; exact (hint.1.x_zero v).symm
        · exact (hint.1.x_support v t (by omega)).symm
    have hUeq : embU q₀ = integralU H σ₀ := by
      ext e t
      simp only [embU, q₀]
      split_ifs with ht
      · congr 1; omega
      · by_cases ht0 : t = 0
        · subst ht0; exact (hint.1.u_zero e).symm
        · exact (hint.1.u_support e t (by omega)).symm
    refine ⟨(p₀, q₀), ?_, ?_, ?_⟩
    · rw [hXeq, hUeq]; exact hint.1.toLPFeasible
    · intro vi; simp only [p₀, integralX]; split_ifs <;> norm_num
    · intro ei; simp only [q₀, integralU]; split_ifs <;> norm_num
  let obj : (V × Fin n → ℝ) × (E × Fin n → ℝ) → ℝ := fun pq ↦ ∑ q : E × Fin n, pq.2 q
  have hcont_obj : Continuous obj := by fun_prop
  obtain ⟨pq, hpq_mem, hpq_min⟩ := hS_compact.exists_isMinOn hS_ne hcont_obj.continuousOn
  have hobj_eq : ∀ q : E × Fin n → ℝ,
      lpTotalCost (V := V) (embU q) = ∑ ei : E × Fin n, q ei := by
    intro q
    simp only [lpTotalCost, lpEdgeCost, embU]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    refine (Finset.sum_bij (fun (i : Fin n) _ ↦ (i.1 + 1 : ℕ)) ?_ ?_ ?_ ?_).symm
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, i.2⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, i.2⟩
      simp [hi]
  have hnorm := isNormalizedLP_tightU hpq_mem.1
  have hmin_all : ∀ x' u', LPFeasible H x' u' →
      lpTotalCost (V := V) (tightU H (embX pq.1)) ≤ lpTotalCost (V := V) u' := by
    intro x' u' h'
    have hnorm' := isNormalizedLP_tightU h'
    let p' : V × Fin n → ℝ := fun vi ↦ x' vi.1 (vi.2.1 + 1)
    let q' : E × Fin n → ℝ := fun ei ↦ tightU H x' ei.1 (ei.2.1 + 1)
    have hX' : embX p' = x' := by
      ext v t; simp only [embX, p']
      split_ifs with ht
      · congr 1; omega
      · by_cases ht0 : t = 0
        · subst ht0; exact (h'.x_zero v).symm
        · exact (h'.x_support v t (by omega)).symm
    have hU' : embU q' = tightU H x' := by
      ext e t; simp only [embU, q']
      split_ifs with ht
      · congr 1; omega
      · by_cases ht0 : t = 0
        · subst ht0; exact (hnorm'.1.u_zero e).symm
        · exact (hnorm'.1.u_support e t (by omega)).symm
    have hpq'_mem : (p', q') ∈ S := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hX', hU']; exact hnorm'.1.toLPFeasible
      · intro vi
        refine ⟨h'.x_nonneg _ _, ?_⟩
        have hcap := h'.capacity (vi.2.1 + 1)
        exact le_trans
          (Finset.single_le_sum (fun v _ ↦ h'.x_nonneg v _) (Finset.mem_univ vi.1)) hcap
      · intro ei
        refine ⟨hnorm'.1.u_nonneg _ _, ?_⟩
        have hanti : ∀ k, 1 ≤ k → tightU H x' ei.1 k ≤ 1 := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => rw [hnorm'.1.u_one]
          | succ m hm ihm => exact le_trans (hnorm'.1.u_antitone ei.1 m hm) ihm
        exact hanti (ei.2.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
    have h1 : lpTotalCost (V := V) (tightU H (embX pq.1)) ≤ lpTotalCost (V := V) (embU pq.2) :=
      Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun t _ ↦ hnorm.2 e t
    have h2 : lpTotalCost (V := V) (embU pq.2) ≤ lpTotalCost (V := V) (embU q') := by
      rw [hobj_eq pq.2, hobj_eq q']
      exact hpq_min hpq'_mem
    have h3 : lpTotalCost (V := V) (tightU H x') ≤ lpTotalCost (V := V) u' :=
      Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun t _ ↦ hnorm'.2 e t
    rw [hU'] at h2
    exact le_trans (le_trans h1 h2) h3
  refine ⟨embX pq.1, tightU H (embX pq.1), hnorm.1, hmin_all, ?_⟩
  have := hmin_all (integralX σ₀) (integralU H σ₀) hint.1.toLPFeasible
  rw [hint.2.2, hσ₀] at this
  exact this

/-! ### Kernels and Kernel-Transformed Fractional Schedules -/

/-- Application of a causal kernel `K` to a 1-based sequence `f`:
`(K f)_t = ∑_{s=1}^t K(t, s) f_s` for `t ≥ 1` (`0` for `t = 0`). -/
@[expose]
def kernelApply (K : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  if 1 ≤ t then ∑ s ∈ Finset.Icc 1 t, K t s * f s else 0

/-- `(K f)_0 = 0`. -/
theorem kernelApply_zero (K : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    kernelApply K f 0 = 0 := by
  simp [kernelApply]

/-- For `t ≥ 1`, `(K f)_t = ∑_{s=1}^t K(t, s) f_s`. -/
theorem kernelApply_of_pos {K : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    kernelApply K f t = ∑ s ∈ Finset.Icc 1 t, K t s * f s := by
  simp [kernelApply, ht]

/-- The GMSSC kernel `K(t, t') = (β / t) · 1[1 ≤ t' ≤ t]` (Section 2.3, equation `(6)`). -/
@[expose]
noncomputable def gmsscKernel (β : ℝ) (t s : ℕ) : ℝ :=
  if 1 ≤ s ∧ s ≤ t then β / (t : ℝ) else 0

/-- Nonnegativity of `gmsscKernel β t s` for `β ≥ 0`. -/
theorem gmsscKernel_nonneg {β : ℝ} (hβ : 0 ≤ β) (t s : ℕ) :
    0 ≤ gmsscKernel β t s := by
  simp only [gmsscKernel]
  split_ifs
  · positivity
  · exact le_rfl

/-- Explicit value `gmsscKernel β t s = β / t` on the causal triangle `1 ≤ s ≤ t`. -/
theorem gmsscKernel_of_mem {β : ℝ} {t s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    gmsscKernel β t s = β / (t : ℝ) := by
  simp [gmsscKernel, hs1, hst]

/-- The MLSC kernel `K(t, t') = (α · t' / (t(t+1))) · 1[1 ≤ t' ≤ t]` (Section 3). -/
@[expose]
noncomputable def mlscKernel (α : ℝ) (t s : ℕ) : ℝ :=
  if 1 ≤ s ∧ s ≤ t then α * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) else 0

/-- Nonnegativity of `mlscKernel α t s` for `α ≥ 0`. -/
theorem mlscKernel_nonneg {α : ℝ} (hα : 0 ≤ α) (t s : ℕ) :
    0 ≤ mlscKernel α t s := by
  simp only [mlscKernel]
  split_ifs
  · positivity
  · exact le_rfl

/-- Explicit value `mlscKernel α t s = α s / (t (t + 1))` on the causal triangle `1 ≤ s ≤ t`. -/
theorem mlscKernel_of_mem {α : ℝ} {t s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    mlscKernel α t s = α * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  simp [mlscKernel, hs1, hst]

/-- Applying a nonnegative kernel to a nonnegative sequence yields a nonnegative sequence. -/
theorem kernelApply_nonneg {K : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (hK : ∀ t s, 0 ≤ K t s) (hf : ∀ s, 0 ≤ f s) (t : ℕ) :
    0 ≤ kernelApply K f t := by
  simp only [kernelApply]
  split_ifs
  · exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hK t s) (hf s)
  · exact le_rfl

/-- Vertex kernel transform `z_{v,t} = (K x_v)_t`. -/
@[expose]
def zV {V : Type*} (K : ℕ → ℕ → ℝ) (x : V → ℕ → ℝ) (v : V) (t : ℕ) : ℝ :=
  kernelApply K (x v) t

/-- Kernel-application formula for `zV K x v t`. -/
theorem zV_eq_kernelApply {V : Type*} (K : ℕ → ℕ → ℝ) (x : V → ℕ → ℝ) (v : V) (t : ℕ) :
    zV K x v t = kernelApply K (x v) t := rfl

/-- Edge kernel transform `z_{e,t} = (K x_e)_t`. -/
@[expose]
def zE {E : Type*} (K : ℕ → ℕ → ℝ) (u : E → ℕ → ℝ) (e : E) (t : ℕ) : ℝ :=
  kernelApply K (edgeIncr u e) t

/-- Kernel-application formula for `zE K u e t`. -/
theorem zE_eq_kernelApply {E : Type*} (K : ℕ → ℕ → ℝ) (u : E → ℕ → ℝ) (e : E) (t : ℕ) :
    zE K u e t = kernelApply K (edgeIncr u e) t := rfl

/-- The earliest 1-based time `t_e` at which `z_{e,≤t_e} ≥ 1` (defaulting to `0` if none). -/
noncomputable def thresholdTime {E : Type*} (K : ℕ → ℕ → ℝ) (u : E → ℕ → ℝ) (e : E) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ prefixLe (zE K u e) t then Nat.find h else 0

/-- `t_e ≥ 1` whenever `z_{e,≤t}` eventually reaches `1`. -/
theorem one_le_thresholdTime {E : Type*} {K : ℕ → ℕ → ℝ} {u : E → ℕ → ℝ} {e : E}
    (h : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ prefixLe (zE K u e) t) :
    1 ≤ thresholdTime K u e := by
  classical
  simp only [thresholdTime]
  split_ifs
  exact (Nat.find_spec h).1

/-- `z_{e,≤t_e} ≥ 1` whenever `z_{e,≤t}` eventually reaches `1`. -/
theorem one_le_prefixLe_thresholdTime {E : Type*} {K : ℕ → ℕ → ℝ} {u : E → ℕ → ℝ} {e : E}
    (h : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ prefixLe (zE K u e) t) :
    1 ≤ prefixLe (zE K u e) (thresholdTime K u e) := by
  classical
  simp only [thresholdTime]
  split_ifs
  exact (Nat.find_spec h).2

/-- Minimality of `t_e`: any `t ≥ 1` with `z_{e,≤t} ≥ 1` satisfies `t_e ≤ t`. -/
theorem thresholdTime_le {E : Type*} {K : ℕ → ℕ → ℝ} {u : E → ℕ → ℝ} {e : E}
    {t : ℕ} (ht : 1 ≤ t) (hz : 1 ≤ prefixLe (zE K u e) t) :
    thresholdTime K u e ≤ t := by
  classical
  simp only [thresholdTime]
  split_ifs with h'
  · exact Nat.find_min' h' ⟨ht, hz⟩
  · exact absurd ⟨t, ht, hz⟩ h'

end Papers.arxiv_2605_10031
