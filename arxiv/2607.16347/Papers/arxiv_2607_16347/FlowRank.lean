module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Matthew Menezes, C. Gregory Plaxton,
   "Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
   Implementation", arXiv:2607.16347 (v1), https://arxiv.org/abs/2607.16347. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16347.GreedyScan
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.Combinatorics.Network.AugmentingPath
public import TauCeti.Combinatorics.Network.ShortestAugmentation
public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.Combinatorial.Greedy

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flow-Network Polymatroid Rank, Threshold Cuts, and Fractional Greedy Optimization

This module formalizes Section 6.1 (`\label{sec:flow}`, including Figure 1
`\label{fig:flow-threshold}`) and Section 6.3 (`Fractional Optimization`)
of Dean Matthew Menezes and C. Gregory Plaxton, *"Moore's Greedy Algorithm for Minimizing the
Number of Late Jobs: Structure and Implementation"* (`arXiv:2607.16347v1`), under standard Lean
axioms:

* **Deadline grid and genuine `TauCeti.Flow` network**: `DeadlineGrid`, `exists_deadlineGrid`,
  `DeadlineGrid.delta`, `DeadlineGrid.jobIdx`, `FlowVertex`, `FlowHom`, `flowCap`, and
  `flowRank`.
* **Threshold-cut formula and Figure 1**: `thresholdCutVal`, `thresholdCutSet`,
  `thresholdCutFormula` (Theorem 2), and `figureOne_threshold_cut`
  (Figure 1).
* **Feasibility and polymatroid rank consequences**: `isFeasible_iff_flowRank_eq_work` and
  `isFeasible_insert_iff_flowRank_sub` (Corollary 3), `flowRankSub`,
  `isPolymatroidFn_flowRank`, and `flowRank_nat_of_integral` (Theorem 4),
  `flowRank_diminishing_marginal`, `not_isFeasible_insert_of_not_isFeasible_subset`, and
  `flowRank_eq_rank_of_unit_proc` (Corollary 5).
* **Fractional optimization over the scheduling polymatroid**: `polymatroid_greedy_optimal` and
  `polymatroid_greedy_integral` (Corollary 7).

## Main declarations

* `DeadlineGrid`, `exists_deadlineGrid`, `DeadlineGrid.delta`, `DeadlineGrid.jobIdx`.
* `FlowVertex`, `FlowHom`, `flowCap`, `flowRank`, `flowRank_eq_val_of_isMaximum`,
  `val_le_flowRank`.
* `thresholdCutVal`, `thresholdCutSet`, `thresholdCutFormula`, `figureOne_threshold_cut`.
* `isFeasible_iff_flowRank_eq_work`, `isFeasible_insert_iff_flowRank_sub`.
* `flowRankSub`, `isPolymatroidFn_flowRank`, `flowRank_nat_of_integral`.
* `flowRank_diminishing_marginal`, `not_isFeasible_insert_of_not_isFeasible_subset`,
  `flowRank_eq_rank_of_unit_proc`.
* `polymatroid_greedy_optimal`, `polymatroid_greedy_integral`.

## Source correspondence

In `main.tex` (`arXiv:2607.16347v1`, Section 6):

* Flow network `\mathcal{N}(X)` (`main.tex:1105–1126`): `DeadlineGrid`, `exists_deadlineGrid`,
  `DeadlineGrid.delta`, `DeadlineGrid.jobIdx`, `FlowVertex`, `FlowHom`, `flowCap`, `flowRank`.
* Theorem 2 (`\label{thm:threshold-cut}`, `main.tex:1130–1160`): `thresholdCutVal`,
  `thresholdCutSet`, `thresholdCutFormula`.
* Figure 1 (`\label{fig:flow-threshold}`, `main.tex:1164–1208`): `figureOne_threshold_cut`.
* Corollary 3 (`\label{cor:full-marginal}`, `main.tex:1210–1230`):
  `isFeasible_iff_flowRank_eq_work`, `isFeasible_insert_iff_flowRank_sub`.
* Theorem 4 (`\label{thm:polymatroid}`, `main.tex:1232–1253`): `flowRankSub`,
  `isPolymatroidFn_flowRank`, `flowRank_nat_of_integral`.
* Corollary 5 (`\label{cor:diminishing}`, `main.tex:1255–1277`): `flowRank_diminishing_marginal`,
  `not_isFeasible_insert_of_not_isFeasible_subset`, `flowRank_eq_rank_of_unit_proc`.
* Section 6.3 (`\label{cor:poly-greedy}`, `main.tex:1440–1477`): `polymatroid_greedy_optimal`,
  `polymatroid_greedy_integral`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_16347

/-! ### 1. Deadline Grid and Flow Network `\mathcal{N}(X)` -/

/-- Sorted distinct deadlines `0 = d_0 < d_1 < \dots < d_m` of a finite job collection `S`. -/
@[ext]
structure DeadlineGrid (S : Finset Job) (m : ℕ) where
  /-- Grid points `d_0, d_1, \dots, d_m`. -/
  d : Fin (m + 1) → ℝ
  /-- Initial grid point `d_0 = 0`. -/
  d_zero : d 0 = 0
  /-- Strict monotonicity `d_0 < d_1 < \dots < d_m`. -/
  strictMono : StrictMono d
  /-- Every job in `S` has its deadline at some positive grid index `1 \le k \le m`. -/
  mem_range : ∀ α ∈ S, ∃ k : Fin (m + 1), 0 < k.val ∧ α.d = d k
  /-- Every positive grid index `1 \le k \le m` is the deadline of some job in `S`. -/
  surj : ∀ k : Fin (m + 1), 0 < k.val → ∃ α ∈ S, α.d = d k

/-- Every finite collection of jobs `S` admits a deadline grid `0 = d_0 < d_1 < \dots < d_m`. -/
theorem exists_deadlineGrid (S : Finset Job) : ∃ m : ℕ, Nonempty (DeadlineGrid S m) := by
  let D : Finset ℝ := S.image Job.d
  let m : ℕ := D.card
  let e : Fin m ≃o D := D.orderIsoOfFin rfl
  let d : Fin (m + 1) → ℝ := Fin.cases 0 (fun k : Fin m ↦ (e k).1)
  have hd_pos : ∀ k : Fin m, 0 < (e k).1 := by
    intro k
    obtain ⟨α, _, hαd⟩ := Finset.mem_image.mp (e k).2
    exact hαd ▸ α.hd
  refine ⟨m, ⟨{
    d := d
    d_zero := rfl
    strictMono := ?_
    mem_range := ?_
    surj := ?_
  }⟩⟩
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun k₁ ↦ ?_) i
    · refine Fin.cases ?_ (fun k₂ _ ↦ hd_pos k₂) j
      intro hij
      exact absurd hij (lt_irrefl 0)
    · refine Fin.cases ?_ (fun k₂ hij ↦ ?_) j
      · intro hij
        exact absurd hij (Nat.not_lt_zero _)
      · exact e.strictMono (Fin.succ_lt_succ_iff.mp hij)
  · intro α hα
    have hmem : α.d ∈ D := Finset.mem_image_of_mem Job.d hα
    let k : Fin m := e.symm ⟨α.d, hmem⟩
    refine ⟨k.succ, Nat.succ_pos k.val, ?_⟩
    have heq : (e k).1 = α.d := congrArg Subtype.val (e.apply_symm_apply ⟨α.d, hmem⟩)
    exact heq.symm
  · intro k hk
    have hne : k ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt hk)
    let j : Fin m := k.pred hne
    obtain ⟨α, hαS, hαd⟩ := Finset.mem_image.mp (e j).2
    refine ⟨α, hαS, ?_⟩
    have hk_eq : k = j.succ := (Fin.succ_pred k hne).symm
    rw [hk_eq]
    exact hαd

namespace DeadlineGrid

/-- Length `\Delta_k = d_k - d_{k-1}` of the `k`-th deadline interval (`1 \le k \le m`). -/
@[expose] def delta {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (k : Fin m) : ℝ :=
  g.d k.succ - g.d k.castSucc

/-- Definitional formula for `DeadlineGrid.delta`. -/
theorem delta_def {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (k : Fin m) :
    g.delta k = g.d k.succ - g.d k.castSucc := rfl

/-- Every interval length `\Delta_k` is strictly positive. -/
theorem delta_pos {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (k : Fin m) :
    0 < g.delta k :=
  sub_pos.mpr (g.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k.val)))

/-- Sum of interval lengths `\sum_{k < l} \Delta_k` equals `d_l`. -/
theorem sum_delta {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (l : Fin (m + 1)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < l.val), g.delta k = g.d l := by
  induction l using Fin.induction with
  | zero =>
    simp [g.d_zero]
  | succ i ih =>
    simp only [Fin.val_castSucc] at ih
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ k.val < i.succ.val) =
        insert i (Finset.univ.filter (fun k : Fin m ↦ k.val < i.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
      tauto
    have hnot : i ∉ Finset.univ.filter (fun k : Fin m ↦ k.val < i.val) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, ih, delta_def, sub_add_cancel]

/-- Deadline index `j(\alpha)` (`0`-indexed in `Fin m`) with `\alpha.d = d_{j(\alpha)+1}`. -/
noncomputable def jobIdx {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (α : ↥S) : Fin m :=
  let h := g.mem_range α.1 α.2
  (Classical.choose h).pred (Fin.ne_of_val_ne (Nat.ne_of_gt (Classical.choose_spec h).1))

/-- The grid deadline at `(g.jobIdx \alpha).succ` equals `\alpha.d`. -/
@[simp] theorem d_jobIdx_succ {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (α : ↥S) :
    g.d (g.jobIdx α).succ = α.1.d := by
  dsimp [jobIdx]
  rw [Fin.succ_pred]
  exact (Classical.choose_spec (g.mem_range α.1 α.2)).2.symm

/-- `\alpha.d \le d_l` holds if and only if `(g.jobIdx \alpha).val < l.val`. -/
theorem le_iff_jobIdx_lt {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (α : ↥S)
    (l : Fin (m + 1)) :
    α.1.d ≤ g.d l ↔ (g.jobIdx α).val < l.val := by
  rw [← g.d_jobIdx_succ α, g.strictMono.le_iff_le, Fin.le_iff_val_le_val, Fin.val_succ,
    Nat.succ_le_iff]

/-- `d_l < \alpha.d` holds if and only if `l.val \le (g.jobIdx \alpha).val`. -/
theorem lt_iff_le_jobIdx {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (α : ↥S)
    (l : Fin (m + 1)) :
    g.d l < α.1.d ↔ l.val ≤ (g.jobIdx α).val := by
  rw [← not_le, g.le_iff_jobIdx_lt, not_lt]

end DeadlineGrid

/-- Vertex type of the flow network `\mathcal{N}(X)` over job collection `S` with `m` intervals. -/
inductive FlowVertex (S : Finset Job) (m : ℕ) where
  | source : FlowVertex S m
  | sink : FlowVertex S m
  | job (α : ↥S) : FlowVertex S m
  | interval (k : Fin m) : FlowVertex S m

/-- Classical decidable equality on `FlowVertex S m`. -/
noncomputable instance instDecidableEqFlowVertex (S : Finset Job) (m : ℕ) :
    DecidableEq (FlowVertex S m) :=
  Classical.decEq _

/-- Finite enumeration of `FlowVertex S m`. -/
noncomputable instance instFintypeFlowVertex (S : Finset Job) (m : ℕ) :
    Fintype (FlowVertex S m) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ ↥S ⊕ Fin m)
    { toFun := fun
        | Sum.inl () => .source
        | Sum.inr (Sum.inl ()) => .sink
        | Sum.inr (Sum.inr (Sum.inl α)) => .job α
        | Sum.inr (Sum.inr (Sum.inr k)) => .interval k
      invFun := fun
        | .source => Sum.inl ()
        | .sink => Sum.inr (Sum.inl ())
        | .job α => Sum.inr (Sum.inr (Sum.inl α))
        | .interval k => Sum.inr (Sum.inr (Sum.inr k))
      left_inv := fun x ↦ by rcases x with _ | _ | _ | _ <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Directed quiver of `\mathcal{N}(X)` for deadline grid `g : DeadlineGrid S m`. -/
inductive FlowHom {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) :
    FlowVertex S m → FlowVertex S m → Type where
  | srcToJob (α : ↥S) : FlowHom g .source (.job α)
  | jobToInt (α : ↥S) : FlowHom g (.job α) (.interval (g.jobIdx α))
  | intPrev (k : Fin (m - 1)) :
      FlowHom g (.interval ⟨k.val + 1, by omega⟩) (.interval ⟨k.val, by omega⟩)
  | intToSink (k : Fin m) : FlowHom g (.interval k) .sink

private noncomputable def flowHomOption {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) :
    (v w : FlowVertex S m) → Option (FlowHom g v w)
  | .source, .job α => some (.srcToJob α)
  | .job α, .interval k =>
    if h : g.jobIdx α = k then some (h ▸ .jobToInt α) else none
  | .interval k₁, .interval k₂ =>
    if h : k₁.val = k₂.val + 1 then
      let k : Fin (m - 1) := ⟨k₂.val, by omega⟩
      have hk1 : (⟨k.val + 1, by omega⟩ : Fin m) = k₁ := Fin.ext h.symm
      have hk2 : (⟨k.val, by omega⟩ : Fin m) = k₂ := Fin.ext rfl
      some (hk1 ▸ hk2 ▸ (FlowHom.intPrev k : FlowHom g (.interval ⟨k.val + 1, by omega⟩)
        (.interval ⟨k.val, by omega⟩)))
    else none
  | .interval k, .sink => some (.intToSink k)
  | _, _ => none

private theorem flowHomOption_eq_some {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {v w : FlowVertex S m} (e : FlowHom g v w) :
    flowHomOption g v w = some e := by
  cases e with
  | srcToJob α => rfl
  | jobToInt α =>
    dsimp [flowHomOption]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  | intPrev k =>
    dsimp [flowHomOption]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  | intToSink k => rfl

/-- At most one arrow connects any ordered pair of vertices in `FlowHom g`. -/
instance instSubsingletonFlowHom {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (v w : FlowVertex S m) : Subsingleton (FlowHom g v w) where
  allEq a b :=
    Option.some.inj ((flowHomOption_eq_some g a).symm.trans (flowHomOption_eq_some g b))

/-- Finite enumeration of arrows `FlowHom g v w`. -/
noncomputable instance instFintypeFlowHom {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (v w : FlowVertex S m) : Fintype (FlowHom g v w) := by
  classical
  have : Finite (FlowHom g v w) := Finite.of_subsingleton
  exact Fintype.ofFinite _

/-- Arc capacities of `\mathcal{N}(X)` inside `\mathcal{N}(S)` with large link bound `C`. -/
noncomputable def flowCap {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (X : Finset Job)
    (C : ℝ) : TauCeti.Assignment (FlowHom g) ℝ
  | _, _, .srcToJob α => if α.1 ∈ X then α.1.p else 0
  | _, _, .jobToInt _ => C
  | _, _, .intPrev _ => C
  | _, _, .intToSink k => g.delta k

/-- Nonnegativity of `flowCap g X C` whenever `0 \le C`. -/
theorem flowCap_nonneg {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (X : Finset Job)
    {C : ℝ} (hC : 0 ≤ C) : 0 ≤ flowCap g X C := by
  intro v w e
  cases e with
  | srcToJob α =>
    dsimp [flowCap]
    split_ifs
    · exact α.1.hp.le
    · exact le_rfl
  | jobToInt _ => exact hC
  | intPrev _ => exact hC
  | intToSink k => exact (g.delta_pos k).le

/-- Maximum `s`–`t` flow value `r(X)` in `\mathcal{N}(X)` (returning `0` when `C < 0`). -/
noncomputable def flowRank {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (X : Finset Job)
    (C : ℝ) : ℝ :=
  if hC : 0 ≤ C then
    (Classical.choose
      (TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink) (flowCap_nonneg g X hC))).val
  else 0

/-- Any maximum flow in `\mathcal{N}(X)` has value equal to `flowRank g X C`. -/
theorem flowRank_eq_val_of_isMaximum {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (X : Finset Job) {C : ℝ} (hC : 0 ≤ C) {f : TauCeti.Flow (flowCap g X C) .source .sink}
    (hf : f.IsMaximum) : flowRank g X C = f.val := by
  rw [flowRank]
  split_ifs
  have hmax := Classical.choose_spec
    (TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink) (flowCap_nonneg g X hC))
  exact le_antisymm (TauCeti.Flow.isMaximum_iff.mp hf _) (TauCeti.Flow.isMaximum_iff.mp hmax f)

/-- Every feasible flow in `\mathcal{N}(X)` has value at most `flowRank g X C`. -/
theorem val_le_flowRank {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (X : Finset Job) {C : ℝ} (hC : 0 ≤ C) (f : TauCeti.Flow (flowCap g X C) .source .sink) :
    f.val ≤ flowRank g X C := by
  rw [flowRank]
  split_ifs
  exact TauCeti.Flow.isMaximum_iff.mp (Classical.choose_spec
    (TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink) (flowCap_nonneg g X hC))) f

/-- `flowRank g X C` is always nonnegative. -/
theorem flowRank_nonneg {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (X : Finset Job)
    (C : ℝ) : 0 ≤ flowRank g X C := by
  by_cases hC : 0 ≤ C
  · exact (TauCeti.Flow.zero (flowCap_nonneg g X hC)).val_nonneg.trans
      (val_le_flowRank g X hC _)
  · rw [flowRank]
    split_ifs
    exact le_rfl

/-! ### 2. Threshold-Cut Formula (Theorem 2) and Figure 1 -/

/-- Threshold cut capacity `d_l + \sum_{\alpha \in X : \alpha.d > d_l} \alpha.p` at index `l`. -/
@[expose] noncomputable def thresholdCutVal {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (X : Finset Job) (l : Fin (m + 1)) : ℝ :=
  g.d l + ∑ α ∈ X.filter (fun α ↦ g.d l < α.d), α.p

/-- Definitional formula for `thresholdCutVal`. -/
theorem thresholdCutVal_def {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (X : Finset Job) (l : Fin (m + 1)) :
    thresholdCutVal g X l = g.d l + ∑ α ∈ X.filter (fun α ↦ g.d l < α.d), α.p := rfl

/-- Source-side vertex set `S_l` of the threshold cut at `d_l`. -/
noncomputable def thresholdCutSet {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (l : Fin (m + 1)) : Finset (FlowVertex S m) :=
  insert .source
    (((Finset.univ.filter (fun α : ↥S ↦ α.1.d ≤ g.d l)).map
        ⟨FlowVertex.job, fun _ _ h ↦ FlowVertex.job.inj h⟩) ∪
      ((Finset.univ.filter (fun k : Fin m ↦ k.val < l.val)).map
        ⟨FlowVertex.interval, fun _ _ h ↦ FlowVertex.interval.inj h⟩))

@[simp] theorem source_mem_thresholdCutSet {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (l : Fin (m + 1)) :
    FlowVertex.source ∈ thresholdCutSet g l :=
  Finset.mem_insert_self _ _

@[simp] theorem sink_notMem_thresholdCutSet {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (l : Fin (m + 1)) :
    FlowVertex.sink ∉ thresholdCutSet g l := by
  simp [thresholdCutSet]

@[simp] theorem job_mem_thresholdCutSet_iff {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (l : Fin (m + 1)) (α : ↥S) :
    FlowVertex.job α ∈ thresholdCutSet g l ↔ α.1.d ≤ g.d l := by
  simp only [thresholdCutSet, Finset.mem_insert, reduceCtorEq, Finset.mem_union,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, false_or]
  constructor
  · rintro (⟨β, hβ, h⟩ | ⟨k, _, h⟩)
    · cases FlowVertex.job.inj h
      exact hβ
    · cases h
  · exact fun h ↦ Or.inl ⟨α, h, rfl⟩

@[simp] theorem interval_mem_thresholdCutSet_iff {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (l : Fin (m + 1)) (k : Fin m) :
    FlowVertex.interval k ∈ thresholdCutSet g l ↔ k.val < l.val := by
  simp only [thresholdCutSet, Finset.mem_insert, reduceCtorEq, Finset.mem_union,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, false_or]
  constructor
  · rintro (⟨α, _, h⟩ | ⟨k', hk', h⟩)
    · cases h
    · cases FlowVertex.interval.inj h
      exact hk'
  · exact fun h ↦ Or.inr ⟨k, h, rfl⟩

private lemma sum_flowVertex {S : Finset Job} {m : ℕ} (h : FlowVertex S m → ℝ) :
    (∑ v : FlowVertex S m, h v) =
      h .source + h .sink + (∑ α : ↥S, h (.job α)) + (∑ k : Fin m, h (.interval k)) := by
  let e : Unit ⊕ Unit ⊕ ↥S ⊕ Fin m ≃ FlowVertex S m :=
    { toFun := fun
        | Sum.inl () => .source
        | Sum.inr (Sum.inl ()) => .sink
        | Sum.inr (Sum.inr (Sum.inl α)) => .job α
        | Sum.inr (Sum.inr (Sum.inr k)) => .interval k
      invFun := fun
        | .source => Sum.inl ()
        | .sink => Sum.inr (Sum.inl ())
        | .job α => Sum.inr (Sum.inr (Sum.inl α))
        | .interval k => Sum.inr (Sum.inr (Sum.inr k))
      left_inv := fun x ↦ by rcases x with _ | _ | _ | _ <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }
  rw [← Fintype.sum_equiv e (fun x ↦ h (e x)) (fun v ↦ h v) (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  dsimp [e]

private lemma sum_out_source {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (f : TauCeti.Assignment (FlowHom g) ℝ) (U : Finset (FlowVertex S m)) :
    (∑ w : FlowVertex S m, ∑ e : FlowHom g .source w,
      if FlowVertex.source ∈ U ∧ w ∈ Uᶜ then f e else 0) =
    ∑ α : ↥S, if FlowVertex.source ∈ U ∧ FlowVertex.job α ∉ U then f (.srcToJob α) else 0 := by
  rw [sum_flowVertex]
  have hsrc : (∑ e : FlowHom g .source .source,
      if FlowVertex.source ∈ U ∧ FlowVertex.source ∈ Uᶜ then f e else 0) = 0 := by
    have hempty : IsEmpty (FlowHom g .source .source) := ⟨fun e ↦ by cases e⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
  have hsink : (∑ e : FlowHom g .source .sink,
      if FlowVertex.source ∈ U ∧ FlowVertex.sink ∈ Uᶜ then f e else 0) = 0 := by
    have hempty : IsEmpty (FlowHom g .source .sink) := ⟨fun e ↦ by cases e⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
  have hint : (∑ k : Fin m, ∑ e : FlowHom g .source (.interval k),
      if FlowVertex.source ∈ U ∧ FlowVertex.interval k ∈ Uᶜ then f e else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hempty : IsEmpty (FlowHom g .source (.interval k)) := ⟨fun e ↦ by cases e⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
  rw [hsrc, hsink, hint, zero_add, zero_add, add_zero]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have huniv : (Finset.univ : Finset (FlowHom g .source (.job α))) = {.srcToJob α} := by
    ext e; simp [Subsingleton.elim e (.srcToJob α)]
  simp [huniv]

private lemma sum_out_job {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (f : TauCeti.Assignment (FlowHom g) ℝ) (U : Finset (FlowVertex S m)) (α : ↥S) :
    (∑ w : FlowVertex S m, ∑ e : FlowHom g (.job α) w,
      if FlowVertex.job α ∈ U ∧ w ∈ Uᶜ then f e else 0) =
    if FlowVertex.job α ∈ U ∧ FlowVertex.interval (g.jobIdx α) ∉ U then
      f (.jobToInt α) else 0 := by
  rw [Finset.sum_eq_single (.interval (g.jobIdx α))]
  · have huniv : (Finset.univ : Finset (FlowHom g (.job α) (.interval (g.jobIdx α)))) =
        {.jobToInt α} := by
      ext e; simp [Subsingleton.elim e (.jobToInt α)]
    simp [huniv]
  · intro w _ hw
    have hempty : IsEmpty (FlowHom g (.job α) w) := ⟨fun e ↦ by
      cases e with
      | jobToInt _ => exact hw rfl⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_out_interval {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (f : TauCeti.Assignment (FlowHom g) ℝ) (U : Finset (FlowVertex S m)) (k : Fin m) :
    (∑ w : FlowVertex S m, ∑ e : FlowHom g (.interval k) w,
      if FlowVertex.interval k ∈ U ∧ w ∈ Uᶜ then f e else 0) =
    (if hk : 0 < k.val then
      if FlowVertex.interval k ∈ U ∧ FlowVertex.interval ⟨k.val - 1, by omega⟩ ∉ U then
        f (.intPrev ⟨k.val - 1, by omega⟩)
      else 0
    else 0) +
    (if FlowVertex.interval k ∈ U ∧ FlowVertex.sink ∉ U then f (.intToSink k) else 0) := by
  rw [sum_flowVertex]
  have hsrc : (∑ e : FlowHom g (.interval k) .source,
      if FlowVertex.interval k ∈ U ∧ FlowVertex.source ∈ Uᶜ then f e else 0) = 0 := by
    have hempty : IsEmpty (FlowHom g (.interval k) .source) := ⟨fun e ↦ by cases e⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
  have hjob : (∑ α : ↥S, ∑ e : FlowHom g (.interval k) (.job α),
      if FlowVertex.interval k ∈ U ∧ FlowVertex.job α ∈ Uᶜ then f e else 0) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hempty : IsEmpty (FlowHom g (.interval k) (.job α)) := ⟨fun e ↦ by cases e⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
  have hsink : (∑ e : FlowHom g (.interval k) .sink,
      if FlowVertex.interval k ∈ U ∧ FlowVertex.sink ∈ Uᶜ then f e else 0) =
      if FlowVertex.interval k ∈ U ∧ FlowVertex.sink ∉ U then f (.intToSink k) else 0 := by
    have huniv : (Finset.univ : Finset (FlowHom g (.interval k) .sink)) = {.intToSink k} := by
      ext e; simp [Subsingleton.elim e (.intToSink k)]
    simp [huniv]
  rw [hsrc, zero_add, hjob, add_zero, hsink, add_comm]
  congr 1
  by_cases hk : 0 < k.val
  · rw [dite_eq_left hk]
    let kpred : Fin m := ⟨k.val - 1, by omega⟩
    let j : Fin (m - 1) := ⟨k.val - 1, by omega⟩
    have hk_eq : (⟨j.val + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [j]; omega)
    rw [Finset.sum_eq_single kpred]
    · have huniv : (Finset.univ : Finset (FlowHom g (.interval k) (.interval kpred))) =
          {hk_eq ▸ (FlowHom.intPrev j : FlowHom g (.interval ⟨j.val + 1, by omega⟩)
            (.interval ⟨j.val, by omega⟩))} := by
        ext e; simp [Subsingleton.elim e (hk_eq ▸ FlowHom.intPrev j)]
      simp only [huniv, Finset.sum_singleton, Finset.mem_compl]
      split_ifs
      · congr 1
        · exact congrArg FlowVertex.interval hk_eq.symm
        · exact eqRec_heq (φ := fun x ↦ FlowHom g (.interval x) (.interval kpred))
            hk_eq (FlowHom.intPrev j)
      · rfl
    · intro k' _ hk'
      have hempty : IsEmpty (FlowHom g (.interval k) (.interval k')) := ⟨fun e ↦ by
        cases e with
        | intPrev j' => exact hk' rfl⟩
      exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    have hempty : IsEmpty (FlowHom g (.interval k) (.interval k')) := ⟨fun e ↦ by
      cases e with
      | intPrev j' => exact hk (Nat.succ_pos j'.val)⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e

private lemma arrowSum_eq_sum_sigma {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (f : TauCeti.Assignment (FlowHom g) ℝ) (U : Finset (FlowVertex S m)) :
    TauCeti.arrowSum f U Uᶜ =
      (∑ α : ↥S, if FlowVertex.source ∈ U ∧ FlowVertex.job α ∉ U then f (.srcToJob α) else 0) +
      (∑ α : ↥S, if FlowVertex.job α ∈ U ∧ FlowVertex.interval (g.jobIdx α) ∉ U then
        f (.jobToInt α) else 0) +
      (∑ k : Fin m, if hk : 0 < k.val then
        if FlowVertex.interval k ∈ U ∧ FlowVertex.interval ⟨k.val - 1, by omega⟩ ∉ U then
          f (.intPrev ⟨k.val - 1, by omega⟩)
        else 0
      else 0) +
      (∑ k : Fin m, if FlowVertex.interval k ∈ U ∧ FlowVertex.sink ∉ U then
        f (.intToSink k) else 0) := by
  rw [TauCeti.arrowSum_eq_sum_ite, sum_flowVertex]
  have hsink : (∑ w : FlowVertex S m, ∑ e : FlowHom g .sink w,
      if FlowVertex.sink ∈ U ∧ w ∈ Uᶜ then f e else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hempty : IsEmpty (FlowHom g .sink w) := ⟨fun e ↦ by cases e⟩
    exact Finset.sum_eq_zero fun e _ ↦ hempty.elim e
  rw [hsink, add_zero, sum_out_source]
  simp_rw [sum_out_job, sum_out_interval, Finset.sum_add_distrib, add_assoc]

private lemma sum_srcToJob_eq_filter {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {X : Finset Job} (hXS : X ⊆ S) (l : Fin (m + 1)) :
    (∑ α : ↥S, if g.d l < α.1.d then flowCap g X 0 (.srcToJob α) else 0) =
      ∑ α ∈ X.filter (fun α ↦ g.d l < α.d), α.p := by
  have hcap : ∀ α : ↥S,
      (if g.d l < α.1.d then flowCap g X 0 (.srcToJob α) else 0) =
        if α.1 ∈ X.filter (fun α ↦ g.d l < α.d) then α.1.p else 0 := by
    intro α
    simp only [flowCap, Finset.mem_filter]
    by_cases hX : α.1 ∈ X <;> by_cases hd : g.d l < α.1.d <;> simp [hX, hd]
  simp_rw [hcap]
  rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl)
    (fun α ↦ if α ∈ X.filter (fun α ↦ g.d l < α.d) then α.p else 0), ← Finset.sum_filter]
  congr 1
  ext α
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨_, hX, hd⟩ ↦ ⟨hX, hd⟩, fun ⟨hX, hd⟩ ↦ ⟨hXS hX, hX, hd⟩⟩

/-- Capacity of the threshold cut `thresholdCutSet g l` equals `thresholdCutVal g X l`. -/
theorem arrowSum_thresholdCutSet {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {X : Finset Job} (hXS : X ⊆ S) (C : ℝ) (l : Fin (m + 1)) :
    TauCeti.arrowSum (flowCap g X C) (thresholdCutSet g l) (thresholdCutSet g l)ᶜ =
      thresholdCutVal g X l := by
  rw [arrowSum_eq_sum_sigma]
  have h1 : (∑ α : ↥S, if FlowVertex.source ∈ thresholdCutSet g l ∧
      FlowVertex.job α ∉ thresholdCutSet g l then flowCap g X C (.srcToJob α) else 0) =
      ∑ α ∈ X.filter (fun α ↦ g.d l < α.d), α.p := by
    have hcond : ∀ α : ↥S,
        (if FlowVertex.source ∈ thresholdCutSet g l ∧ FlowVertex.job α ∉ thresholdCutSet g l then
          flowCap g X C (.srcToJob α) else 0) =
        if g.d l < α.1.d then flowCap g X 0 (.srcToJob α) else 0 := by
      intro α
      simp [flowCap]
    simp_rw [hcond]
    exact sum_srcToJob_eq_filter g hXS l
  have h2 : (∑ α : ↥S, if FlowVertex.job α ∈ thresholdCutSet g l ∧
      FlowVertex.interval (g.jobIdx α) ∉ thresholdCutSet g l then
        flowCap g X C (.jobToInt α) else 0) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp only [job_mem_thresholdCutSet_iff, interval_mem_thresholdCutSet_iff,
      g.le_iff_jobIdx_lt α l]
    split_ifs with h
    · exact absurd h.1 h.2
    · rfl
  have h3 : (∑ k : Fin m, if hk : 0 < k.val then
      if FlowVertex.interval k ∈ thresholdCutSet g l ∧
          FlowVertex.interval ⟨k.val - 1, by omega⟩ ∉ thresholdCutSet g l then
        flowCap g X C (.intPrev ⟨k.val - 1, by omega⟩)
      else 0
    else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : 0 < k.val
    · rw [dite_eq_left hk]
      split_ifs with h1
      · exfalso
        simp only [interval_mem_thresholdCutSet_iff] at h1
        omega
      · rfl
    · rw [dite_eq_right hk]
  have h4 : (∑ k : Fin m, if FlowVertex.interval k ∈ thresholdCutSet g l ∧
      FlowVertex.sink ∉ thresholdCutSet g l then flowCap g X C (.intToSink k) else 0) =
      g.d l := by
    have hcond : ∀ k : Fin m,
        (if FlowVertex.interval k ∈ thresholdCutSet g l ∧ FlowVertex.sink ∉ thresholdCutSet g l then
          flowCap g X C (.intToSink k) else 0) =
        if k.val < l.val then g.delta k else 0 := by
      intro k
      simp [flowCap]
    simp_rw [hcond, ← Finset.sum_filter]
    exact g.sum_delta l
  rw [h1, h2, h3, h4, add_zero, add_zero, add_comm, thresholdCutVal_def]

/-- **Theorem 2**: for `X \subseteq S` and `C > \mathrm{work}(S)`, the
maximum flow value `r(X)` equals `\min_{0 \le l \le m} (d_l + \sum_{\alpha \in X : \alpha.d > d_l}
\alpha.p)`. -/
theorem thresholdCutFormula {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) {X : Finset Job}
    (hXS : X ⊆ S) {C : ℝ} (hC : work S < C) :
    flowRank g X C = Finset.univ.inf' Finset.univ_nonempty (thresholdCutVal g X) := by
  have hC0 : 0 ≤ C := (work_nonneg S).trans hC.le
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun l _ ↦ ?_
    rw [flowRank]
    split_ifs
    set f := Classical.choose
      (TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink) (flowCap_nonneg g X hC0))
    exact (f.val_le_arrowSum (source_mem_thresholdCutSet g l)
      (sink_notMem_thresholdCutSet g l)).trans_eq (arrowSum_thresholdCutSet g hXS C l)
  · obtain ⟨f, U, hsU, htU, hfU⟩ := TauCeti.Flow.exists_val_eq_arrowSum
      ((by intro h; cases h) : (.source : FlowVertex S m) ≠ .sink)
      (flowCap_nonneg g X hC0)
    have hsrc_cut : f.val ≤ work X := by
      have hle := f.val_le_arrowSum (Finset.mem_singleton_self FlowVertex.source)
        (by simp : FlowVertex.sink ∉ ({FlowVertex.source} : Finset (FlowVertex S m)))
      rw [arrowSum_eq_sum_sigma] at hle
      have h1 : (∑ α : ↥S, if FlowVertex.source ∈ ({FlowVertex.source} : Finset (FlowVertex S m)) ∧
          FlowVertex.job α ∉ ({FlowVertex.source} : Finset (FlowVertex S m)) then
            flowCap g X C (.srcToJob α) else 0) = work X := by
        have hcond : ∀ α : ↥S,
            (if FlowVertex.source ∈ ({FlowVertex.source} : Finset (FlowVertex S m)) ∧
                FlowVertex.job α ∉ ({FlowVertex.source} : Finset (FlowVertex S m)) then
              flowCap g X C (.srcToJob α) else 0) = if α.1 ∈ X then α.1.p else 0 := by
          intro α
          simp [flowCap]
        simp_rw [hcond]
        rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun α ↦ if α ∈ X then α.p else 0),
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXS, work_def]
      have h2 : (∑ α : ↥S, if FlowVertex.job α ∈ ({FlowVertex.source} : Finset (FlowVertex S m)) ∧
          FlowVertex.interval (g.jobIdx α) ∉ ({FlowVertex.source} : Finset (FlowVertex S m)) then
            flowCap g X C (.jobToInt α) else 0) = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ by simp
      have h3 : (∑ k : Fin m, if hk : 0 < k.val then
          if FlowVertex.interval k ∈ ({FlowVertex.source} : Finset (FlowVertex S m)) ∧
              FlowVertex.interval ⟨k.val - 1, by omega⟩ ∉
              ({FlowVertex.source} : Finset (FlowVertex S m)) then
            flowCap g X C (.intPrev ⟨k.val - 1, by omega⟩)
          else 0
        else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : 0 < k.val
          · rw [dite_eq_left hk]; simp
          · rw [dite_eq_right hk]
      have h4 : (∑ k : Fin m,
          if FlowVertex.interval k ∈ ({FlowVertex.source} : Finset (FlowVertex S m)) ∧
              FlowVertex.sink ∉ ({FlowVertex.source} : Finset (FlowVertex S m)) then
            flowCap g X C (.intToSink k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ by simp
      rw [h1, h2, h3, h4, add_zero, add_zero, add_zero] at hle
      exact hle
    have hU_lt_C : TauCeti.arrowSum (flowCap g X C) U Uᶜ < C :=
      hfU ▸ hsrc_cut.trans_lt ((work_mono hXS).trans_lt hC)
    rw [arrowSum_eq_sum_sigma] at hU_lt_C
    have hs1 : 0 ≤ ∑ α : ↥S, if FlowVertex.source ∈ U ∧ FlowVertex.job α ∉ U then
        flowCap g X C (FlowHom.srcToJob α) else 0 :=
      Finset.sum_nonneg fun α _ ↦ by
        split_ifs
        · exact (flowCap_nonneg g X hC0) _ _ (FlowHom.srcToJob α)
        · exact le_rfl
    have hs2 : 0 ≤ ∑ α : ↥S, if FlowVertex.job α ∈ U ∧
        FlowVertex.interval (g.jobIdx α) ∉ U then
          flowCap g X C (FlowHom.jobToInt α) else 0 :=
      Finset.sum_nonneg fun α _ ↦ by
        split_ifs
        · exact (flowCap_nonneg g X hC0) _ _ (FlowHom.jobToInt α)
        · exact le_rfl
    have hs3 : 0 ≤ ∑ k : Fin m, if hk : 0 < k.val then
        if FlowVertex.interval k ∈ U ∧
            FlowVertex.interval ⟨k.val - 1, by omega⟩ ∉ U then
          flowCap g X C (FlowHom.intPrev ⟨k.val - 1, by omega⟩)
        else 0
      else 0 :=
      Finset.sum_nonneg fun k _ ↦ by
        by_cases hk : 0 < k.val
        · rw [dite_eq_left hk]
          split_ifs
          · exact (flowCap_nonneg g X hC0) _ _ (FlowHom.intPrev ⟨k.val - 1, by omega⟩)
          · exact le_rfl
        · rw [dite_eq_right hk]
    have hs4 : 0 ≤ ∑ k : Fin m, if FlowVertex.interval k ∈ U ∧ FlowVertex.sink ∉ U then
        flowCap g X C (FlowHom.intToSink k) else 0 :=
      Finset.sum_nonneg fun k _ ↦ by
        split_ifs
        · exact (flowCap_nonneg g X hC0) _ _ (FlowHom.intToSink k)
        · exact le_rfl
    -- No `C`-capacity arrow leaves `U`
    have hjob_closed : ∀ α : ↥S, FlowVertex.job α ∈ U → FlowVertex.interval (g.jobIdx α) ∈ U := by
      intro α hαU
      by_contra hnot
      have hterm : (if FlowVertex.job α ∈ U ∧ FlowVertex.interval (g.jobIdx α) ∉ U then
          flowCap g X C (FlowHom.jobToInt α) else 0) = C := by
        rw [ite_eq_left ⟨hαU, hnot⟩]; rfl
      have hle_sum : (if FlowVertex.job α ∈ U ∧ FlowVertex.interval (g.jobIdx α) ∉ U then
          flowCap g X C (FlowHom.jobToInt α) else 0) ≤
          ∑ β : ↥S, if FlowVertex.job β ∈ U ∧
            FlowVertex.interval (g.jobIdx β) ∉ U then
              flowCap g X C (FlowHom.jobToInt β) else 0 :=
        Finset.single_le_sum
          (f := fun β : ↥S ↦ if FlowVertex.job β ∈ U ∧ FlowVertex.interval (g.jobIdx β) ∉ U then
            flowCap g X C (FlowHom.jobToInt β) else 0)
          (fun β _ ↦ by
            split_ifs
            · exact (flowCap_nonneg g X hC0) _ _ (FlowHom.jobToInt β)
            · exact le_rfl)
          (Finset.mem_univ α)
      linarith
    have hint_step : ∀ k : Fin m, 0 < k.val →
        FlowVertex.interval k ∈ U →
          FlowVertex.interval ⟨k.val - 1, by omega⟩ ∈ U := by
      intro k hk hkU
      by_contra hnot
      have hterm : (if hj : 0 < k.val then
          if FlowVertex.interval k ∈ U ∧
              FlowVertex.interval ⟨k.val - 1, by omega⟩ ∉ U then
            flowCap g X C (FlowHom.intPrev ⟨k.val - 1, by omega⟩)
          else 0
        else 0) = C := by
        rw [dite_eq_left hk, ite_eq_left ⟨hkU, hnot⟩]; rfl
      have hle_sum : (if hj : 0 < k.val then
          if FlowVertex.interval k ∈ U ∧
              FlowVertex.interval ⟨k.val - 1, by omega⟩ ∉ U then
            flowCap g X C (FlowHom.intPrev ⟨k.val - 1, by omega⟩)
          else 0
        else 0) ≤
          ∑ j : Fin m, if hj : 0 < j.val then
            if FlowVertex.interval j ∈ U ∧
                FlowVertex.interval ⟨j.val - 1, by omega⟩ ∉ U then
              flowCap g X C (FlowHom.intPrev ⟨j.val - 1, by omega⟩)
            else 0
          else 0 :=
        Finset.single_le_sum
          (f := fun j : Fin m ↦ if hj : 0 < j.val then
            if FlowVertex.interval j ∈ U ∧
                FlowVertex.interval ⟨j.val - 1, by omega⟩ ∉ U then
              flowCap g X C (FlowHom.intPrev ⟨j.val - 1, by omega⟩)
            else 0
          else 0)
          (fun j _ ↦ by
            by_cases hj : 0 < j.val
            · rw [dite_eq_left hj]
              split_ifs
              · exact (flowCap_nonneg g X hC0) _ _ (FlowHom.intPrev ⟨j.val - 1, by omega⟩)
              · exact le_rfl
            · rw [dite_eq_right hj])
          (Finset.mem_univ k)
      linarith
    have hint_down : ∀ k₁ k₂ : Fin m, k₁.val ≤ k₂.val →
        FlowVertex.interval k₂ ∈ U → FlowVertex.interval k₁ ∈ U := by
      intro k₁ k₂ hle hk₂
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing k₂ with
      | zero =>
        have heq : k₁ = k₂ := Fin.ext (by omega)
        rwa [heq]
      | succ d ih =>
        have hk2_pos : 0 < k₂.val := by omega
        let kprev : Fin m := ⟨k₂.val - 1, by omega⟩
        exact ih kprev (by dsimp [kprev]; omega) (hint_step k₂ hk2_pos hk₂)
          (by dsimp [kprev]; omega)
    -- The source-side interval vertices form a downward-closed prefix `[0, l)`
    let I : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ FlowVertex.interval k ∈ U)
    have hIcard : I.card < m + 1 :=
      Nat.lt_succ_of_le ((Finset.card_le_univ I).trans_eq (Fintype.card_fin m))
    let l : Fin (m + 1) := ⟨I.card, hIcard⟩
    have hI_eq : ∀ k : Fin m, FlowVertex.interval k ∈ U ↔ k.val < l.val := by
      have hsub : I ⊆ Finset.univ.filter (fun k : Fin m ↦ k.val < I.card) := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ k, ?_⟩
        have hIic : Finset.Iic k ⊆ I := by
          intro k' hk'
          rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at hk'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k', hint_down k' k hk' hk.2⟩
        have hle_card := Finset.card_le_card hIic
        rw [Fin.card_Iic] at hle_card
        exact hle_card
      have hcard_pref : (Finset.univ.filter (fun k : Fin m ↦ k.val < I.card)).card = I.card := by
        have hle_m : I.card ≤ m := Nat.lt_succ_iff.mp hIcard
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
        have himg : (Finset.univ.filter (fun k : Fin m ↦ k.val < I.card)).map
            ⟨Fin.val, Fin.val_injective⟩ = Finset.range I.card := by
          ext n
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_range]
          exact ⟨fun ⟨k, hk, hkn⟩ ↦ hkn ▸ hk, fun hn ↦ ⟨⟨n, hn.trans_le hle_m⟩, hn, rfl⟩⟩
        rw [himg, Finset.card_range]
      have heq : I = Finset.univ.filter (fun k : Fin m ↦ k.val < I.card) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pref])
      intro k
      refine ⟨fun hkU ↦ ?_, fun hlt ↦ ?_⟩
      · have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkU⟩
        rw [heq, Finset.mem_filter] at hkI
        exact hkI.2
      · have hkI : k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < I.card) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
        rw [← heq, Finset.mem_filter] at hkI
        exact hkI.2
    -- Lower bound `arrowSum (flowCap g X C) U Uᶜ` by `thresholdCutVal g X l`
    have hjobs_out : ∑ α ∈ X.filter (fun α ↦ g.d l < α.d), α.p ≤
        ∑ α : ↥S, if FlowVertex.source ∈ U ∧ FlowVertex.job α ∉ U then
          flowCap g X C (FlowHom.srcToJob α) else 0 := by
      rw [← sum_srcToJob_eq_filter g hXS l]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      split_ifs with hlt hcond
      · rfl
      · exfalso
        apply hcond
        refine ⟨hsU, fun hαU ↦ ?_⟩
        have hintU := hjob_closed α hαU
        rw [hI_eq] at hintU
        exact absurd hintU (not_lt.mpr ((g.lt_iff_le_jobIdx α l).mp hlt))
      · exact (flowCap_nonneg g X hC0) _ _ (FlowHom.srcToJob α)
      · exact le_rfl
    have hints_out : g.d l ≤
        ∑ k : Fin m, if FlowVertex.interval k ∈ U ∧ FlowVertex.sink ∉ U then
          flowCap g X C (FlowHom.intToSink k) else 0 := by
      rw [← g.sum_delta l, Finset.sum_filter]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hiff : (FlowVertex.interval k ∈ U ∧ FlowVertex.sink ∉ U) ↔ k.val < l.val := by
        rw [hI_eq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htU⟩⟩
      simp only [hiff, flowCap]
      split_ifs <;> rfl
    have hcut_le : thresholdCutVal g X l ≤ f.val := by
      rw [thresholdCutVal_def, hfU, arrowSum_eq_sum_sigma]
      linarith
    exact (Finset.inf'_le _ (Finset.mem_univ l)).trans (hcut_le.trans (val_le_flowRank g X hC0 f))

/-! ### 3. Figure 1 Threshold Cut Example -/

/-- Job `\alpha` with `(\alpha.p, \alpha.d) = (4, 3)` in Figure 1. -/
def figOneAlpha : Job where
  id := 1
  d := 3
  p := 4
  hd := by norm_num
  hp := by norm_num

/-- Job `\beta` with `(\beta.p, \beta.d) = (1, 5)` in Figure 1. -/
def figOneBeta : Job where
  id := 2
  d := 5
  p := 1
  hd := by norm_num
  hp := by norm_num

/-- Job `\gamma` with `(\gamma.p, \gamma.d) = (1, 7)` in Figure 1. -/
def figOneGamma : Job where
  id := 3
  d := 7
  p := 1
  hd := by norm_num
  hp := by norm_num

/-- Three-job instance `\{\alpha, \beta, \gamma\}` of Figure 1 with total work `6`. -/
noncomputable def figOneJobSet : Finset Job := {figOneAlpha, figOneBeta, figOneGamma}

/-- Deadline grid `0 < 3 < 5 < 7` for Figure 1. -/
@[expose] def figOneGrid : DeadlineGrid figOneJobSet 3 where
  d := ![0, 3, 5, 7]
  d_zero := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  mem_range := by
    intro α hα
    simp only [figOneJobSet, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  surj := by
    intro k hk
    fin_cases k
    · exact absurd hk (lt_irrefl 0)
    · exact ⟨figOneAlpha, by simp [figOneJobSet], rfl⟩
    · exact ⟨figOneBeta, by simp [figOneJobSet], rfl⟩
    · exact ⟨figOneGamma, by simp [figOneJobSet], rfl⟩

/-- **Figure 1**: on `(4, 3), (1, 5), (1, 7)` (`work = 6`), the
threshold cut at `d_1 = 3` has capacity `3 + 1 + 1 = 5` and `flowRank = 5`. -/
theorem figureOne_threshold_cut {C : ℝ} (hC : 6 < C) :
    work figOneJobSet = 6 ∧
      thresholdCutVal figOneGrid figOneJobSet 1 = 5 ∧
      TauCeti.arrowSum (flowCap figOneGrid figOneJobSet C) (thresholdCutSet figOneGrid 1)
        (thresholdCutSet figOneGrid 1)ᶜ = 5 ∧
      flowRank figOneGrid figOneJobSet C = 5 := by
  have hne_ab : figOneAlpha ≠ figOneBeta := by
    intro h; have := congrArg Job.id h; simp [figOneAlpha, figOneBeta] at this
  have hne_ac : figOneAlpha ≠ figOneGamma := by
    intro h; have := congrArg Job.id h; simp [figOneAlpha, figOneGamma] at this
  have hne_bc : figOneBeta ≠ figOneGamma := by
    intro h; have := congrArg Job.id h; simp [figOneBeta, figOneGamma] at this
  have hwork : work figOneJobSet = 6 := by
    rw [work_def, figOneJobSet, Finset.sum_insert (by simp [hne_ab, hne_ac]),
      Finset.sum_insert (by simp [hne_bc]), Finset.sum_singleton]
    simp [figOneAlpha, figOneBeta, figOneGamma]
    norm_num
  have hval0 : thresholdCutVal figOneGrid figOneJobSet 0 = 6 := by
    rw [thresholdCutVal_def, figOneGrid.d_zero, zero_add,
      Finset.filter_true_of_mem (fun α _ ↦ α.hd), ← work_def, hwork]
  have hval1 : thresholdCutVal figOneGrid figOneJobSet 1 = 5 := by
    rw [thresholdCutVal_def]
    have hd1 : figOneGrid.d 1 = 3 := rfl
    rw [hd1]
    have hfilt : figOneJobSet.filter (fun α ↦ (3 : ℝ) < α.d) = {figOneBeta, figOneGamma} := by
      ext α
      simp only [figOneJobSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hlt⟩
        · norm_num [figOneAlpha] at hlt
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by norm_num [figOneBeta]⟩
        · exact ⟨Or.inr (Or.inr rfl), by norm_num [figOneGamma]⟩
    rw [hfilt, Finset.sum_insert (by simp [hne_bc]), Finset.sum_singleton]
    simp [figOneBeta, figOneGamma]
    norm_num
  have hval2 : thresholdCutVal figOneGrid figOneJobSet 2 = 6 := by
    rw [thresholdCutVal_def]
    have hd2 : figOneGrid.d 2 = 5 := rfl
    rw [hd2]
    have hfilt : figOneJobSet.filter (fun α ↦ (5 : ℝ) < α.d) = {figOneGamma} := by
      ext α
      simp only [figOneJobSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hlt⟩
        · norm_num [figOneAlpha] at hlt
        · norm_num [figOneBeta] at hlt
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), by norm_num [figOneGamma]⟩
    rw [hfilt, Finset.sum_singleton]
    simp [figOneGamma]
    norm_num
  have hval3 : thresholdCutVal figOneGrid figOneJobSet 3 = 7 := by
    rw [thresholdCutVal_def]
    have hd3 : figOneGrid.d 3 = 7 := rfl
    rw [hd3]
    have hfilt : figOneJobSet.filter (fun α ↦ (7 : ℝ) < α.d) = ∅ := by
      ext α
      simp only [figOneJobSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl) <;> norm_num [figOneAlpha, figOneBeta, figOneGamma]
    rw [hfilt, Finset.sum_empty]
    norm_num
  have hrank : flowRank figOneGrid figOneJobSet C = 5 := by
    rw [thresholdCutFormula figOneGrid (Finset.Subset.refl _) (hwork ▸ hC)]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))).trans_eq hval1
    · refine Finset.le_inf' _ _ fun l _ ↦ ?_
      fin_cases l
      · change 5 ≤ thresholdCutVal figOneGrid figOneJobSet 0; linarith [hval0]
      · change 5 ≤ thresholdCutVal figOneGrid figOneJobSet 1; linarith [hval1]
      · change 5 ≤ thresholdCutVal figOneGrid figOneJobSet 2; linarith [hval2]
      · change 5 ≤ thresholdCutVal figOneGrid figOneJobSet 3; linarith [hval3]
  refine ⟨hwork, hval1, ?_, hrank⟩
  rw [arrowSum_thresholdCutSet figOneGrid (Finset.Subset.refl _) C 1, hval1]

/-! ### 4. Feasibility Characterization via Full Marginal (Corollary 3) -/

/-- **Corollary 3 (`\label{cor:full-marginal}`, part 1)**: for `X \subseteq S` and
`C > \mathrm{work}(S)`, `X` is feasible if and only if `r(X) = \mathrm{work}(X)`. -/
theorem isFeasible_iff_flowRank_eq_work {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {X : Finset Job} (hXS : X ⊆ S) {C : ℝ} (hC : work S < C) :
    IsFeasible X ↔ flowRank g X C = work X := by
  rw [thresholdCutFormula g hXS hC]
  have hval0 : thresholdCutVal g X 0 = work X := by
    rw [thresholdCutVal_def, g.d_zero, zero_add,
      Finset.filter_true_of_mem (fun α _ ↦ α.hd), work_def]
  have hle0 : Finset.univ.inf' Finset.univ_nonempty (thresholdCutVal g X) ≤ work X :=
    (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (m + 1)))).trans_eq hval0
  have hiff_all : Finset.univ.inf' Finset.univ_nonempty (thresholdCutVal g X) = work X ↔
      ∀ l : Fin (m + 1), work X ≤ thresholdCutVal g X l := by
    refine ⟨fun heq l ↦ heq ▸ Finset.inf'_le _ (Finset.mem_univ l),
      fun hall ↦ le_antisymm hle0 (Finset.le_inf' _ _ fun l _ ↦ hall l)⟩
  rw [hiff_all, isFeasible_iff_forall_gap]
  constructor
  · intro hgap l
    rw [work_eq_workBefore_add_gt X (g.d l), thresholdCutVal_def]
    by_cases hl : 0 < l.val
    · have hdl : 0 < g.d l := g.d_zero ▸ g.strictMono hl
      have hg := (feasibleGap X).2 (isFeasible_iff_forall_gap.mpr hgap) (g.d l) hdl
      rw [gap_def] at hg
      linarith
    · have hl0 : l = 0 := Fin.ext (Nat.eq_zero_of_not_pos hl)
      rw [hl0, g.d_zero, workBefore_of_le_zero X le_rfl]
  · intro hall α hαX
    obtain ⟨l, _, hαd⟩ := g.mem_range α (hXS hαX)
    have h1 := hall l
    rw [work_eq_workBefore_add_gt X (g.d l), thresholdCutVal_def] at h1
    rw [gap_def, hαd]
    linarith

/-- **Corollary 3 (`\label{cor:full-marginal}`, part 2)**: if `X \subseteq S` is feasible and
`\alpha \in S \setminus X`, then `X \cup \{\alpha\}` is feasible if and only if
`r(X \cup \{\alpha\}) - r(X) = \alpha.p`. -/
theorem isFeasible_insert_iff_flowRank_sub {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {X : Finset Job} (hXS : X ⊆ S) (hX : IsFeasible X) {α : Job} (hα : α ∈ S \ X)
    {C : ℝ} (hC : work S < C) :
    IsFeasible (insert α X) ↔ flowRank g (insert α X) C - flowRank g X C = α.p := by
  have hαS : α ∈ S := (Finset.mem_sdiff.mp hα).1
  have hαX : α ∉ X := (Finset.mem_sdiff.mp hα).2
  have hinsXS : insert α X ⊆ S := Finset.insert_subset hαS hXS
  rw [isFeasible_iff_flowRank_eq_work g hinsXS hC,
    (isFeasible_iff_flowRank_eq_work g hXS hC).mp hX, work_insert_of_notMem hαX]
  constructor <;> intro h <;> linarith

/-! ### 5. Scheduling Polymatroid and Diminishing Marginals (Theorem 4 and Corollary 5) -/

/-- Polymatroid rank function `r(Y)` restricted to subsets `Y : Finset ↥S`. -/
@[expose] noncomputable def flowRankSub {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (C : ℝ)
    (Y : Finset ↥S) : ℝ :=
  flowRank g (Y.map ⟨Subtype.val, Subtype.val_injective⟩) C

/-- Definitional formula for `flowRankSub`. -/
theorem flowRankSub_def {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) (C : ℝ)
    (Y : Finset ↥S) :
    flowRankSub g C Y = flowRank g (Y.map ⟨Subtype.val, Subtype.val_injective⟩) C := rfl

private lemma map_val_subset {S : Finset Job} (Y : Finset ↥S) :
    Y.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S := by
  intro α hα
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hα
  exact x.2

private lemma flowRank_mono_of_subset {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {X Y : Finset Job} (hXY : X ⊆ Y) (hYS : Y ⊆ S) {C : ℝ} (hC : work S < C) :
    flowRank g X C ≤ flowRank g Y C := by
  rw [thresholdCutFormula g (hXY.trans hYS) hC, thresholdCutFormula g hYS hC]
  refine Finset.le_inf' _ _ fun l _ ↦ (Finset.inf'_le _ (Finset.mem_univ l)).trans ?_
  rw [thresholdCutVal_def, thresholdCutVal_def]
  refine add_le_add le_rfl ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hXY)
    fun α _ _ ↦ α.hp.le

private lemma flowRank_submod_of_subset {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {X Y : Finset Job} (hXS : X ⊆ S) (hYS : Y ⊆ S) {C : ℝ} (hC : work S < C) :
    flowRank g (X ∪ Y) C + flowRank g (X ∩ Y) C ≤ flowRank g X C + flowRank g Y C := by
  have hunionS : X ∪ Y ⊆ S := Finset.union_subset hXS hYS
  have hinterS : X ∩ Y ⊆ S := Finset.inter_subset_left.trans hXS
  rw [thresholdCutFormula g hXS hC, thresholdCutFormula g hYS hC,
    thresholdCutFormula g hunionS hC, thresholdCutFormula g hinterS hC]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (thresholdCutVal g X)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (thresholdCutVal g Y)
  rw [hi, hj]
  have hpair : ∀ {A B : Finset Job} {p q : Fin (m + 1)},
      A ⊆ S → B ⊆ S → p ≤ q →
      Finset.univ.inf' Finset.univ_nonempty (thresholdCutVal g (A ∪ B)) +
        Finset.univ.inf' Finset.univ_nonempty (thresholdCutVal g (A ∩ B)) ≤
      thresholdCutVal g A p + thresholdCutVal g B q := by
    intro A B p q _ _ hpq
    have hdpq : g.d p ≤ g.d q := g.strictMono.monotone hpq
    have hsum :
        (∑ α ∈ (A ∩ B).filter (fun α ↦ g.d p < α.d), α.p) +
          (∑ α ∈ (A ∪ B).filter (fun α ↦ g.d q < α.d), α.p) ≤
        (∑ α ∈ A.filter (fun α ↦ g.d p < α.d), α.p) +
          (∑ α ∈ B.filter (fun α ↦ g.d q < α.d), α.p) := by
      have rewrite_sum : ∀ Z : Finset Job, ∀ r : Fin (m + 1), Z ⊆ A ∪ B →
          (∑ α ∈ Z.filter (fun α ↦ g.d r < α.d), α.p) =
            ∑ α ∈ A ∪ B, if α ∈ Z ∧ g.d r < α.d then α.p else 0 := by
        intro Z r hZ
        rw [← Finset.sum_filter]
        congr 1
        ext α
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hZ h1, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [rewrite_sum (A ∩ B) p (Finset.inter_subset_left.trans Finset.subset_union_left),
        rewrite_sum (A ∪ B) q (Finset.Subset.refl _),
        rewrite_sum A p Finset.subset_union_left,
        rewrite_sum B q Finset.subset_union_right,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      simp only [Finset.mem_inter, Finset.mem_union]
      by_cases hdq : g.d q < α.d
      · have hdp : g.d p < α.d := hdpq.trans_lt hdq
        by_cases hA : α ∈ A <;> by_cases hB : α ∈ B <;> simp [hA, hB, hdp, hdq]
      · by_cases hdp : g.d p < α.d
        · by_cases hA : α ∈ A <;> by_cases hB : α ∈ B <;> simp [hA, hB, hdp, hdq, α.hp.le]
        · simp [hdp, hdq]
    have hle1 : Finset.univ.inf' Finset.univ_nonempty (thresholdCutVal g (A ∪ B)) ≤
        g.d q + ∑ α ∈ (A ∪ B).filter (fun α ↦ g.d q < α.d), α.p :=
      Finset.inf'_le (thresholdCutVal g (A ∪ B)) (Finset.mem_univ q)
    have hle2 : Finset.univ.inf' Finset.univ_nonempty (thresholdCutVal g (A ∩ B)) ≤
        g.d p + ∑ α ∈ (A ∩ B).filter (fun α ↦ g.d p < α.d), α.p :=
      Finset.inf'_le (thresholdCutVal g (A ∩ B)) (Finset.mem_univ p)
    rw [thresholdCutVal_def, thresholdCutVal_def]
    linarith
  rcases le_total i j with hij | hji
  · exact hpair hXS hYS hij
  · rw [Finset.union_comm, Finset.inter_comm, add_comm (thresholdCutVal g X i)]
    exact hpair hYS hXS hji

/-- **Theorem 4 (`\label{thm:polymatroid}`, part 1)**: for `C > \mathrm{work}(S)`, the set
function `r(Y)` (`Y \subseteq S`) is normalized, monotone, and submodular. -/
theorem isPolymatroidFn_flowRank {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) {C : ℝ}
    (hC : work S < C) :
    IsPolymatroidFn (flowRankSub g C) := by
  refine isPolymatroidFn_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [flowRankSub_def, Finset.map_empty,
      (isFeasible_iff_flowRank_eq_work g (Finset.empty_subset S) hC).mp isFeasible_empty,
      work_empty]
  · intro A B hAB
    rw [flowRankSub_def, flowRankSub_def]
    exact flowRank_mono_of_subset g (Finset.map_subset_map.mpr hAB) (map_val_subset B) hC
  · rw [TauCeti.isSubmodular_def]
    intro A B
    rw [flowRankSub_def, flowRankSub_def, flowRankSub_def, flowRankSub_def,
      Finset.map_union, Finset.map_inter]
    exact flowRank_submod_of_subset g (map_val_subset A) (map_val_subset B) hC

/-- **Theorem 4 (`\label{thm:polymatroid}`, part 2)**: with integral deadlines and integral
processing times, `r(X)` takes natural-number values for every `X \subseteq S`. -/
theorem flowRank_nat_of_integral {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (hint : ∀ α ∈ S, (∃ n : ℕ, α.d = n) ∧ (∃ n : ℕ, α.p = n))
    {X : Finset Job} (hXS : X ⊆ S) {C : ℝ} (hC : work S < C) :
    ∃ n : ℕ, flowRank g X C = n := by
  rw [thresholdCutFormula g hXS hC]
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (thresholdCutVal g X)
  rw [hl, thresholdCutVal_def]
  have hd_nat : ∃ n : ℕ, g.d l = n := by
    by_cases hl0 : 0 < l.val
    · obtain ⟨β, hβS, hβd⟩ := g.surj l hl0
      obtain ⟨n, hn⟩ := (hint β hβS).1
      exact ⟨n, hβd ▸ hn⟩
    · have heq : l = 0 := Fin.ext (Nat.eq_zero_of_not_pos hl0)
      exact ⟨0, by simp [heq, g.d_zero]⟩
  have hsum_nat : ∀ F : Finset Job, F ⊆ S → ∃ n : ℕ, (∑ α ∈ F, α.p) = n := by
    intro F hFS
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert α F' hα ih =>
      obtain ⟨n₁, hn₁⟩ := (hint α (hFS (Finset.mem_insert_self α F'))).2
      obtain ⟨n₂, hn₂⟩ := ih (fun β hβ ↦ hFS (Finset.mem_insert_of_mem hβ))
      refine ⟨n₁ + n₂, ?_⟩
      rw [Finset.sum_insert hα, hn₂, hn₁, Nat.cast_add]
  obtain ⟨n₁, hn₁⟩ := hd_nat
  obtain ⟨n₂, hn₂⟩ := hsum_nat (X.filter (fun α ↦ g.d l < α.d))
    ((Finset.filter_subset _ X).trans hXS)
  exact ⟨n₁ + n₂, by rw [hn₂, hn₁, Nat.cast_add]⟩

private def liftSubset {S : Finset Job} {X : Finset Job} (hXS : X ⊆ S) : Finset ↥S :=
  X.attach.map ⟨fun x ↦ ⟨x.1, hXS x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma map_liftSubset {S : Finset Job} {X : Finset Job} (hXS : X ⊆ S) :
    (liftSubset hXS).map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
  ext α
  simp only [liftSubset, Finset.mem_map, Finset.mem_attach, true_and]
  refine ⟨?_, fun hα ↦ ⟨⟨α, hXS hα⟩, ⟨⟨α, hα⟩, rfl⟩, rfl⟩⟩
  rintro ⟨x, ⟨a, rfl⟩, hval⟩
  exact hval ▸ a.2

private lemma liftSubset_mono {S X Y : Finset Job} (hXY : X ⊆ Y) (hXS : X ⊆ S) (hYS : Y ⊆ S) :
    liftSubset hXS ⊆ liftSubset hYS := by
  intro x hx
  simp only [liftSubset, Finset.mem_map, Finset.mem_attach, true_and] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨⟨a.1, hXY a.2⟩, rfl⟩

/-- **Corollary 5 (`\label{cor:diminishing}`, part 1)**: diminishing marginal capacity
`r(Y \cup \{\alpha\}) - r(Y) \le r(X \cup \{\alpha\}) - r(X)` for `X \subseteq Y \subseteq S`
and `\alpha \in S \setminus Y`. -/
theorem flowRank_diminishing_marginal {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {X Y : Finset Job} (hXY : X ⊆ Y) (hYS : Y ⊆ S) {α : Job} (hα : α ∈ S \ Y)
    {C : ℝ} (hC : work S < C) :
    flowRank g (insert α Y) C - flowRank g Y C ≤
      flowRank g (insert α X) C - flowRank g X C := by
  have hαS : α ∈ S := (Finset.mem_sdiff.mp hα).1
  have hXS : X ⊆ S := hXY.trans hYS
  let e : ↥S := ⟨α, hαS⟩
  have hdim := (isPolymatroidFn_flowRank g hC).marginalReturn_le_of_subset
    (liftSubset_mono hXY hXS hYS) e
  rw [marginalReturn_def, marginalReturn_def, flowRankSub_def, flowRankSub_def,
    flowRankSub_def, flowRankSub_def, Finset.map_insert, Finset.map_insert,
    map_liftSubset hXS, map_liftSubset hYS] at hdim
  exact hdim

/-- **Corollary 5 (`\label{cor:diminishing}`, part 2)**: if `X \subseteq Y \subseteq S` are
feasible and `\alpha \in S \setminus Y` cannot be added to `X`, then `\alpha` cannot be added
to `Y`. -/
theorem not_isFeasible_insert_of_not_isFeasible_subset {S X Y : Finset Job}
    (hXY : X ⊆ Y) (hYS : Y ⊆ S) (hX : IsFeasible X) (hY : IsFeasible Y)
    {α : Job} (hα : α ∈ S \ Y) (hnotX : ¬ IsFeasible (insert α X)) :
    ¬ IsFeasible (insert α Y) := by
  intro hinsY
  obtain ⟨m, ⟨g⟩⟩ := exists_deadlineGrid S
  let C : ℝ := work S + 1
  have hC : work S < C := lt_add_one _
  have hαS : α ∈ S := (Finset.mem_sdiff.mp hα).1
  have hαY : α ∉ Y := (Finset.mem_sdiff.mp hα).2
  have hαX : α ∉ X := fun h ↦ hαY (hXY h)
  have hαXS : α ∈ S \ X := Finset.mem_sdiff.mpr ⟨hαS, hαX⟩
  have hXS : X ⊆ S := hXY.trans hYS
  have hinsXS : insert α X ⊆ S := Finset.insert_subset hαS hXS
  have hmargY : flowRank g (insert α Y) C - flowRank g Y C = α.p :=
    (isFeasible_insert_iff_flowRank_sub g hYS hY hα hC).mp hinsY
  have hdim := flowRank_diminishing_marginal g hXY hYS hα hC
  have hupper : flowRank g (insert α X) C - flowRank g X C ≤ α.p := by
    rw [(isFeasible_iff_flowRank_eq_work g hXS hC).mp hX, thresholdCutFormula g hinsXS hC]
    have h0 := Finset.inf'_le (thresholdCutVal g (insert α X)) (Finset.mem_univ (0 : Fin (m + 1)))
    rw [thresholdCutVal_def, g.d_zero, zero_add,
      Finset.filter_true_of_mem (fun β _ ↦ β.hd), ← work_def,
      work_insert_of_notMem hαX] at h0
    linarith
  have hmargX : flowRank g (insert α X) C - flowRank g X C = α.p := by linarith
  exact hnotX ((isFeasible_insert_iff_flowRank_sub g hXS hX hαXS hC).mpr hmargX)

/-- **Corollary 5 remark (`main.tex:1274–1277`)**: when every job has unit processing time
`1` and integral deadline, `r(X)` equals the maximum cardinality `rank X` of a feasible subset
of `X`. -/
theorem flowRank_eq_rank_of_unit_proc {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (hunit : ∀ α ∈ S, α.p = 1) (hint : ∀ α ∈ S, ∃ n : ℕ, α.d = n)
    {X : Finset Job} (hXS : X ⊆ S) {C : ℝ} (hC : work S < C) :
    flowRank g X C = (rank X : ℝ) := by
  have hwork_card : ∀ Z : Finset Job, Z ⊆ S → work Z = (Z.card : ℝ) := by
    intro Z hZS
    rw [work_def, Finset.sum_congr rfl fun α hα ↦ hunit α (hZS hα), Finset.sum_const, nsmul_eq_mul,
      mul_one]
  refine le_antisymm ?_ ?_
  · let Z : Finset Job := greedySeq X.toList
    have hZX : Z ⊆ X := (greedySeq_subset X.toList).trans (by simp)
    have hZS : Z ⊆ S := hZX.trans hXS
    have hZfeas : IsFeasible Z := isFeasible_greedySeq X.toList
    have hZle_rank : (Z.card : ℝ) ≤ (rank X : ℝ) :=
      Nat.cast_le.mpr (card_le_rank (mem_feasibleSubsets_iff.mpr ⟨hZX, hZfeas⟩))
    by_cases hZX_eq : Z = X
    · calc flowRank g X C = flowRank g Z C := by rw [hZX_eq]
        _ = work Z := (isFeasible_iff_flowRank_eq_work g hZS hC).mp hZfeas
        _ = (Z.card : ℝ) := hwork_card Z hZS
        _ ≤ (rank X : ℝ) := hZle_rank
    · have hex : ∃ α ∈ X, α ∉ Z := by
        by_contra! hall
        exact hZX_eq (Finset.Subset.antisymm hZX hall)
      have hsched : IsSchedule X X.toList :=
        isSchedule_iff_perm_toList.mpr (List.Perm.refl _)
      have hnot_ins : ∀ α ∈ X \ Z, ¬ IsFeasible (insert α Z) := by
        intro α hα hins
        have hαX : α ∈ X := (Finset.mem_sdiff.mp hα).1
        have hαZ : α ∉ Z := (Finset.mem_sdiff.mp hα).2
        have heq := eq_of_greedySeq_subset_of_isFeasible hsched
          (Finset.subset_insert α Z) (Finset.insert_subset hαX hZX) hins
        have hmem : α ∈ Z := by
          change α ∈ greedySeq X.toList
          rw [heq]
          exact Finset.mem_insert_self α Z
        exact hαZ hmem
      have hgap_nat : ∀ d : ℝ, (∃ n : ℕ, d = n) → 0 ≤ gap Z d → ∃ n : ℕ, gap Z d = n := by
        rintro d ⟨nd, rfl⟩ hnonneg
        have hwb_nat : ∃ nw : ℕ, workBefore Z (nd : ℝ) = nw := by
          rw [workBefore_def, Finset.sum_congr rfl fun α hα ↦
            hunit α (hZS (Finset.mem_filter.mp hα).1), Finset.sum_const, nsmul_eq_mul, mul_one]
          exact ⟨_, rfl⟩
        obtain ⟨nw, hnw⟩ := hwb_nat
        rw [gap_def, hnw] at hnonneg ⊢
        have hle_nat : nw ≤ nd := Nat.cast_le.mp (sub_nonneg.mp hnonneg)
        exact ⟨nd - nw, by rw [Nat.cast_sub hle_nat]⟩
      have hex_zero : ∀ α ∈ X \ Z, ∃ d : ℝ, α.d ≤ d ∧ (∃ n : ℕ, d = n) ∧ gap Z d = 0 := by
        intro α hα
        have hαX : α ∈ X := (Finset.mem_sdiff.mp hα).1
        have hαZ : α ∉ Z := (Finset.mem_sdiff.mp hα).2
        have hlt1 : slackAt Z α.d < 1 := by
          rw [← hunit α (hXS hαX)]
          exact not_le.mp ((isFeasible_insert_iff_slackAt hZfeas hαZ).not.mp (hnot_ins α hα))
        have hnonneg : 0 ≤ slackAt Z α.d := slackAt_nonneg_of_isFeasible hZfeas α.hd
        rcases exists_eq_slackAt Z α.d with h | ⟨γ, hγZ, hdγ, h⟩
        · obtain ⟨n, hn⟩ := hgap_nat α.d (hint α (hXS hαX)) (h ▸ hnonneg)
          rw [h, hn] at hlt1
          have hn0 : n = 0 :=
            Nat.lt_one_iff.mp (Nat.cast_lt.mp (by simpa using hlt1 : (n : ℝ) < (1 : ℕ)))
          exact ⟨α.d, le_rfl, hint α (hXS hαX), by rw [hn, hn0, Nat.cast_zero]⟩
        · obtain ⟨n, hn⟩ := hgap_nat γ.d (hint γ (hZS hγZ)) (h ▸ hnonneg)
          rw [h, hn] at hlt1
          have hn0 : n = 0 :=
            Nat.lt_one_iff.mp (Nat.cast_lt.mp (by simpa using hlt1 : (n : ℝ) < (1 : ℕ)))
          exact ⟨γ.d, hdγ, hint γ (hZS hγZ), by rw [hn, hn0, Nat.cast_zero]⟩
      let S_d : Finset ℝ := insert 0 (S.image Job.d)
      let Cand : Finset ℝ := S_d.filter (fun d ↦ gap Z d = 0 ∧ ∀ α ∈ X \ Z, α.d ≤ d)
      have hCand_ne : Cand.Nonempty := by
        obtain ⟨α₀, hα₀X, hα₀Z⟩ := hex
        let f_d : Job → ℝ := fun α ↦
          if hα : α ∈ X \ Z then Classical.choose (hex_zero α hα) else 0
        have hXZ_ne : (X \ Z).Nonempty := ⟨α₀, Finset.mem_sdiff.mpr ⟨hα₀X, hα₀Z⟩⟩
        obtain ⟨αMax, hαMax_mem, hαMax_ge⟩ := (X \ Z).exists_max_image f_d hXZ_ne
        have hspec := Classical.choose_spec (hex_zero αMax hαMax_mem)
        let dStar : ℝ := Classical.choose (hex_zero αMax hαMax_mem)
        have hdStar_f : f_d αMax = dStar := by
          dsimp [f_d]
          split_ifs
          rfl
        have hdStar_mem : dStar ∈ S_d := by
          have hwb_dStar : workBefore Z dStar = dStar := by
            linarith [gap_def Z dStar, hspec.2.2]
          by_cases hd0 : dStar = 0
          · exact Finset.mem_insert.mpr (Or.inl hd0)
          · have hd_pos : 0 < dStar := (αMax.hd.trans_le hspec.1)
            have hfilt_ne : (Z.filter (fun γ ↦ γ.d ≤ dStar)).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hwb0 : workBefore Z dStar = 0 := by
                rw [workBefore_def]
                change ∑ γ ∈ Z.filter (fun γ ↦ γ.d ≤ dStar), γ.p = 0
                rw [hemp, Finset.sum_empty]
              linarith
            obtain ⟨γMax, hγMax_mem, hγMax_ge⟩ :=
              (Z.filter (fun γ ↦ γ.d ≤ dStar)).exists_max_image Job.d hfilt_ne
            have hγ_eq : γMax.d = dStar := by
              have hle1 : γMax.d ≤ dStar := (Finset.mem_filter.mp hγMax_mem).2
              have hfilt_eq : Z.filter (fun γ ↦ γ.d ≤ γMax.d) =
                  Z.filter (fun γ ↦ γ.d ≤ dStar) := by
                ext γ
                simp only [Finset.mem_filter]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hle1⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨h1, hγMax_ge γ (Finset.mem_filter.mpr ⟨h1, h2⟩)⟩⟩
              have hgap_γ := (feasibleGap Z).2 hZfeas γMax.d γMax.hd
              rw [gap_def, workBefore_def, hfilt_eq, ← workBefore_def, hwb_dStar] at hgap_γ
              linarith
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
              ⟨γMax, hZS (Finset.mem_filter.mp hγMax_mem).1, hγ_eq⟩))
        refine ⟨dStar, Finset.mem_filter.mpr ⟨hdStar_mem, hspec.2.2, fun β hβ ↦ ?_⟩⟩
        have hβ_spec := Classical.choose_spec (hex_zero β hβ)
        have hβ_le : f_d β ≤ f_d αMax := hαMax_ge β hβ
        have hβ_f : f_d β = Classical.choose (hex_zero β hβ) := by
          dsimp [f_d]
          split_ifs
          rfl
        rw [hβ_f, hdStar_f] at hβ_le
        exact hβ_spec.1.trans hβ_le
      obtain ⟨dStar, hCand⟩ := hCand_ne
      obtain ⟨hdStar_Sd, hgap0, hall_le⟩ := Finset.mem_filter.mp hCand
      obtain ⟨lStar, hlStar⟩ : ∃ l : Fin (m + 1), g.d l = dStar := by
        rcases Finset.mem_insert.mp hdStar_Sd with rfl | himg
        · exact ⟨0, g.d_zero⟩
        · obtain ⟨β, hβS, hβd⟩ := Finset.mem_image.mp himg
          obtain ⟨l, _, hld⟩ := g.mem_range β hβS
          exact ⟨l, hld.symm.trans hβd⟩
      have hfilt_eq : X.filter (fun α ↦ g.d lStar < α.d) = Z.filter (fun α ↦ g.d lStar < α.d) := by
        ext α
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hαX, hlt⟩ ↦ ⟨?_, hlt⟩, fun ⟨hαZ, hlt⟩ ↦ ⟨hZX hαZ, hlt⟩⟩
        by_contra hαZ
        have hle := hall_le α (Finset.mem_sdiff.mpr ⟨hαX, hαZ⟩)
        linarith
      rw [thresholdCutFormula g hXS hC]
      refine (Finset.inf'_le _ (Finset.mem_univ lStar)).trans ?_
      rw [thresholdCutVal_def, hfilt_eq, hlStar]
      have hwb_eq : dStar = workBefore Z dStar := by
        have hg0 := hgap0
        rw [gap_def] at hg0
        linarith
      calc dStar + ∑ α ∈ Z.filter (fun α ↦ dStar < α.d), α.p
          = workBefore Z dStar + ∑ α ∈ Z.filter (fun α ↦ dStar < α.d), α.p :=
              congrArg (· + ∑ α ∈ Z.filter (fun α ↦ dStar < α.d), α.p) hwb_eq
        _ = work Z := (work_eq_workBefore_add_gt Z dStar).symm
        _ = (Z.card : ℝ) := hwork_card Z hZS
        _ ≤ (rank X : ℝ) := hZle_rank
  · obtain ⟨Z, hZsub, hZcard⟩ := exists_feasible_card_eq_rank X
    rw [mem_feasibleSubsets_iff] at hZsub
    have hZS : Z ⊆ S := hZsub.1.trans hXS
    rw [← hZcard, ← hwork_card Z hZS, ← (isFeasible_iff_flowRank_eq_work g hZS hC).mp hZsub.2]
    exact flowRank_mono_of_subset g hZsub.1 hXS hC

/-! ### 6. Fractional Optimization over the Scheduling Polymatroid (Section 6.3) -/

/-- **Corollary 7 (`\label{cor:poly-greedy}`, part 1)**: for `C > \mathrm{work}(S)`, nonnegative
weights `w : \↥S \to \mathbb{R}`, and any ordering `\pi : \mathrm{Fin}\,|S| \simeq \↥S` with
`w_{\pi(0)} \ge \dots \ge w_{\pi(|S|-1)}`, Edmonds' greedy vector `x = \mathrm{greedyVec}(r, \pi)`
lies in `P(r)` and maximizes `\sum_{\alpha \in S} w_\alpha y_\alpha` over `P(r)`. -/
theorem polymatroid_greedy_optimal {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m) {C : ℝ}
    (hC : work S < C) {w : ↥S → ℝ} (hw : ∀ α : ↥S, 0 ≤ w α) (π : Fin S.card ≃ ↥S)
    (hπ : Antitone (w ∘ π)) :
    greedyVec (flowRankSub g C) π ∈ polymatroid (flowRankSub g C) ∧
      ∀ y ∈ polymatroid (flowRankSub g C),
        ∑ α : ↥S, w α * y α ≤ ∑ α : ↥S, w α * greedyVec (flowRankSub g C) π α :=
  (isPolymatroidFn_flowRank g hC).edmonds_greedy_polymatroid hw hπ

/-- **Corollary 7 (`\label{cor:poly-greedy}`, part 2)**: with integral deadlines and integral
processing times, every coordinate of the greedy maximizer `x = \mathrm{greedyVec}(r, \pi)` is
an integer. -/
theorem polymatroid_greedy_integral {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (hint : ∀ α ∈ S, (∃ n : ℕ, α.d = n) ∧ (∃ n : ℕ, α.p = n))
    {C : ℝ} (hC : work S < C) (π : Fin S.card ≃ ↥S) (α : ↥S) :
    ∃ z : ℤ, greedyVec (flowRankSub g C) π α = z := by
  rw [greedyVec_apply, marginalReturn_def, flowRankSub_def, flowRankSub_def]
  let U : Finset ↥S := chainPrefix π (π.symm α).castSucc
  obtain ⟨n₁, hn₁⟩ := flowRank_nat_of_integral g hint
    (map_val_subset (insert α U)) hC
  obtain ⟨n₂, hn₂⟩ := flowRank_nat_of_integral g hint
    (map_val_subset U) hC
  refine ⟨(n₁ : ℤ) - (n₂ : ℤ), ?_⟩
  change flowRank g ((insert α U).map ⟨Subtype.val, Subtype.val_injective⟩) C -
    flowRank g (U.map ⟨Subtype.val, Subtype.val_injective⟩) C = _
  rw [hn₁, hn₂, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

end Papers.arxiv_2607_16347
