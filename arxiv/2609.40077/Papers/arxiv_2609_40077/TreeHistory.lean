module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.GraphMinor.TreeAttachment
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growing Tree Histories, Simple Graphs, Degrees, and Leaf Counts

This module formalizes the labelled growing-tree state space from Section 2 of Gałązka and
Wdowicka, *Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`), linking
arrival histories to canonical `Mathlib` and `PaperLib` simple-graph tree and leaf APIs.

## Main declarations

* `Papers.arxiv_2609_40077.TreeHistory`: finite-horizon labelled tree-growth history space.
* `Papers.arxiv_2609_40077.initHistory`, `Papers.arxiv_2609_40077.extendHistory`,
  `Papers.arxiv_2609_40077.prevHistory`, `Papers.arxiv_2609_40077.lastParent`,
  `Papers.arxiv_2609_40077.truncateHistory`, `Papers.arxiv_2609_40077.treeHistorySuccEquiv`:
  history constructors, projections, and step equivalences.
* `Papers.arxiv_2609_40077.treeGraph`, `Papers.arxiv_2609_40077.isTree_treeGraph`,
  `Papers.arxiv_2609_40077.treeGraph_degree_eq_deg`,
  `Papers.arxiv_2609_40077.treeGraph_degree_eq_one_iff_deg_eq_one`,
  `Papers.arxiv_2609_40077.card_filter_treeGraph_degree_eq_one`: bridge to
  `SimpleGraph.IsTree` and `SimpleGraph.degree`.
* `Papers.arxiv_2609_40077.deg`, `Papers.arxiv_2609_40077.sum_deg`,
  `Papers.arxiv_2609_40077.leafCount`, `Papers.arxiv_2609_40077.sumSqDeg`: ordinary degrees,
  handshake sum `2(t - 1)`, leaf counts `L_t`, and degree-square sums `S_t`.

## Source correspondence

* `\label{sec:model}` (Section 2): `TreeHistory`, `initHistory`, `extendHistory`, `treeGraph`,
  `isTree_treeGraph`, `deg`, `deg_pos`, `deg_lt`, `sum_deg`, `leafCount`.
* `\label{sec:calibration}` (Section 5), `\label{sec:learning}` (Section 6.1): `leafCount`,
  `leafCount_init`, `leafCount_extendHistory`, `leafCount_le`.
* `\label{lem:degree-moments}` (Section 7.2): `sumSqDeg`, `sumSqDeg_init`, `sumSqDeg_extendHistory`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Tree histories, constructors, projections, and equivalences -/

/-- An observed labelled tree-growth history at vertex count `t`. For `t ≤ 2`, the process starts
from the seed edge `{0, 1}` on two vertices; at each transition `s + 2 → s + 3`, vertex `s + 2`
arrives with an edge to a parent in `Fin (s + 2)`. -/
@[expose] def TreeHistory : ℕ → Type
  | 0 => PUnit.{1}
  | 1 => PUnit.{1}
  | 2 => PUnit.{1}
  | s + 3 => TreeHistory (s + 2) × Fin (s + 2)

/-- Every finite-time tree history space `TreeHistory t` has decidable equality. -/
instance instDecidableEqTreeHistory : ∀ (t : ℕ), DecidableEq (TreeHistory t)
  | 0 => inferInstanceAs (DecidableEq PUnit.{1})
  | 1 => inferInstanceAs (DecidableEq PUnit.{1})
  | 2 => inferInstanceAs (DecidableEq PUnit.{1})
  | s + 3 =>
    have := instDecidableEqTreeHistory (s + 2)
    inferInstanceAs (DecidableEq (TreeHistory (s + 2) × Fin (s + 2)))

/-- Every finite-time tree history space `TreeHistory t` is finite. -/
instance instFintypeTreeHistory : ∀ (t : ℕ), Fintype (TreeHistory t)
  | 0 => inferInstanceAs (Fintype PUnit.{1})
  | 1 => inferInstanceAs (Fintype PUnit.{1})
  | 2 => inferInstanceAs (Fintype PUnit.{1})
  | s + 3 =>
    have := instFintypeTreeHistory (s + 2)
    have := instDecidableEqTreeHistory (s + 2)
    inferInstanceAs (Fintype (TreeHistory (s + 2) × Fin (s + 2)))

/-- Canonical default history in `TreeHistory t`, obtained by attaching each arrival to `0`. -/
def defaultTreeHistory : ∀ (t : ℕ), TreeHistory t
  | 0 => PUnit.unit
  | 1 => PUnit.unit
  | 2 => PUnit.unit
  | s + 3 => (defaultTreeHistory (s + 2), ⟨0, Nat.succ_pos _⟩)

/-- Every finite-time tree history space `TreeHistory t` is inhabited. -/
instance instInhabitedTreeHistory (t : ℕ) : Inhabited (TreeHistory t) :=
  ⟨defaultTreeHistory t⟩

/-- The initial two-vertex seed tree history at time `2`. -/
@[expose] def initHistory : TreeHistory 2 := PUnit.unit

/-- `TreeHistory 2` has a unique element `initHistory`. -/
instance instUniqueTreeHistoryTwo : Unique (TreeHistory 2) where
  default := initHistory
  uniq x := by cases x; unfold initHistory; rfl

theorem treeHistory_two_eq_initHistory (h : TreeHistory 2) : h = initHistory :=
  Subsingleton.elim h initHistory

/-- Extend a tree history at time `t` by attaching the new vertex `t` to parent `p : Fin t`. -/
@[expose] def extendHistory : ∀ {t : ℕ}, TreeHistory t → Fin t → TreeHistory (t + 1)
  | 0, _, p => p.elim0
  | 1, _, _ => PUnit.unit
  | 2, h, p => (h, p)
  | _ + 3, h, p => (h, p)

/-- Drop the final arrival at step `t → t + 1` to recover the time-`t` prefix history. -/
@[expose] def prevHistory : ∀ {t : ℕ}, TreeHistory (t + 1) → TreeHistory t
  | 0, _ => PUnit.unit
  | 1, _ => PUnit.unit
  | 2, h => h.1
  | _ + 3, h => h.1

/-- Extract the parent chosen at step `t → t + 1` for `2 ≤ t`. -/
@[expose] def lastParent : ∀ {t : ℕ}, 2 ≤ t → TreeHistory (t + 1) → Fin t
  | 0, ht, _ => (Nat.not_succ_le_zero 1 ht).elim
  | 1, ht, _ => (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
  | 2, _, h => h.2
  | _ + 3, _, h => h.2

@[simp]
theorem prevHistory_extendHistory {t : ℕ} (h : TreeHistory t) (p : Fin t) :
    prevHistory (extendHistory h p) = h := by
  cases t with
  | zero => exact p.elim0
  | succ t => cases t with
    | zero => rfl
    | succ t => cases t <;> rfl

@[simp]
theorem lastParent_extendHistory {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (p : Fin t) :
    lastParent ht (extendHistory h p) = p := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
    | succ t => cases t <;> rfl

@[simp]
theorem extendHistory_prevHistory_lastParent {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory (t + 1)) :
    extendHistory (prevHistory h) (lastParent ht h) = h := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
    | succ t => cases t <;> rfl

/-- Equivalence splitting a tree history at time `t + 1` (for `2 ≤ t`) into its time-`t` prefix
history and the parent chosen at step `t → t + 1`. -/
def treeHistorySuccEquiv {t : ℕ} (ht : 2 ≤ t) : TreeHistory (t + 1) ≃ TreeHistory t × Fin t where
  toFun h := (prevHistory h, lastParent ht h)
  invFun hp := extendHistory hp.1 hp.2
  left_inv h := extendHistory_prevHistory_lastParent ht h
  right_inv hp := by ext <;> simp

theorem treeHistorySuccEquiv_apply {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory (t + 1)) :
    treeHistorySuccEquiv ht h = (prevHistory h, lastParent ht h) := by
  unfold treeHistorySuccEquiv; rfl

@[simp]
theorem treeHistorySuccEquiv_extendHistory {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t)
    (p : Fin t) : treeHistorySuccEquiv ht (extendHistory h p) = (h, p) := by
  simp [treeHistorySuccEquiv_apply]

@[simp]
theorem treeHistorySuccEquiv_symm_apply {t : ℕ} (ht : 2 ≤ t) (hp : TreeHistory t × Fin t) :
    (treeHistorySuccEquiv ht).symm hp = extendHistory hp.1 hp.2 := by
  unfold treeHistorySuccEquiv; rfl

/-- Recursion principle on `TreeHistory t` for `2 ≤ t`, peeling off the latest attachment. -/
def treeHistoryRec {motive : ∀ {t : ℕ}, TreeHistory t → Sort*}
    (base : motive initHistory)
    (step : ∀ {t : ℕ} (_ : 2 ≤ t) (h : TreeHistory t) (p : Fin t),
      motive h → motive (extendHistory h p)) :
    ∀ {t : ℕ} (_ : 2 ≤ t) (h : TreeHistory t), motive h
  | 0, ht, _ => (Nat.not_succ_le_zero 1 ht).elim
  | 1, ht, _ => (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
  | 2, _, h => Subsingleton.elim initHistory h ▸ base
  | s + 3, _, h =>
    have ht : 2 ≤ s + 2 := by omega
    have ih := treeHistoryRec base step ht (prevHistory h)
    (extendHistory_prevHistory_lastParent ht h) ▸
      step ht (prevHistory h) (lastParent ht h) ih

/-- Extract the prefix history at time `k ≤ t` from a tree history at time `t`. -/
def truncateHistory (k : ℕ) : ∀ {t : ℕ}, k ≤ t → TreeHistory t → TreeHistory k
  | t, hkt, h =>
    if hEq : k = t then hEq ▸ h
    else match t with
      | 0 => (hEq (Nat.le_zero.mp hkt)).elim
      | _ + 1 => truncateHistory k (Nat.le_of_lt_succ (lt_of_le_of_ne hkt hEq)) (prevHistory h)

@[simp]
theorem truncateHistory_rfl {t : ℕ} (h : TreeHistory t) :
    truncateHistory t le_rfl h = h := by unfold truncateHistory; simp

@[simp]
theorem truncateHistory_eq_self {k t : ℕ} (hkt : k ≤ t) (hEq : k = t) (h : TreeHistory t) :
    truncateHistory k hkt h = hEq ▸ h := by subst hEq; exact truncateHistory_rfl h

@[simp]
theorem truncateHistory_extendHistory {k t : ℕ} (hkt : k ≤ t) (h : TreeHistory t) (p : Fin t) :
    truncateHistory k (Nat.le_succ_of_le hkt) (extendHistory h p) = truncateHistory k hkt h := by
  have hne : k ≠ t + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hkt)
  conv_lhs => unfold truncateHistory
  simp [hne]

@[simp]
theorem truncateHistory_two {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    truncateHistory 2 ht h = initHistory :=
  Subsingleton.elim _ _

/-! ### 2. Underlying simple graph, tree structure, degrees, and leaves -/

/-- Extend a simple graph on `Fin m` to `Fin (m + 1)` by attaching the newborn vertex
`Fin.last m` to `p.castSucc`. -/
@[expose] def extendTreeGraph {m : ℕ} (G : SimpleGraph (Fin m)) (p : Fin m) :
    SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    Fin.lastCases
      (Fin.lastCases False (fun v' ↦ v' = p) v)
      (fun u' ↦ Fin.lastCases (u' = p) (fun v' ↦ G.Adj u' v') v)
      u
  symm := ⟨fun u v h ↦ by
    induction u using Fin.lastCases with
    | last => induction v using Fin.lastCases with
      | last => simp at h
      | cast v' => simpa using h
    | cast u' => induction v using Fin.lastCases with
      | last => simpa using h
      | cast v' => simp only [Fin.lastCases_castSucc] at h ⊢; exact G.symm.symm u' v' h⟩
  loopless := ⟨fun u h ↦ by
    induction u using Fin.lastCases with
    | last => simp at h
    | cast u' => simp only [Fin.lastCases_castSucc] at h; exact G.loopless.irrefl u' h⟩

theorem extendTreeGraph_adj_def {m : ℕ} (G : SimpleGraph (Fin m)) (p : Fin m)
    (u v : Fin (m + 1)) :
    (extendTreeGraph G p).Adj u v =
      Fin.lastCases
        (Fin.lastCases False (fun v' ↦ v' = p) v)
        (fun u' ↦ Fin.lastCases (u' = p) (fun v' ↦ G.Adj u' v') v)
        u := by
  unfold extendTreeGraph; rfl

theorem extendTreeGraph_adj_last_last {m : ℕ} (G : SimpleGraph (Fin m)) (p : Fin m) :
    ¬ (extendTreeGraph G p).Adj (Fin.last m) (Fin.last m) := by
  rw [extendTreeGraph_adj_def]; simp

@[simp]
theorem extendTreeGraph_adj_last_castSucc {m : ℕ} (G : SimpleGraph (Fin m)) (p v' : Fin m) :
    (extendTreeGraph G p).Adj (Fin.last m) v'.castSucc ↔ v' = p := by
  rw [extendTreeGraph_adj_def]; simp

@[simp]
theorem extendTreeGraph_adj_castSucc_last {m : ℕ} (G : SimpleGraph (Fin m)) (p u' : Fin m) :
    (extendTreeGraph G p).Adj u'.castSucc (Fin.last m) ↔ u' = p := by
  rw [extendTreeGraph_adj_def]; simp

@[simp]
theorem extendTreeGraph_adj_castSucc_castSucc {m : ℕ} (G : SimpleGraph (Fin m))
    (p u' v' : Fin m) :
    (extendTreeGraph G p).Adj u'.castSucc v'.castSucc ↔ G.Adj u' v' := by
  rw [extendTreeGraph_adj_def]; simp

/-- Decidable adjacency for `extendTreeGraph` whenever the base graph has decidable adjacency. -/
instance instDecidableRelExtendTreeGraphAdj {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (p : Fin m) : DecidableRel (extendTreeGraph G p).Adj :=
  fun u v ↦ by
    rw [extendTreeGraph_adj_def]
    induction u using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      induction v using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact inferInstance
      | cast v' => rw [Fin.lastCases_castSucc]; exact inferInstance
    | cast u' =>
      rw [Fin.lastCases_castSucc]
      induction v using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact inferInstance
      | cast v' => rw [Fin.lastCases_castSucc]; exact inferInstance

/-- Graph isomorphism identifying `extendTreeGraph G p` with the canonical `PaperLib`
tree-attachment graph `SimpleGraph.attachTree G (⊥ : SimpleGraph PUnit.{1}) p PUnit.unit`. -/
def extendTreeGraphIsoAttachTree {m : ℕ} (G : SimpleGraph (Fin m)) (p : Fin m) :
    extendTreeGraph G p ≃g SimpleGraph.attachTree G (⊥ : SimpleGraph PUnit.{1}) p PUnit.unit where
  toFun := Fin.lastCases (Sum.inr PUnit.unit) Sum.inl
  invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
  left_inv u := by induction u using Fin.lastCases <;> simp
  right_inv x := by rcases x with u | ⟨⟩ <;> simp
  map_rel_iff' {u v} := by
    induction u using Fin.lastCases <;> induction v using Fin.lastCases <;>
      simp [SimpleGraph.attachTree_adj]

/-- Extending a tree on `Fin m` by attaching a new leaf at `Fin.last m` to `p` produces a
`SimpleGraph.IsTree`. -/
theorem isTree_extendTreeGraph {m : ℕ} {G : SimpleGraph (Fin m)} (hG : G.IsTree) (p : Fin m) :
    (extendTreeGraph G p).IsTree :=
  (extendTreeGraphIsoAttachTree G p).isTree_iff.mpr
    (SimpleGraph.isTree_attachTree hG SimpleGraph.IsTree.of_subsingleton p PUnit.unit)

/-- The labelled tree simple graph on `Fin t` generated by a tree history `h : TreeHistory t`. -/
@[expose] def treeGraph : ∀ {t : ℕ}, TreeHistory t → SimpleGraph (Fin t)
  | 0, _ => ⊥
  | 1, _ => ⊥
  | 2, _ => ⊤
  | _ + 3, (h, p) => extendTreeGraph (treeGraph h) p

/-- Decidable adjacency for `treeGraph h`. -/
instance instDecidableRelTreeGraphAdj : ∀ {t : ℕ} (h : TreeHistory t),
    DecidableRel (treeGraph h).Adj
  | 0, _ => fun _ _ ↦ inferInstanceAs (Decidable False)
  | 1, _ => fun _ _ ↦ inferInstanceAs (Decidable False)
  | 2, _ => fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
  | _ + 3, (h, p) =>
    have := instDecidableRelTreeGraphAdj h
    instDecidableRelExtendTreeGraphAdj (treeGraph h) p

theorem treeGraph_initHistory : treeGraph initHistory = (⊤ : SimpleGraph (Fin 2)) := by
  rfl

@[simp]
theorem treeGraph_two (h : TreeHistory 2) : treeGraph h = (⊤ : SimpleGraph (Fin 2)) := by
  rw [treeHistory_two_eq_initHistory h]; exact treeGraph_initHistory

@[simp]
theorem treeGraph_extendHistory {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (p : Fin t) :
    treeGraph (extendHistory h p) = extendTreeGraph (treeGraph h) p := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
    | succ t => cases t <;> rfl

/-- The initial two-vertex seed graph `treeGraph initHistory = ⊤` on `Fin 2` is a tree. -/
theorem isTree_initHistory : (treeGraph initHistory).IsTree := by
  let iso :
      (⊤ : SimpleGraph (Fin 2)) ≃g
        SimpleGraph.attachTree (⊥ : SimpleGraph PUnit.{1}) (⊥ : SimpleGraph PUnit.{1})
          PUnit.unit PUnit.unit :=
    { toFun := fun i ↦ if i = 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> simp [SimpleGraph.attachTree_adj] }
  rw [treeGraph_initHistory, iso.isTree_iff]
  exact SimpleGraph.isTree_attachTree SimpleGraph.IsTree.of_subsingleton
    SimpleGraph.IsTree.of_subsingleton PUnit.unit PUnit.unit

/-- Every tree history `h : TreeHistory t` with `1 ≤ t` induces a `SimpleGraph.IsTree` on
`Fin t`. -/
theorem isTree_treeGraph {t : ℕ} (ht : 1 ≤ t) (h : TreeHistory t) : (treeGraph h).IsTree := by
  cases t with
  | zero => omega
  | succ t => cases t with
    | zero =>
      have heq : treeGraph h = (⊥ : SimpleGraph (Fin 1)) := by rfl
      rw [heq]
      have : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      exact SimpleGraph.IsTree.of_subsingleton
    | succ t =>
      refine treeHistoryRec (motive := fun {s} hs ↦ (treeGraph hs).IsTree)
        isTree_initHistory ?_ (by omega) h
      intro s hs h' p ih
      rw [treeGraph_extendHistory hs]
      exact isTree_extendTreeGraph ih p

/-- Ordinary vertex degree `d_t(v)` of vertex `v : Fin t` in a tree history `h : TreeHistory t`. -/
def deg : ∀ {t : ℕ}, TreeHistory t → Fin t → ℕ
  | 0, _, v => v.elim0
  | 1, _, _ => 0
  | 2, _, _ => 1
  | _ + 3, (h, p), v => Fin.lastCases 1 (fun u ↦ deg h u + if u = p then 1 else 0) v

theorem deg_initHistory (v : Fin 2) : deg initHistory v = 1 := by
  rfl

@[simp] theorem deg_two (h : TreeHistory 2) (v : Fin 2) : deg h v = 1 := by
  rw [treeHistory_two_eq_initHistory h]; exact deg_initHistory v

@[simp]
theorem deg_extendHistory_last {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (p : Fin t) :
    deg (extendHistory h p) (Fin.last t) = 1 := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
    | succ t => cases t with
      | zero => exact @Fin.lastCases_last 2 (fun _ ↦ ℕ) 1 _
      | succ s => exact @Fin.lastCases_last (s + 3) (fun _ ↦ ℕ) 1 _

@[simp]
theorem deg_extendHistory_castSucc {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (p u : Fin t) :
    deg (extendHistory h p) u.castSucc = deg h u + if u = p then 1 else 0 := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
    | succ t => cases t with
      | zero => exact @Fin.lastCases_castSucc 2 (fun _ ↦ ℕ) 1 _ u
      | succ s => exact @Fin.lastCases_castSucc (s + 3) (fun _ ↦ ℕ) 1 _ u

/-- Neighbor finset of `Fin.last m` in `extendTreeGraph G p` is `{p.castSucc}`. -/
private lemma neighborFinset_extendTreeGraph_last {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (p : Fin m) :
    (extendTreeGraph G p).neighborFinset (Fin.last m) = {p.castSucc} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  induction v using Fin.lastCases with
  | last =>
    simp [Fin.castSucc_lt_last p |>.ne.symm]
  | cast v' =>
    simp [Fin.castSucc_inj]

private lemma degree_extendTreeGraph_last {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (p : Fin m) :
    (extendTreeGraph G p).degree (Fin.last m) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_extendTreeGraph_last,
    Finset.card_singleton]

private lemma degree_extendTreeGraph_castSucc {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (p u : Fin m) :
    (extendTreeGraph G p).degree u.castSucc = G.degree u + if u = p then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnot : Fin.last m ∉ (G.neighborFinset u).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _; exact (Fin.castSucc_lt_last x).ne
  have hset :
      (extendTreeGraph G p).neighborFinset u.castSucc =
        if u = p then insert (Fin.last m) ((G.neighborFinset u).map Fin.castSuccEmb)
        else (G.neighborFinset u).map Fin.castSuccEmb := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    induction v using Fin.lastCases with
    | last =>
      by_cases hup : u = p
      · simp [hup]
      · simp [hup, hnot]
    | cast v' =>
      by_cases hup : u = p
      · simp [hup]
      · simp [hup]
  rw [hset]
  split_ifs with hup
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  · rw [Finset.card_map, add_zero]

private lemma degree_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by
  subst hG
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext x; simp only [SimpleGraph.mem_neighborFinset]

/-- The simple-graph degree of vertex `v` in `treeGraph h` coincides with `deg h v`. -/
theorem treeGraph_degree_eq_deg {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (v : Fin t) :
    (treeGraph h).degree v = deg h v := by
  refine treeHistoryRec (motive := fun {s} hs ↦ ∀ w : Fin s, (treeGraph hs).degree w = deg hs w)
    (fun w ↦ ?_) (fun {s} hs h' p ih w ↦ ?_) ht h v
  · rw [degree_eq_of_eq treeGraph_initHistory w, deg_initHistory]
    fin_cases w <;> decide
  · rw [degree_eq_of_eq (treeGraph_extendHistory hs h' p) w]
    induction w using Fin.lastCases with
    | last =>
      rw [deg_extendHistory_last hs, degree_extendTreeGraph_last]
    | cast u =>
      rw [deg_extendHistory_castSucc hs, degree_extendTreeGraph_castSucc, ih u]

/-- A vertex `v` has degree `1` in `treeGraph h` if and only if `deg h v = 1`. -/
theorem treeGraph_degree_eq_one_iff_deg_eq_one {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t)
    (v : Fin t) : (treeGraph h).degree v = 1 ↔ deg h v = 1 := by
  rw [treeGraph_degree_eq_deg ht h v]

/-- Every vertex in a tree history at time `t ≥ 2` has ordinary degree at least `1`. -/
theorem deg_pos {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (v : Fin t) : 1 ≤ deg h v := by
  refine treeHistoryRec (motive := fun {s} hs ↦ ∀ w : Fin s, 1 ≤ deg hs w)
    (fun w ↦ by simp) (fun {s} hs h' p ih w ↦ ?_) ht h v
  induction w using Fin.lastCases with
  | last => simp [hs]
  | cast u =>
    rw [deg_extendHistory_castSucc hs]
    exact le_trans (ih u) (Nat.le_add_right _ _)

/-- Every vertex in a tree history at time `t ≥ 2` has ordinary degree strictly less than `t`. -/
theorem deg_lt {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (v : Fin t) : deg h v < t := by
  refine treeHistoryRec (motive := fun {s} hs ↦ ∀ w : Fin s, deg hs w < s)
    (fun w ↦ by change 1 < 2; simp) (fun {s} hs h' p ih w ↦ ?_) ht h v
  induction w using Fin.lastCases with
  | last => rw [deg_extendHistory_last hs]; omega
  | cast u =>
    rw [deg_extendHistory_castSucc hs]
    have hu := ih u
    split_ifs <;> omega

/-- The sum of vertex degrees in any tree history at time `t ≥ 2` is `2 (t - 1)`. -/
theorem sum_deg {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    ∑ v : Fin t, deg h v = 2 * (t - 1) := by
  refine treeHistoryRec (motive := fun {s} hs ↦ ∑ w : Fin s, deg hs w = 2 * (s - 1))
    (by rw [Fin.sum_univ_two]; simp) (fun {s} hs h' p ih ↦ ?_) ht h
  rw [Fin.sum_univ_castSucc, deg_extendHistory_last hs]
  have hpt : ∀ u : Fin s, deg (extendHistory h' p) u.castSucc =
      deg h' u + if u = p then 1 else 0 := fun u ↦ deg_extendHistory_castSucc hs h' p u
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

/-- Number of leaves `L_t` (degree-one vertices) in a tree history `h : TreeHistory t`. -/
def leafCount {t : ℕ} (h : TreeHistory t) : ℕ :=
  (Finset.univ.filter (fun v : Fin t ↦ deg h v = 1)).card

theorem leafCount_def {t : ℕ} (h : TreeHistory t) :
    leafCount h = (Finset.univ.filter (fun v : Fin t ↦ deg h v = 1)).card := by
  unfold leafCount; rfl

/-- The finset of degree-one vertices in `treeGraph h` equals the degree-one vertices under
`deg h`. -/
theorem treeGraph_degree_eq_one_finset {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    Finset.univ.filter (fun v : Fin t ↦ (treeGraph h).degree v = 1) =
      Finset.univ.filter (fun v : Fin t ↦ deg h v = 1) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, treeGraph_degree_eq_deg ht h v]

/-- The number of degree-one vertices in `treeGraph h` equals `leafCount h`. -/
theorem card_filter_treeGraph_degree_eq_one {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    (Finset.univ.filter (fun v : Fin t ↦ (treeGraph h).degree v = 1)).card = leafCount h := by
  rw [treeGraph_degree_eq_one_finset ht h, leafCount_def]

/-- Sum of squared vertex degrees `S_t = ∑_v d_t(v)^2` in a tree history `h : TreeHistory t`. -/
def sumSqDeg {t : ℕ} (h : TreeHistory t) : ℕ := ∑ v : Fin t, (deg h v) ^ 2

theorem sumSqDeg_def {t : ℕ} (h : TreeHistory t) :
    sumSqDeg h = ∑ v : Fin t, (deg h v) ^ 2 := by
  unfold sumSqDeg; rfl

/-- The initial two-vertex tree has `2` leaves. -/
theorem leafCount_init : leafCount initHistory = 2 := by
  rw [leafCount_def, Finset.card_filter, Fin.sum_univ_two]
  simp

@[simp] theorem leafCount_two (h : TreeHistory 2) : leafCount h = 2 := by
  rw [treeHistory_two_eq_initHistory h]; exact leafCount_init

/-- Exact natural-number recurrence for the leaf count after attaching a new vertex to `p`. -/
theorem leafCount_extendHistory_add {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (p : Fin t) :
    leafCount (extendHistory h p) + (if deg h p = 1 then 1 else 0) = leafCount h + 1 := by
  simp only [leafCount_def, Finset.card_filter]
  rw [Fin.sum_univ_castSucc, deg_extendHistory_last ht,
    ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  have hpoint : ∀ u : Fin t,
      (if deg (extendHistory h p) u.castSucc = 1 then 1 else 0) +
        (if u = p then (if deg h p = 1 then 1 else 0) else 0) =
      if deg h u = 1 then 1 else 0 := by
    intro u
    rw [deg_extendHistory_castSucc ht]
    by_cases hup : u = p
    · subst hup
      have hpos : 1 ≤ deg h u := deg_pos ht h u
      have hne : deg h u + 1 ≠ 1 := by omega
      simp only [↓reduceIte, hne]
      by_cases hdeg : deg h u = 1 <;> simp [hdeg]
    · simp [hup]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin t)) = Finset.univ)
    (fun u _ ↦ hpoint u)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  omega

/-- Pathwise leaf-count update identity `L_{t+1} = L_t + 1 - 1_{d_t(p) = 1}`. -/
theorem leafCount_extendHistory {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (p : Fin t) :
    (leafCount (extendHistory h p) : ℝ) =
      (leafCount h : ℝ) + 1 - if deg h p = 1 then 1 else 0 := by
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (leafCount_extendHistory_add ht h p)
  push_cast at hnat
  have hite : ((if deg h p = 1 then (1 : ℕ) else 0 : ℕ) : ℝ) =
      if deg h p = 1 then (1 : ℝ) else 0 := by split_ifs <;> simp
  linarith

/-- Every tree history on `t ≥ 3` vertices has at most `t - 1` leaves. -/
theorem leafCount_le {t : ℕ} (ht : 3 ≤ t) (h : TreeHistory t) : leafCount h ≤ t - 1 := by
  rcases Nat.exists_eq_add_of_le' ht with ⟨s, rfl⟩
  clear ht
  induction s with
  | zero =>
    have h2 : 2 ≤ 2 := le_rfl
    rw [← extendHistory_prevHistory_lastParent h2 h]
    have hstep := leafCount_extendHistory_add h2 (prevHistory h) (lastParent h2 h)
    have hinit : leafCount (prevHistory h) = 2 := leafCount_two _
    have hdeg : deg (prevHistory h) (lastParent h2 h) = 1 := deg_two _ _
    rw [hinit, hdeg, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at hstep
    omega
  | succ s ih =>
    have hs : 2 ≤ s + 3 := by omega
    rw [← extendHistory_prevHistory_lastParent hs h]
    have hstep := leafCount_extendHistory_add hs (prevHistory h) (lastParent hs h)
    have hih := ih (prevHistory h)
    omega

/-- Every tree history on `t ≥ 2` vertices has at least `2` leaves. -/
theorem two_le_leafCount {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) : 2 ≤ leafCount h := by
  refine treeHistoryRec (motive := fun {s} hs ↦ 2 ≤ leafCount hs) (by simp) ?_ ht h
  intro s hs h' p ih
  have hstep := leafCount_extendHistory_add hs h' p
  split_ifs at hstep <;> omega

/-- The initial two-vertex tree has degree-square sum `2`. -/
theorem sumSqDeg_init : sumSqDeg initHistory = 2 := by
  rw [sumSqDeg_def, Fin.sum_univ_two]
  simp

@[simp] theorem sumSqDeg_two (h : TreeHistory 2) : sumSqDeg h = 2 := by
  rw [treeHistory_two_eq_initHistory h]; exact sumSqDeg_init

/-- Pathwise update identity `S_{t+1} = S_t + 2 d_t(p) + 2` for the sum of squared degrees. -/
theorem sumSqDeg_extendHistory {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) (p : Fin t) :
    sumSqDeg (extendHistory h p) = sumSqDeg h + 2 * deg h p + 2 := by
  rw [sumSqDeg_def, sumSqDeg_def, Fin.sum_univ_castSucc, deg_extendHistory_last ht]
  have hpoint : ∀ u : Fin t,
      (deg (extendHistory h p) u.castSucc) ^ 2 =
        (deg h u) ^ 2 + if u = p then 2 * deg h p + 1 else 0 := by
    intro u
    rw [deg_extendHistory_castSucc ht]
    by_cases hup : u = p
    · subst hup; simp only [↓reduceIte]; ring
    · simp [hup]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p]
  simp only [Finset.mem_univ, ↓reduceIte]
  omega

end Papers.arxiv_2609_40077

end
