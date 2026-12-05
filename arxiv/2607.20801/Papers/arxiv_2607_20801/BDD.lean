module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced Ordered Binary Decision Diagrams and Semiring Weighted Model Counting

Formalizes the complemented-edge Binary Decision Diagram (`BDD`) representation (`§4.1`),
Boolean evaluation, orderedness (`IsOrderedAbove`, `IsOrderedBDD`), and semiring-parametric
weighted model counting (`wmc`, `§4.2`), including the multilinear polynomial expansion theorem
and semiring-homomorphism naturality (`§5.2`).

## Main declarations

- `Papers.arxiv_2607_20801.BDD`: complemented-edge BDD reference (`bddTrue`, `bddFalse`,
  `bddRef`, `bddComp`).
- `Papers.arxiv_2607_20801.BDDNode`, `Papers.arxiv_2607_20801.BDDManager`: unique-table nodes
  and well-formed acyclic manager (`IsValidMgr`).
- `Papers.arxiv_2607_20801.bddNot`, `Papers.arxiv_2607_20801.mkNode`,
  `Papers.arxiv_2607_20801.mkVar`: BDD constructors and complemented-edge negation.
- `Papers.arxiv_2607_20801.wmc`: semiring-parametric weighted model count.
- `Papers.arxiv_2607_20801.wmc_eq_sum_assignments`: multilinear polynomial expansion over
  all Boolean assignments for ordered BDDs.
- `Papers.arxiv_2607_20801.map_wmc`: commutation of `wmc` with any semiring homomorphism.

## Source correspondence

- `pearl.tex` §4, §4.1 (`The BDD Representation`), §4.2
  (`\label{sec:wmc}`, weighted model counting), and §5.2 (`\label{sec:ad}`, multilinearity).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-- Identifier of a BDD node in the manager unique table. -/
abbrev NodeId := ℕ

/-- Label of a Boolean decision variable in a BDD. -/
abbrev VarLabel := ℕ

/-- Complemented-edge Binary Decision Diagram reference (`§4.1`). -/
inductive BDD where
  | bddTrue : BDD
  | bddFalse : BDD
  | bddRef (id : NodeId) : BDD
  | bddComp (id : NodeId) : BDD
  deriving DecidableEq, Repr

/-- Internal decision node branching on variable `bddVar` with low (`false`) and high (`true`)
children (`§4.1`). -/
structure BDDNode where
  /-- Decision variable label tested at this node. -/
  bddVar : VarLabel
  /-- Child BDD taken when `bddVar` evaluates to `false`. -/
  bddLow : BDD
  /-- Child BDD taken when `bddVar` evaluates to `true`. -/
  bddHigh : BDD
  deriving DecidableEq, Repr

/-- Unique-table store of BDD nodes indexed by `NodeId`. -/
abbrev BDDManager := List BDDNode

/-- $\mathcal{O}(1)$ complemented-edge negation (`§4.1`). -/
def bddNot : BDD → BDD
  | .bddTrue => .bddFalse
  | .bddFalse => .bddTrue
  | .bddRef id => .bddComp id
  | .bddComp id => .bddRef id

theorem bddNot_def (b : BDD) :
    bddNot b = match b with
      | .bddTrue => .bddFalse
      | .bddFalse => .bddTrue
      | .bddRef id => .bddComp id
      | .bddComp id => .bddRef id := by
  cases b <;> rfl

@[simp]
theorem bddNot_bddTrue : bddNot .bddTrue = .bddFalse := by rfl

@[simp]
theorem bddNot_bddFalse : bddNot .bddFalse = .bddTrue := by rfl

@[simp]
theorem bddNot_bddRef (id : NodeId) : bddNot (.bddRef id) = .bddComp id := by rfl

@[simp]
theorem bddNot_bddComp (id : NodeId) : bddNot (.bddComp id) = .bddRef id := by rfl

@[simp]
theorem bddNot_bddNot (b : BDD) : bddNot (bddNot b) = b := by
  cases b <;> rfl

/-- Check whether every node ID referenced by `b` is strictly bounded by `bound`. -/
@[expose]
def BDD.allRefsLt (bound : ℕ) : BDD → Bool
  | .bddTrue => true
  | .bddFalse => true
  | .bddRef id => decide (id < bound)
  | .bddComp id => decide (id < bound)

@[simp]
theorem BDD.allRefsLt_bddNot (bound : ℕ) (b : BDD) :
    (bddNot b).allRefsLt bound = b.allRefsLt bound := by
  cases b <;> rfl

@[simp]
theorem BDD.allRefsLt_bddTrue (bound : ℕ) : BDD.bddTrue.allRefsLt bound = true := by rfl

@[simp]
theorem BDD.allRefsLt_bddFalse (bound : ℕ) : BDD.bddFalse.allRefsLt bound = true := by rfl

@[simp]
theorem BDD.allRefsLt_bddRef (bound : ℕ) (id : NodeId) :
    (BDD.bddRef id).allRefsLt bound = decide (id < bound) := by rfl

@[simp]
theorem BDD.allRefsLt_bddComp (bound : ℕ) (id : NodeId) :
    (BDD.bddComp id).allRefsLt bound = decide (id < bound) := by rfl

theorem BDD.allRefsLt_mono {m n : ℕ} (hmn : m ≤ n) {b : BDD}
    (hb : b.allRefsLt m = true) : b.allRefsLt n = true := by
  cases b with
  | bddTrue | bddFalse => rfl
  | bddRef id | bddComp id =>
    simp only [BDD.allRefsLt, decide_eq_true_eq] at hb ⊢
    exact Nat.lt_of_lt_of_le hb hmn

/-- Acyclicity / topological well-formedness of a `BDDManager`: node `i` references only
nodes with index `< i`. -/
@[expose]
def IsValidMgr (mgr : BDDManager) : Prop :=
  ∀ (i : ℕ) (hi : i < mgr.length),
    (mgr[i]).bddLow.allRefsLt i = true ∧ (mgr[i]).bddHigh.allRefsLt i = true

/-- Empty manager is well-formed. -/
theorem isValidMgr_nil : IsValidMgr [] := by
  intro i hi
  simp at hi

/-- Appending a node referencing existing indices `< mgr.length` preserves `IsValidMgr`. -/
theorem isValidMgr_append {mgr : BDDManager} (hmgr : IsValidMgr mgr) (nd : BDDNode)
    (hlo : nd.bddLow.allRefsLt mgr.length = true)
    (hhi : nd.bddHigh.allRefsLt mgr.length = true) :
    IsValidMgr (mgr ++ [nd]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < mgr.length
  · have hget : (mgr ++ [nd])[i] = mgr[i] := List.getElem_append_left hil
    simp only [hget]
    exact hmgr i hil
  · have hieq : i = mgr.length := by omega
    subst hieq
    have hget : (mgr ++ [nd])[mgr.length] = nd := by simp
    simp only [hget]
    exact ⟨hlo, hhi⟩

/-- Single step of bottom-up Boolean evaluation on an accumulated node truth table. -/
private def evalBDDWithTable (tbl : List Bool) : BDD → Bool
  | .bddTrue => true
  | .bddFalse => false
  | .bddRef id => tbl[id]?.getD false
  | .bddComp id => !(tbl[id]?.getD false)

/-- Bottom-up Boolean evaluation table for all nodes in `mgr` under assignment `env`. -/
def evalTable (mgr : BDDManager) (env : VarLabel → Bool) : List Bool :=
  mgr.foldl (fun acc nd ↦
    acc ++ [if env nd.bddVar then evalBDDWithTable acc nd.bddHigh
            else evalBDDWithTable acc nd.bddLow]) []

/-- Evaluate a `BDD` under variable assignment `env : VarLabel → Bool`. -/
def evalBDD (mgr : BDDManager) (b : BDD) (env : VarLabel → Bool) : Bool :=
  evalBDDWithTable (evalTable mgr env) b

@[simp]
theorem evalBDD_bddTrue (mgr : BDDManager) (env : VarLabel → Bool) :
    evalBDD mgr .bddTrue env = true := by
  simp [evalBDD, evalBDDWithTable]

@[simp]
theorem evalBDD_bddFalse (mgr : BDDManager) (env : VarLabel → Bool) :
    evalBDD mgr .bddFalse env = false := by
  simp [evalBDD, evalBDDWithTable]

@[simp]
theorem evalBDD_bddNot (mgr : BDDManager) (b : BDD) (env : VarLabel → Bool) :
    evalBDD mgr (bddNot b) env = !(evalBDD mgr b env) := by
  cases b <;> simp [bddNot, evalBDD, evalBDDWithTable]

private lemma evalTable_append (mgr : BDDManager) (nd : BDDNode) (env : VarLabel → Bool) :
    evalTable (mgr ++ [nd]) env =
      evalTable mgr env ++
        [if env nd.bddVar then evalBDDWithTable (evalTable mgr env) nd.bddHigh
         else evalBDDWithTable (evalTable mgr env) nd.bddLow] := by
  simp [evalTable, List.foldl_append]

private lemma evalTable_length (mgr : BDDManager) (env : VarLabel → Bool) :
    (evalTable mgr env).length = mgr.length := by
  induction mgr using List.reverseRecOn with
  | nil => simp [evalTable]
  | append_singleton mgr nd ih =>
    rw [evalTable_append, List.length_append, List.length_singleton, ih,
      List.length_append, List.length_singleton]

private lemma evalBDDWithTable_append (tbl extra : List Bool) {b : BDD}
    (hb : b.allRefsLt tbl.length = true) :
    evalBDDWithTable (tbl ++ extra) b = evalBDDWithTable tbl b := by
  cases b with
  | bddTrue | bddFalse => rfl
  | bddRef id | bddComp id =>
    simp only [BDD.allRefsLt, decide_eq_true_eq] at hb
    simp [evalBDDWithTable, List.getElem?_append_left hb]

/-- Appending a node preserves `evalBDD` for any BDD referencing existing nodes. -/
theorem evalBDD_append {mgr : BDDManager} (nd : BDDNode) {b : BDD}
    (hb : b.allRefsLt mgr.length = true) (env : VarLabel → Bool) :
    evalBDD (mgr ++ [nd]) b env = evalBDD mgr b env := by
  unfold evalBDD
  rw [evalTable_append]
  apply evalBDDWithTable_append
  rwa [evalTable_length]

private lemma isValidMgr_dropLast {mgr : BDDManager} {nd : BDDNode}
    (hmgr : IsValidMgr (mgr ++ [nd])) : IsValidMgr mgr := by
  intro i hi
  have hi' : i < (mgr ++ [nd]).length := Nat.lt_trans hi (by simp)
  have h := hmgr i hi'
  have hget : (mgr ++ [nd])[i]'hi' = mgr[i] := List.getElem_append_left hi
  simpa only [hget] using h

private lemma ref_unfold_of_lt {α : Type*} (ref : NodeId → BDD)
    (href : ∀ (n : ℕ) (id : NodeId), id < n → (ref id).allRefsLt n = true)
    (f : BDDManager → BDD → α) (step : BDDNode → BDDManager → α)
    (happend : ∀ (mgr : BDDManager) (nd : BDDNode) (b : BDD),
      b.allRefsLt mgr.length = true → f (mgr ++ [nd]) b = f mgr b)
    (hstep_append : ∀ (mgr : BDDManager) (nd x : BDDNode),
      x.bddLow.allRefsLt mgr.length = true → x.bddHigh.allRefsLt mgr.length = true →
      step x (mgr ++ [nd]) = step x mgr)
    (hlast : ∀ (mgr : BDDManager) (nd : BDDNode),
      nd.bddLow.allRefsLt mgr.length = true → nd.bddHigh.allRefsLt mgr.length = true →
      f (mgr ++ [nd]) (ref mgr.length) = step nd mgr)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr) {id : NodeId} (hid : id < mgr.length) :
    f mgr (ref id) = step (mgr[id]) mgr := by
  induction mgr using List.reverseRecOn generalizing id with
  | nil => simp at hid
  | append_singleton mgr nd ih =>
    have hmgr_prev := isValidMgr_dropLast hmgr
    rw [List.length_append, List.length_singleton] at hid
    by_cases hid' : id < mgr.length
    · have hget : (mgr ++ [nd])[id] = mgr[id] := List.getElem_append_left hid'
      have ⟨hlo, hhi⟩ := hmgr_prev id hid'
      simp only [hget]
      rw [happend mgr nd _ (href mgr.length id hid'),
          hstep_append mgr nd (mgr[id])
            (BDD.allRefsLt_mono (Nat.le_of_lt hid') hlo)
            (BDD.allRefsLt_mono (Nat.le_of_lt hid') hhi)]
      exact ih hmgr_prev hid'
    · have hieq : id = mgr.length := Nat.eq_of_lt_succ_of_not_lt hid hid'
      subst hieq
      have hget : (mgr ++ [nd])[mgr.length] = nd := by simp
      have ⟨hlo, hhi⟩ := hmgr mgr.length (by simp)
      have hlo' : nd.bddLow.allRefsLt mgr.length = true := by simpa only [hget] using hlo
      have hhi' : nd.bddHigh.allRefsLt mgr.length = true := by simpa only [hget] using hhi
      simp only [hget]
      rw [hstep_append mgr nd nd hlo' hhi']
      exact hlast mgr nd hlo' hhi'

/-- Unfolding lemma for `evalBDD` on a valid node reference `id < mgr.length`. -/
theorem evalBDD_bddRef_of_lt {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    {id : NodeId} (hid : id < mgr.length) (env : VarLabel → Bool) :
    evalBDD mgr (.bddRef id) env =
      if env (mgr[id]).bddVar then evalBDD mgr (mgr[id]).bddHigh env
      else evalBDD mgr (mgr[id]).bddLow env := by
  refine ref_unfold_of_lt .bddRef (fun _ _ h ↦ by simp [BDD.allRefsLt, h])
    (fun m b ↦ evalBDD m b env)
    (fun nd m ↦ if env nd.bddVar then evalBDD m nd.bddHigh env else evalBDD m nd.bddLow env)
    (fun m nd _ hb ↦ evalBDD_append nd hb env)
    (fun m nd x hlo hhi ↦ by rw [evalBDD_append nd hhi, evalBDD_append nd hlo])
    (fun m nd _ _ ↦ ?_) hmgr hid
  simp only [evalBDD, evalBDDWithTable, evalTable_append]
  rw [List.getElem?_append_right (by rw [evalTable_length]), evalTable_length, Nat.sub_self]
  simp

/-- Allocate a fresh BDD node `(v, lo, hi)` in the manager. -/
def mkNode (mgr : BDDManager) (v : VarLabel) (lo hi : BDD) : BDD × BDDManager :=
  if lo = hi then
    (lo, mgr)
  else
    (.bddRef mgr.length, mgr ++ [⟨v, lo, hi⟩])

theorem mkNode_def (mgr : BDDManager) (v : VarLabel) (lo hi : BDD) :
    mkNode mgr v lo hi =
      if lo = hi then (lo, mgr) else (.bddRef mgr.length, mgr ++ [⟨v, lo, hi⟩]) := by rfl

theorem mkNode_allRefsLt {mgr : BDDManager} {v : VarLabel} {lo hi : BDD}
    (hlo : lo.allRefsLt mgr.length = true) :
    (mkNode mgr v lo hi).1.allRefsLt (mkNode mgr v lo hi).2.length = true := by
  unfold mkNode
  split_ifs with heq
  · exact hlo
  · simp [BDD.allRefsLt]

theorem mkNode_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr) (v : VarLabel)
    {lo hi : BDD} (hlo : lo.allRefsLt mgr.length = true) (hhi : hi.allRefsLt mgr.length = true) :
    IsValidMgr (mkNode mgr v lo hi).2 := by
  unfold mkNode
  split_ifs with heq
  · exact hmgr
  · exact isValidMgr_append hmgr ⟨v, lo, hi⟩ hlo hhi

theorem evalBDD_mkNode {mgr : BDDManager} (hmgr : IsValidMgr mgr) (v : VarLabel)
    {lo hi : BDD} (hlo : lo.allRefsLt mgr.length = true) (hhi : hi.allRefsLt mgr.length = true)
    (env : VarLabel → Bool) :
    evalBDD (mkNode mgr v lo hi).2 (mkNode mgr v lo hi).1 env =
      if env v then evalBDD mgr hi env else evalBDD mgr lo env := by
  by_cases heq : lo = hi
  · subst heq
    simp [mkNode]
  · simp only [mkNode, heq, ↓reduceIte]
    let nd : BDDNode := ⟨v, lo, hi⟩
    have hmgr' := isValidMgr_append hmgr nd hlo hhi
    have hid : mgr.length < (mgr ++ [nd]).length := by simp
    rw [evalBDD_bddRef_of_lt hmgr' hid]
    have hget : (mgr ++ [nd])[mgr.length] = nd := by simp
    simp only [hget, nd]
    rw [evalBDD_append _ hhi, evalBDD_append _ hlo]

theorem mkNode_length_ge (mgr : BDDManager) (v : VarLabel) (lo hi : BDD) :
    mgr.length ≤ (mkNode mgr v lo hi).2.length := by
  unfold mkNode
  split_ifs <;> simp

theorem evalBDD_mkNode_other (mgr : BDDManager) (v : VarLabel) (lo hi : BDD)
    {b : BDD} (hb : b.allRefsLt mgr.length = true) (env : VarLabel → Bool) :
    evalBDD (mkNode mgr v lo hi).2 b env = evalBDD mgr b env := by
  unfold mkNode
  split_ifs
  · rfl
  · exact evalBDD_append _ hb env

/-- Create a single-variable BDD testing variable `v`. -/
def mkVar (mgr : BDDManager) (v : VarLabel) : BDD × BDDManager :=
  mkNode mgr v .bddFalse .bddTrue

theorem mkVar_def (mgr : BDDManager) (v : VarLabel) :
    mkVar mgr v = mkNode mgr v .bddFalse .bddTrue := by rfl

theorem mkVar_allRefsLt (mgr : BDDManager) (v : VarLabel) :
    (mkVar mgr v).1.allRefsLt (mkVar mgr v).2.length = true :=
  mkNode_allRefsLt rfl

theorem mkVar_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr) (v : VarLabel) :
    IsValidMgr (mkVar mgr v).2 :=
  mkNode_isValidMgr hmgr v rfl rfl

theorem evalBDD_mkVar {mgr : BDDManager} (hmgr : IsValidMgr mgr) (v : VarLabel)
    (env : VarLabel → Bool) :
    evalBDD (mkVar mgr v).2 (mkVar mgr v).1 env = env v := by
  rw [mkVar, evalBDD_mkNode hmgr v rfl rfl]
  simp

/-- Structural node-index bound used for induction over BDD references. -/
def BDD.boundIdx : BDD → ℕ
  | .bddTrue => 0
  | .bddFalse => 0
  | .bddRef id => id + 1
  | .bddComp id => id + 1

theorem BDD.boundIdx_def (b : BDD) :
    b.boundIdx = match b with
      | .bddTrue => 0
      | .bddFalse => 0
      | .bddRef id => id + 1
      | .bddComp id => id + 1 := by
  cases b <;> rfl

private lemma boundIdx_low_lt {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    {id : NodeId} (hid : id < mgr.length) :
    (mgr[id]).bddLow.boundIdx < id + 1 := by
  have ⟨hlo_lt, _⟩ := hmgr id hid
  cases h : (mgr[id]).bddLow with
  | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
  | bddRef cid | bddComp cid =>
    simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hlo_lt
    simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hlo_lt

private lemma boundIdx_high_lt {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    {id : NodeId} (hid : id < mgr.length) :
    (mgr[id]).bddHigh.boundIdx < id + 1 := by
  have ⟨_, hhi_lt⟩ := hmgr id hid
  cases h : (mgr[id]).bddHigh with
  | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
  | bddRef cid | bddComp cid =>
    simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hhi_lt
    simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hhi_lt

/-- Variable-ordering invariant for a BDD with all variable labels in `[minVar, maxVar)`
(`§4.1`). -/
def IsOrderedAbove (mgr : BDDManager) (hmgr : IsValidMgr mgr)
    (minVar maxVar : ℕ) : BDD → Prop
  | .bddTrue => True
  | .bddFalse => True
  | .bddRef id =>
    ∃ (hid : id < mgr.length),
      minVar ≤ (mgr[id]).bddVar ∧ (mgr[id]).bddVar < maxVar ∧
      IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddLow ∧
      IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddHigh
  | .bddComp id =>
    ∃ (hid : id < mgr.length),
      minVar ≤ (mgr[id]).bddVar ∧ (mgr[id]).bddVar < maxVar ∧
      IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddLow ∧
      IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddHigh
termination_by b => b.boundIdx
decreasing_by
  all_goals
    have ⟨hlo, hhi⟩ := hmgr id hid
    cases hchild : (mgr[id]).bddLow <;> cases hchild2 : (mgr[id]).bddHigh <;>
      simp_all [BDD.allRefsLt, BDD.boundIdx]

/-- An ordered BDD on variables `0, ..., numVars - 1` (`§4.1`). -/
@[expose]
def IsOrderedBDD (mgr : BDDManager) (hmgr : IsValidMgr mgr) (numVars : ℕ) (b : BDD) : Prop :=
  IsOrderedAbove mgr hmgr 0 numVars b

theorem isOrderedBDD_iff {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {numVars : ℕ} {b : BDD} :
    IsOrderedBDD mgr hmgr numVars b ↔ IsOrderedAbove mgr hmgr 0 numVars b := by rfl

theorem isOrderedBDD_of_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {numVars : ℕ} {b : BDD} (h : IsOrderedAbove mgr hmgr 0 numVars b) :
    IsOrderedBDD mgr hmgr numVars b := h

theorem isOrderedAbove_of_isOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {numVars : ℕ} {b : BDD} (h : IsOrderedBDD mgr hmgr numVars b) :
    IsOrderedAbove mgr hmgr 0 numVars b := h

@[simp]
theorem isOrderedAbove_bddTrue (mgr : BDDManager) (hmgr : IsValidMgr mgr)
    (minVar maxVar : ℕ) : IsOrderedAbove mgr hmgr minVar maxVar .bddTrue := by
  rw [IsOrderedAbove.eq_def]; trivial

@[simp]
theorem isOrderedAbove_bddFalse (mgr : BDDManager) (hmgr : IsValidMgr mgr)
    (minVar maxVar : ℕ) : IsOrderedAbove mgr hmgr minVar maxVar .bddFalse := by
  rw [IsOrderedAbove.eq_def]; trivial

theorem isOrderedAbove_bddRef_iff (mgr : BDDManager) (hmgr : IsValidMgr mgr)
    (minVar maxVar : ℕ) (id : NodeId) :
    IsOrderedAbove mgr hmgr minVar maxVar (.bddRef id) ↔
      ∃ (hid : id < mgr.length),
        minVar ≤ (mgr[id]).bddVar ∧ (mgr[id]).bddVar < maxVar ∧
        IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddLow ∧
        IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddHigh := by
  rw [IsOrderedAbove.eq_def]

theorem isOrderedAbove_bddComp_iff (mgr : BDDManager) (hmgr : IsValidMgr mgr)
    (minVar maxVar : ℕ) (id : NodeId) :
    IsOrderedAbove mgr hmgr minVar maxVar (.bddComp id) ↔
      ∃ (hid : id < mgr.length),
        minVar ≤ (mgr[id]).bddVar ∧ (mgr[id]).bddVar < maxVar ∧
        IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddLow ∧
        IsOrderedAbove mgr hmgr ((mgr[id]).bddVar + 1) maxVar (mgr[id]).bddHigh := by
  rw [IsOrderedAbove.eq_def]

@[simp]
theorem isOrderedBDD_bddTrue (mgr : BDDManager) (hmgr : IsValidMgr mgr) (numVars : ℕ) :
    IsOrderedBDD mgr hmgr numVars .bddTrue :=
  isOrderedBDD_of_isOrderedAbove (isOrderedAbove_bddTrue mgr hmgr 0 numVars)

@[simp]
theorem isOrderedBDD_bddFalse (mgr : BDDManager) (hmgr : IsValidMgr mgr) (numVars : ℕ) :
    IsOrderedBDD mgr hmgr numVars .bddFalse :=
  isOrderedBDD_of_isOrderedAbove (isOrderedAbove_bddFalse mgr hmgr 0 numVars)

/-- An ordered BDD depends only on variables in `[minVar, maxVar)`. -/
theorem evalBDD_congr_of_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {minVar maxVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar maxVar b)
    {env₁ env₂ : VarLabel → Bool} (henv : ∀ v, minVar ≤ v → v < maxVar → env₁ v = env₂ v) :
    evalBDD mgr b env₁ = evalBDD mgr b env₂ := by
  generalize hk : b.boundIdx = k
  induction k using Nat.strong_induction_on generalizing b minVar with
  | ind k ih =>
    cases b with
    | bddTrue => rfl
    | bddFalse => rfl
    | bddRef id =>
      simp only [BDD.boundIdx] at hk
      subst hk
      rw [IsOrderedAbove.eq_def] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [evalBDD_bddRef_of_lt hmgr hid, evalBDD_bddRef_of_lt hmgr hid, henv _ hmin hmax]
      have ⟨hlo_lt, hhi_lt⟩ := hmgr id hid
      have hlo_b : (mgr[id]).bddLow.boundIdx < id + 1 := by
        cases h : (mgr[id]).bddLow with
        | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hlo_lt
          simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hlo_lt
      have hhi_b : (mgr[id]).bddHigh.boundIdx < id + 1 := by
        cases h : (mgr[id]).bddHigh with
        | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hhi_lt
          simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hhi_lt
      rw [ih _ hlo_b hlo (fun v hv1 hv2 ↦ henv v (by omega) hv2) rfl,
          ih _ hhi_b hhi (fun v hv1 hv2 ↦ henv v (by omega) hv2) rfl]
    | bddComp id =>
      simp only [BDD.boundIdx] at hk
      subst hk
      rw [IsOrderedAbove.eq_def] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      have hcomp1 : evalBDD mgr (.bddComp id) env₁ = !(evalBDD mgr (.bddRef id) env₁) := by
        simp [evalBDD, evalBDDWithTable]
      have hcomp2 : evalBDD mgr (.bddComp id) env₂ = !(evalBDD mgr (.bddRef id) env₂) := by
        simp [evalBDD, evalBDDWithTable]
      rw [hcomp1, hcomp2, evalBDD_bddRef_of_lt hmgr hid, evalBDD_bddRef_of_lt hmgr hid,
        henv _ hmin hmax]
      have ⟨hlo_lt, hhi_lt⟩ := hmgr id hid
      have hlo_b : (mgr[id]).bddLow.boundIdx < id + 1 := by
        cases h : (mgr[id]).bddLow with
        | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hlo_lt
          simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hlo_lt
      have hhi_b : (mgr[id]).bddHigh.boundIdx < id + 1 := by
        cases h : (mgr[id]).bddHigh with
        | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hhi_lt
          simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hhi_lt
      rw [ih _ hlo_b hlo (fun v hv1 hv2 ↦ henv v (by omega) hv2) rfl,
          ih _ hhi_b hhi (fun v hv1 hv2 ↦ henv v (by omega) hv2) rfl]

/-- Variable weight assignment in a commutative semiring `S`: `(w⊥_v, w⊤_v)` for `false` and
`true` branches of variable `v` (`§4.2`). -/
abbrev SemiringWeights (S : Type*) := VarLabel → S × S

private def wmcWithTable {S : Type*} [CommSemiring S] (tbl : List (S × S)) : BDD → S × S
  | .bddTrue => (1, 0)
  | .bddFalse => (0, 1)
  | .bddRef id => tbl[id]?.getD (0, 1)
  | .bddComp id =>
    let p := tbl[id]?.getD (0, 1)
    (p.2, p.1)

/-- Bottom-up dual-channel weighted model count table `(WMC(node), WMC(¬node))` over any
commutative semiring `S` (`§4.2`). -/
def wmcTable {S : Type*} [CommSemiring S] (w : SemiringWeights S) (mgr : BDDManager) :
    List (S × S) :=
  mgr.foldl (fun acc nd ↦
    let lo := wmcWithTable acc nd.bddLow
    let hi := wmcWithTable acc nd.bddHigh
    let w0 := (w nd.bddVar).1
    let w1 := (w nd.bddVar).2
    acc ++ [(w0 * lo.1 + w1 * hi.1, w0 * lo.2 + w1 * hi.2)]) []

/-- Weighted model count `WMC(b)` of a `BDD` over any commutative semiring `S` (`§4.2`). -/
def wmc {S : Type*} [CommSemiring S] (w : SemiringWeights S) (mgr : BDDManager)
    (b : BDD) : S :=
  (wmcWithTable (wmcTable w mgr) b).1

@[simp]
theorem wmc_bddTrue {S : Type*} [CommSemiring S] (w : SemiringWeights S) (mgr : BDDManager) :
    wmc w mgr .bddTrue = 1 := by
  simp [wmc, wmcWithTable]

@[simp]
theorem wmc_bddFalse {S : Type*} [CommSemiring S] (w : SemiringWeights S) (mgr : BDDManager) :
    wmc w mgr .bddFalse = 0 := by
  simp [wmc, wmcWithTable]

private lemma wmcTable_append {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) (nd : BDDNode) :
    wmcTable w (mgr ++ [nd]) =
      wmcTable w mgr ++
        [((w nd.bddVar).1 * (wmcWithTable (wmcTable w mgr) nd.bddLow).1 +
          (w nd.bddVar).2 * (wmcWithTable (wmcTable w mgr) nd.bddHigh).1,
          (w nd.bddVar).1 * (wmcWithTable (wmcTable w mgr) nd.bddLow).2 +
          (w nd.bddVar).2 * (wmcWithTable (wmcTable w mgr) nd.bddHigh).2)] := by
  simp [wmcTable, List.foldl_append]

private lemma wmcTable_length {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) :
    (wmcTable w mgr).length = mgr.length := by
  induction mgr using List.reverseRecOn with
  | nil => simp [wmcTable]
  | append_singleton mgr nd ih =>
    rw [wmcTable_append, List.length_append, List.length_singleton, ih,
      List.length_append, List.length_singleton]

private lemma wmcWithTable_append {S : Type*} [CommSemiring S] (tbl extra : List (S × S))
    {b : BDD} (hb : b.allRefsLt tbl.length = true) :
    wmcWithTable (tbl ++ extra) b = wmcWithTable tbl b := by
  cases b with
  | bddTrue | bddFalse => rfl
  | bddRef id | bddComp id =>
    simp only [BDD.allRefsLt, decide_eq_true_eq] at hb
    simp [wmcWithTable, List.getElem?_append_left hb]

/-- Appending a node preserves `wmc` for any BDD referencing existing nodes. -/
theorem wmc_append {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (nd : BDDNode) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    wmc w (mgr ++ [nd]) b = wmc w mgr b := by
  unfold wmc
  rw [wmcTable_append, wmcWithTable_append _ _ (by rwa [wmcTable_length])]

private lemma wmcWithTable_bddNot {S : Type*} [CommSemiring S] (tbl : List (S × S)) (b : BDD) :
    (wmcWithTable tbl (bddNot b)).1 = (wmcWithTable tbl b).2 := by
  cases b <;> rfl

private lemma wmc_bddRef_last {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) (nd : BDDNode) :
    wmc w (mgr ++ [nd]) (.bddRef mgr.length) =
      (w nd.bddVar).1 * wmc w mgr nd.bddLow +
      (w nd.bddVar).2 * wmc w mgr nd.bddHigh := by
  simp only [wmc, wmcWithTable, wmcTable_append]
  rw [List.getElem?_append_right (by rw [wmcTable_length]), wmcTable_length, Nat.sub_self]
  simp

private lemma wmc_bddComp_last {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) (nd : BDDNode) :
    wmc w (mgr ++ [nd]) (.bddComp mgr.length) =
      (w nd.bddVar).1 * wmc w mgr (bddNot nd.bddLow) +
      (w nd.bddVar).2 * wmc w mgr (bddNot nd.bddHigh) := by
  have hnot_lo := wmcWithTable_bddNot (wmcTable w mgr) nd.bddLow
  have hnot_hi := wmcWithTable_bddNot (wmcTable w mgr) nd.bddHigh
  simp only [wmc, wmcTable_append]
  rw [wmcWithTable, List.getElem?_append_right (by rw [wmcTable_length]), wmcTable_length,
    Nat.sub_self]
  simp [hnot_lo, hnot_hi]

/-- Unfolding of `wmc` on a valid internal node reference (`§4.2`). -/
theorem wmc_bddRef_of_lt {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr) {id : NodeId} (hid : id < mgr.length) :
    wmc w mgr (.bddRef id) =
      (w (mgr[id]).bddVar).1 * wmc w mgr (mgr[id]).bddLow +
      (w (mgr[id]).bddVar).2 * wmc w mgr (mgr[id]).bddHigh := by
  refine ref_unfold_of_lt .bddRef (fun _ _ h ↦ by simp [BDD.allRefsLt, h]) (wmc w)
    (fun nd m ↦ (w nd.bddVar).1 * wmc w m nd.bddLow + (w nd.bddVar).2 * wmc w m nd.bddHigh)
    (fun m nd _ hb ↦ wmc_append w nd hb)
    (fun m nd x hlo hhi ↦ by rw [wmc_append w nd hlo, wmc_append w nd hhi])
    (fun m nd _ _ ↦ wmc_bddRef_last w m nd)
    hmgr hid

/-- Unfolding of `wmc` on a complemented node reference. -/
theorem wmc_bddComp_of_lt {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr) {id : NodeId} (hid : id < mgr.length) :
    wmc w mgr (.bddComp id) =
      (w (mgr[id]).bddVar).1 * wmc w mgr (bddNot (mgr[id]).bddLow) +
      (w (mgr[id]).bddVar).2 * wmc w mgr (bddNot (mgr[id]).bddHigh) := by
  refine ref_unfold_of_lt .bddComp (fun _ _ h ↦ by simp [BDD.allRefsLt, h]) (wmc w)
    (fun nd m ↦
      (w nd.bddVar).1 * wmc w m (bddNot nd.bddLow) +
      (w nd.bddVar).2 * wmc w m (bddNot nd.bddHigh))
    (fun m nd _ hb ↦ wmc_append w nd hb)
    (fun m nd x hlo hhi ↦ by
      rw [wmc_append w nd (by simpa using hlo), wmc_append w nd (by simpa using hhi)])
    (fun m nd _ _ ↦ wmc_bddComp_last w m nd)
    hmgr hid

/-- Semiring homomorphism naturality (`§5.2`): applying any semiring homomorphism `φ : S₁ →+* S₂`
commutes with weighted model counting. -/
theorem map_wmc {S₁ S₂ : Type*} [CommSemiring S₁] [CommSemiring S₂]
    (φ : S₁ →+* S₂) (w : SemiringWeights S₁) (mgr : BDDManager) (b : BDD) :
    φ (wmc w mgr b) = wmc (fun v ↦ (φ (w v).1, φ (w v).2)) mgr b := by
  have htbl : wmcTable (fun v ↦ (φ (w v).1, φ (w v).2)) mgr =
      (wmcTable w mgr).map fun p ↦ (φ p.1, φ p.2) := by
    induction mgr using List.reverseRecOn with
    | nil => simp [wmcTable]
    | append_singleton mgr nd ih =>
      rw [wmcTable_append, wmcTable_append, List.map_append, ih]
      have hch : ∀ c : BDD,
          wmcWithTable ((wmcTable w mgr).map fun p ↦ (φ p.1, φ p.2)) c =
            (φ (wmcWithTable (wmcTable w mgr) c).1, φ (wmcWithTable (wmcTable w mgr) c).2) := by
        intro c
        cases c with
        | bddTrue => simp [wmcWithTable]
        | bddFalse => simp [wmcWithTable]
        | bddRef id =>
          simp only [wmcWithTable, List.getElem?_map]
          cases (wmcTable w mgr)[id]? <;> simp
        | bddComp id =>
          simp only [wmcWithTable, List.getElem?_map]
          cases (wmcTable w mgr)[id]? <;> simp
      simp [hch]
  unfold wmc
  rw [htbl]
  cases b with
  | bddTrue => simp [wmcWithTable]
  | bddFalse => simp [wmcWithTable]
  | bddRef id =>
    simp only [wmcWithTable, List.getElem?_map]
    cases (wmcTable w mgr)[id]? <;> simp
  | bddComp id =>
    simp only [wmcWithTable, List.getElem?_map]
    cases (wmcTable w mgr)[id]? <;> simp

/-- Nonnegativity of `wmc` over `ℝ` whenever all variable weights are nonnegative. -/
theorem wmc_nonneg {w : SemiringWeights ℝ} (hw : ∀ u, 0 ≤ (w u).1 ∧ 0 ≤ (w u).2)
    (mgr : BDDManager) (b : BDD) : 0 ≤ wmc w mgr b := by
  have htbl : ∀ id : ℕ,
      0 ≤ ((wmcTable w mgr)[id]?.getD (0, 1)).1 ∧
      0 ≤ ((wmcTable w mgr)[id]?.getD (0, 1)).2 := by
    induction mgr using List.reverseRecOn with
    | nil => intro id; simp [wmcTable]
    | append_singleton mgr nd ih =>
      intro id
      have hch : ∀ c : BDD,
          0 ≤ (wmcWithTable (wmcTable w mgr) c).1 ∧
          0 ≤ (wmcWithTable (wmcTable w mgr) c).2 := by
        intro c
        cases c with
        | bddTrue => exact ⟨zero_le_one, le_refl 0⟩
        | bddFalse => exact ⟨le_refl 0, zero_le_one⟩
        | bddRef cid => exact ih cid
        | bddComp cid => exact ⟨(ih cid).2, (ih cid).1⟩
      rw [wmcTable_append]
      by_cases hid : id < mgr.length
      · rw [List.getElem?_append_left (by rw [wmcTable_length]; exact hid)]
        exact ih id
      · by_cases heq : id = mgr.length
        · subst heq
          rw [List.getElem?_append_right (by rw [wmcTable_length]), wmcTable_length, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          exact ⟨add_nonneg (mul_nonneg (hw nd.bddVar).1 (hch nd.bddLow).1)
              (mul_nonneg (hw nd.bddVar).2 (hch nd.bddHigh).1),
            add_nonneg (mul_nonneg (hw nd.bddVar).1 (hch nd.bddLow).2)
              (mul_nonneg (hw nd.bddVar).2 (hch nd.bddHigh).2)⟩
        · have hge : (wmcTable w mgr).length ≤ id := by rw [wmcTable_length]; omega
          rw [List.getElem?_append_right hge,
              List.getElem?_eq_none (by simp [wmcTable_length]; omega)]
          simp
  cases b with
  | bddTrue => simp
  | bddFalse => simp
  | bddRef id => exact (htbl id).1
  | bddComp id => exact (htbl id).2

/-- Monotonicity of `wmc` over `ℝ` under componentwise weight inequalities. -/
theorem wmc_mono {w₁ w₂ : SemiringWeights ℝ}
    (h1 : ∀ u, 0 ≤ (w₁ u).1 ∧ 0 ≤ (w₁ u).2)
    (h12 : ∀ u, (w₁ u).1 ≤ (w₂ u).1 ∧ (w₁ u).2 ≤ (w₂ u).2)
    (mgr : BDDManager) (b : BDD) : wmc w₁ mgr b ≤ wmc w₂ mgr b := by
  have htbl : ∀ id : ℕ,
      0 ≤ ((wmcTable w₁ mgr)[id]?.getD (0, 1)).1 ∧
      0 ≤ ((wmcTable w₁ mgr)[id]?.getD (0, 1)).2 ∧
      ((wmcTable w₁ mgr)[id]?.getD (0, 1)).1 ≤ ((wmcTable w₂ mgr)[id]?.getD (0, 1)).1 ∧
      ((wmcTable w₁ mgr)[id]?.getD (0, 1)).2 ≤ ((wmcTable w₂ mgr)[id]?.getD (0, 1)).2 := by
    induction mgr using List.reverseRecOn with
    | nil => intro id; simp [wmcTable]
    | append_singleton mgr nd ih =>
      intro id
      have hch : ∀ c : BDD,
          0 ≤ (wmcWithTable (wmcTable w₁ mgr) c).1 ∧
          0 ≤ (wmcWithTable (wmcTable w₁ mgr) c).2 ∧
          (wmcWithTable (wmcTable w₁ mgr) c).1 ≤ (wmcWithTable (wmcTable w₂ mgr) c).1 ∧
          (wmcWithTable (wmcTable w₁ mgr) c).2 ≤ (wmcWithTable (wmcTable w₂ mgr) c).2 := by
        intro c
        cases c with
        | bddTrue => exact ⟨zero_le_one, le_refl 0, le_refl 1, le_refl 0⟩
        | bddFalse => exact ⟨le_refl 0, zero_le_one, le_refl 0, le_refl 1⟩
        | bddRef cid => exact ih cid
        | bddComp cid =>
          have ⟨hn1, hn2, hm1, hm2⟩ := ih cid
          exact ⟨hn2, hn1, hm2, hm1⟩
      rw [wmcTable_append, wmcTable_append]
      by_cases hid : id < mgr.length
      · rw [List.getElem?_append_left (by rw [wmcTable_length]; exact hid),
            List.getElem?_append_left (by rw [wmcTable_length]; exact hid)]
        exact ih id
      · by_cases heq : id = mgr.length
        · subst heq
          rw [List.getElem?_append_right (by rw [wmcTable_length]), wmcTable_length, Nat.sub_self,
              List.getElem?_append_right (by rw [wmcTable_length]), wmcTable_length, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          have ⟨hl1, hl2, hml1, hml2⟩ := hch nd.bddLow
          have ⟨hh1, hh2, hmh1, hmh2⟩ := hch nd.bddHigh
          have ⟨hw1_1, hw1_2⟩ := h1 nd.bddVar
          have ⟨hwm1, hwm2⟩ := h12 nd.bddVar
          exact ⟨add_nonneg (mul_nonneg hw1_1 hl1) (mul_nonneg hw1_2 hh1),
            add_nonneg (mul_nonneg hw1_1 hl2) (mul_nonneg hw1_2 hh2),
            add_le_add (mul_le_mul hwm1 hml1 hl1 (le_trans hw1_1 hwm1))
              (mul_le_mul hwm2 hmh1 hh1 (le_trans hw1_2 hwm2)),
            add_le_add (mul_le_mul hwm1 hml2 hl2 (le_trans hw1_1 hwm1))
              (mul_le_mul hwm2 hmh2 hh2 (le_trans hw1_2 hwm2))⟩
        · have hge1 : (wmcTable w₁ mgr).length ≤ id := by rw [wmcTable_length]; omega
          have hge2 : (wmcTable w₂ mgr).length ≤ id := by rw [wmcTable_length]; omega
          rw [List.getElem?_append_right hge1, List.getElem?_append_right hge2,
              List.getElem?_eq_none (by simp [wmcTable_length]; omega),
              List.getElem?_eq_none (by simp [wmcTable_length]; omega)]
          simp
  cases b with
  | bddTrue => simp
  | bddFalse => simp
  | bddRef id => exact (htbl id).2.2.1
  | bddComp id => exact (htbl id).2.2.2

/-- Weight of a complete Boolean assignment `α : Fin n → Bool` under `w`. -/
def assignmentWeight {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (n : ℕ) (α : Fin n → Bool) : S :=
  ∏ i : Fin n, if α i then (w i.val).2 else (w i.val).1

theorem assignmentWeight_def {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (n : ℕ) (α : Fin n → Bool) :
    assignmentWeight w n α = ∏ i : Fin n, if α i then (w i.val).2 else (w i.val).1 := by rfl

/-- Extend a `Fin n → Bool` assignment to `VarLabel → Bool` (defaulting to `false` for `v ≥ n`). -/
def extendAssign {n : ℕ} (α : Fin n → Bool) (v : VarLabel) : Bool :=
  if hv : v < n then α ⟨v, hv⟩ else false

theorem extendAssign_def {n : ℕ} (α : Fin n → Bool) (v : VarLabel) :
    extendAssign α v = if hv : v < n then α ⟨v, hv⟩ else false := by rfl

@[simp]
theorem extendAssign_of_lt {n : ℕ} (α : Fin n → Bool) {v : VarLabel} (hv : v < n) :
    extendAssign α v = α ⟨v, hv⟩ := by simp [extendAssign, hv]

@[simp]
theorem extendAssign_of_le {n : ℕ} (α : Fin n → Bool) {v : VarLabel} (hv : n ≤ v) :
    extendAssign α v = false := by simp [extendAssign, not_lt.mpr hv]

/-- Total weight across all `2^n` assignments equals the product of variable weight sums. -/
theorem sum_assignmentWeight_eq_prod {S : Type*} [CommSemiring S]
    (w : SemiringWeights S) (n : ℕ) :
    (∑ α : Fin n → Bool, assignmentWeight w n α) =
      ∏ i : Fin n, ((w i.val).1 + (w i.val).2) := by
  induction n generalizing w with
  | zero => simp [assignmentWeight]
  | succ n ih =>
    have hrhs : (∏ i : Fin (n + 1), ((w i.val).1 + (w i.val).2)) =
        ((w 0).1 + (w 0).2) * ∏ i : Fin n, ((w (i.val + 1)).1 + (w (i.val + 1)).2) :=
      @Fin.prod_univ_succ S _ n (fun i : Fin (n + 1) ↦ (w i.val).1 + (w i.val).2)
    rw [hrhs]
    have heq : (∑ α : Fin (n + 1) → Bool, assignmentWeight w (n + 1) α) =
        (∑ b : Bool, ∑ α : Fin n → Bool, assignmentWeight w (n + 1) (Fin.cons b α)) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool))
        (fun p : Bool × (Fin n → Bool) ↦ assignmentWeight w (n + 1) (Fin.cons p.1 p.2))
        (fun α : Fin (n + 1) → Bool ↦ assignmentWeight w (n + 1) α)
        fun _ ↦ rfl).symm
    rw [heq, Fintype.sum_bool]
    simp only [assignmentWeight, Fin.prod_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ,
      Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_succ]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have ih_shift := ih (fun i ↦ w (i + 1))
    simp only [assignmentWeight] at ih_shift
    rw [ih_shift]
    ring

/-- Flipping coordinate `k` is an involution on `Fin n → Bool`. -/
private def flipCoord {n : ℕ} (k : Fin n) (α : Fin n → Bool) : Fin n → Bool :=
  Function.update α k (!α k)

private lemma flipCoord_involutive {n : ℕ} (k : Fin n) :
    Function.Involutive (flipCoord k) := by
  intro α
  ext i
  unfold flipCoord
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Splitting a sum over assignments `Fin n → Bool` along an irrelevant variable `k` when
`(w k).1 + (w k).2 = 1`. -/
private lemma sum_if_split_coord {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {n : ℕ} (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1) (k : Fin n)
    (P0 P1 : (Fin n → Bool) → Bool)
    (hP0 : ∀ α : Fin n → Bool, P0 (flipCoord k α) = P0 α)
    (hP1 : ∀ α : Fin n → Bool, P1 (flipCoord k α) = P1 α) :
    (∑ α : Fin n → Bool,
        if (if α k then P1 α else P0 α) then assignmentWeight w n α else 0) =
      (w k.val).1 * (∑ α : Fin n → Bool, if P0 α then assignmentWeight w n α else 0) +
      (w k.val).2 * (∑ α : Fin n → Bool, if P1 α then assignmentWeight w n α else 0) := by
  let rest (α : Fin n → Bool) : S :=
    ∏ i ∈ Finset.univ.erase k, if α i then (w i.val).2 else (w i.val).1
  have hrest_flip : ∀ α, rest (flipCoord k α) = rest α := by
    intro α
    apply Finset.prod_congr rfl
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    simp [flipCoord, hik]
  have hprod : ∀ α, assignmentWeight w n α =
      (if α k then (w k.val).2 else (w k.val).1) * rest α := by
    intro α
    unfold assignmentWeight rest
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hdecomp : ∀ α : Fin n → Bool,
      (if (if α k then P1 α else P0 α) then assignmentWeight w n α else 0) =
      (w k.val).1 * (if P0 α then (if α k = false then rest α else 0) else 0) +
      (w k.val).2 * (if P1 α then (if α k = true then rest α else 0) else 0) := by
    intro α
    rw [hprod α]
    cases α k <;> simp
  have h_even : ∀ Q : (Fin n → Bool) → Bool, (∀ α, Q (flipCoord k α) = Q α) →
      (∑ α : Fin n → Bool, if Q α then (if α k = false then rest α else 0) else 0) =
      (∑ α : Fin n → Bool, if Q α then (if α k = true then rest α else 0) else 0) := by
    intro Q hQ
    refine Fintype.sum_bijective (flipCoord k) (flipCoord_involutive k).bijective _ _ fun α ↦ ?_
    rw [hQ α, hrest_flip α]
    simp [flipCoord]
  have hcombine : ∀ Q : (Fin n → Bool) → Bool, (∀ α, Q (flipCoord k α) = Q α) →
      (∑ α : Fin n → Bool, if Q α then (if α k = false then rest α else 0) else 0) =
      (∑ α : Fin n → Bool, if Q α then assignmentWeight w n α else 0) := by
    intro Q hQ
    have hk1 : (w k.val).1 + (w k.val).2 = 1 := hw1 k.val k.isLt
    calc (∑ α : Fin n → Bool, if Q α then (if α k = false then rest α else 0) else 0)
        = ((w k.val).1 + (w k.val).2) *
            (∑ α : Fin n → Bool, if Q α then (if α k = false then rest α else 0) else 0) := by
          rw [hk1, one_mul]
      _ = (w k.val).1 *
            (∑ α : Fin n → Bool, if Q α then (if α k = false then rest α else 0) else 0) +
          (w k.val).2 *
            (∑ α : Fin n → Bool, if Q α then (if α k = true then rest α else 0) else 0) := by
          rw [add_mul, h_even Q hQ]
      _ = ∑ α : Fin n → Bool, if Q α then assignmentWeight w n α else 0 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hprod α]
          by_cases hqa : Q α <;> cases α k <;> simp [hqa]
  have hcombine_true : ∀ Q : (Fin n → Bool) → Bool, (∀ α, Q (flipCoord k α) = Q α) →
      (∑ α : Fin n → Bool, if Q α then (if α k = true then rest α else 0) else 0) =
      (∑ α : Fin n → Bool, if Q α then assignmentWeight w n α else 0) := by
    intro Q hQ
    rw [← h_even Q hQ, hcombine Q hQ]
  simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcombine P0 hP0, hcombine_true P1 hP1]

/-- Orderedness is preserved by complemented-edge negation `bddNot`. -/
theorem isOrderedAbove_bddNot {minVar maxVar : ℕ} {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    IsOrderedAbove mgr hmgr minVar maxVar (bddNot b) := by
  cases b with
  | bddTrue | bddFalse => simp [bddNot, IsOrderedAbove.eq_def]
  | bddRef id | bddComp id =>
    rw [IsOrderedAbove.eq_def] at hord ⊢
    exact hord

/-- Orderedness is monotone in `[minVar, maxVar)`. -/
theorem isOrderedAbove_mono {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {m1 m2 max1 max2 : ℕ} (hm : m1 ≤ m2) (hmax : max1 ≤ max2) {b : BDD}
    (hord : IsOrderedAbove mgr hmgr m2 max1 b) :
    IsOrderedAbove mgr hmgr m1 max2 b := by
  generalize hk : b.boundIdx = k
  induction k using Nat.strong_induction_on generalizing b m1 m2 with
  | ind k ih =>
    have hstep (id : NodeId) (heq : id + 1 = k)
        (h : IsOrderedAbove mgr hmgr m2 max1 (.bddRef id)) :
        IsOrderedAbove mgr hmgr m1 max2 (.bddRef id) := by
      subst heq
      rw [IsOrderedAbove.eq_def] at h ⊢
      rcases h with ⟨hid, hmin, hmx, hlo, hhi⟩
      exact ⟨hid, le_trans hm hmin, lt_of_lt_of_le hmx hmax,
        ih _ (boundIdx_low_lt hmgr hid) (le_refl _) hlo rfl,
        ih _ (boundIdx_high_lt hmgr hid) (le_refl _) hhi rfl⟩
    cases b with
    | bddTrue | bddFalse => simp [IsOrderedAbove.eq_def]
    | bddRef id =>
      simp only [BDD.boundIdx] at hk
      exact hstep id hk hord
    | bddComp id =>
      simp only [BDD.boundIdx] at hk
      have h' : IsOrderedAbove mgr hmgr m2 max1 (.bddRef id) := by
        rw [IsOrderedAbove.eq_def] at hord ⊢; exact hord
      have res := hstep id hk h'
      rw [IsOrderedAbove.eq_def] at res ⊢; exact res

/-- Appending a node preserves `IsOrderedAbove` for existing BDDs. -/
theorem isOrderedAbove_append {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (nd : BDDNode) (hmgr' : IsValidMgr (mgr ++ [nd]))
    {minVar maxVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    IsOrderedAbove (mgr ++ [nd]) hmgr' minVar maxVar b := by
  generalize hk : b.boundIdx = k
  induction k using Nat.strong_induction_on generalizing b minVar with
  | ind k ih =>
    have hstep (id : NodeId) (heq : id + 1 = k)
        (h : IsOrderedAbove mgr hmgr minVar maxVar (.bddRef id)) :
        IsOrderedAbove (mgr ++ [nd]) hmgr' minVar maxVar (.bddRef id) := by
      subst heq
      rw [IsOrderedAbove.eq_def] at h ⊢
      rcases h with ⟨hid, hmin, hmax, hlo, hhi⟩
      have hid' : id < (mgr ++ [nd]).length := Nat.lt_trans hid (by simp)
      have hget : (mgr ++ [nd])[id]'hid' = mgr[id] := List.getElem_append_left hid
      refine ⟨hid', by simpa only [hget] using hmin, by simpa only [hget] using hmax, ?_, ?_⟩
      · simpa only [hget] using ih _ (boundIdx_low_lt hmgr hid) hlo rfl
      · simpa only [hget] using ih _ (boundIdx_high_lt hmgr hid) hhi rfl
    cases b with
    | bddTrue | bddFalse => simp [IsOrderedAbove.eq_def]
    | bddRef id =>
      simp only [BDD.boundIdx] at hk
      exact hstep id hk hord
    | bddComp id =>
      simp only [BDD.boundIdx] at hk
      have h' : IsOrderedAbove mgr hmgr minVar maxVar (.bddRef id) := by
        rw [IsOrderedAbove.eq_def] at hord ⊢; exact hord
      have res := hstep id hk h'
      rw [IsOrderedAbove.eq_def] at res ⊢; exact res

/-- Appending via `mkNode` preserves `IsOrderedAbove` for existing BDDs. -/
theorem mkNode_isOrderedAbove_other {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (v : VarLabel) {lo hi : BDD}
    (hlo_lt : lo.allRefsLt mgr.length = true) (hhi_lt : hi.allRefsLt mgr.length = true)
    {minVar maxVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    IsOrderedAbove (mkNode mgr v lo hi).2 (mkNode_isValidMgr hmgr v hlo_lt hhi_lt)
      minVar maxVar b := by
  by_cases heq : lo = hi
  · subst heq; simp only [mkNode, ↓reduceIte]; exact hord
  · simp only [mkNode, heq, ↓reduceIte]
    exact isOrderedAbove_append _ _ hord

/-- `mkNode` produces an ordered BDD when its children are ordered above `v + 1`. -/
theorem mkNode_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {v minVar maxVar : ℕ} {lo hi : BDD}
    (hv1 : minVar ≤ v) (hv2 : v < maxVar)
    (hlo_lt : lo.allRefsLt mgr.length = true) (hhi_lt : hi.allRefsLt mgr.length = true)
    (hlo : IsOrderedAbove mgr hmgr (v + 1) maxVar lo)
    (hhi : IsOrderedAbove mgr hmgr (v + 1) maxVar hi) :
    IsOrderedAbove (mkNode mgr v lo hi).2 (mkNode_isValidMgr hmgr v hlo_lt hhi_lt)
      minVar maxVar (mkNode mgr v lo hi).1 := by
  by_cases heq : lo = hi
  · subst heq
    simp only [mkNode, ↓reduceIte]
    exact isOrderedAbove_mono (by omega) (le_refl _) hlo
  · simp only [mkNode, heq, ↓reduceIte]
    rw [IsOrderedAbove.eq_def]
    let nd : BDDNode := ⟨v, lo, hi⟩
    have hid : mgr.length < (mgr ++ [nd]).length := by simp
    have hget : (mgr ++ [nd])[mgr.length]'hid = nd := by simp
    have hmgr' : IsValidMgr (mgr ++ [nd]) := isValidMgr_append hmgr nd hlo_lt hhi_lt
    refine ⟨hid, by simpa only [hget, nd] using hv1, by simpa only [hget, nd] using hv2, ?_, ?_⟩
    · simpa only [hget, nd] using isOrderedAbove_append nd hmgr' hlo
    · simpa only [hget, nd] using isOrderedAbove_append nd hmgr' hhi

/-- `mkVar` produces an ordered BDD on `[minVar, maxVar)` whenever `minVar ≤ v < maxVar`. -/
theorem mkVar_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {v minVar maxVar : ℕ} (hv1 : minVar ≤ v) (hv2 : v < maxVar) :
    IsOrderedAbove (mkVar mgr v).2 (mkVar_isValidMgr hmgr v)
      minVar maxVar (mkVar mgr v).1 :=
  mkNode_isOrderedAbove (hmgr := hmgr) hv1 hv2 rfl rfl
    (by rw [IsOrderedAbove.eq_def]; trivial) (by rw [IsOrderedAbove.eq_def]; trivial)

/-- Multilinear polynomial expansion theorem (`§4.2`, `§5.2`): for any ordered BDD `b` on
variables `< n` and any normalized semiring weights (`(w v).1 + (w v).2 = 1`), `wmc w mgr b`
equals the sum over all satisfying Boolean assignments `α : Fin n → Bool` of the product of
branch weights. -/
theorem wmc_eq_sum_assignments {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} {hmgr : IsValidMgr mgr} {n : ℕ} (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1)
    {minVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar n b) :
    wmc w mgr b =
      ∑ α : Fin n → Bool,
        if evalBDD mgr b (extendAssign α) then assignmentWeight w n α else 0 := by
  generalize hk : b.boundIdx = k
  induction k using Nat.strong_induction_on generalizing b minVar with
  | ind k ih =>
    cases b with
    | bddTrue =>
      simp only [wmc_bddTrue, evalBDD_bddTrue, ↓reduceIte]
      rw [sum_assignmentWeight_eq_prod]
      exact (Finset.prod_eq_one fun i _ ↦ hw1 i.val i.isLt).symm
    | bddFalse =>
      simp
    | bddRef id =>
      simp only [BDD.boundIdx] at hk
      subst hk
      rw [IsOrderedAbove.eq_def] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddRef_of_lt w hmgr hid]
      have ⟨hlo_lt, hhi_lt⟩ := hmgr id hid
      have hlo_b : (mgr[id]).bddLow.boundIdx < id + 1 := by
        cases h : (mgr[id]).bddLow with
        | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hlo_lt
          simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hlo_lt
      have hhi_b : (mgr[id]).bddHigh.boundIdx < id + 1 := by
        cases h : (mgr[id]).bddHigh with
        | bddTrue | bddFalse => simp only [BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hhi_lt
          simp only [BDD.boundIdx]; exact Nat.succ_lt_succ hhi_lt
      rw [ih _ hlo_b hlo rfl, ih _ hhi_b hhi rfl]
      let kv : Fin n := ⟨(mgr[id]).bddVar, hmax⟩
      have hP0 : ∀ α : Fin n → Bool,
          evalBDD mgr (mgr[id]).bddLow (extendAssign (flipCoord kv α)) =
          evalBDD mgr (mgr[id]).bddLow (extendAssign α) := by
        intro α
        refine evalBDD_congr_of_isOrderedAbove hlo fun v hv1 hv2 ↦ ?_
        unfold extendAssign flipCoord
        by_cases hvn : v < n
        · simp only [hvn, ↓reduceDIte, Function.update_apply]
          have hne : (⟨v, hvn⟩ : Fin n) ≠ kv := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [kv]; omega)
          simp [hne]
        · simp [hvn]
      have hP1 : ∀ α : Fin n → Bool,
          evalBDD mgr (mgr[id]).bddHigh (extendAssign (flipCoord kv α)) =
          evalBDD mgr (mgr[id]).bddHigh (extendAssign α) := by
        intro α
        refine evalBDD_congr_of_isOrderedAbove hhi fun v hv1 hv2 ↦ ?_
        unfold extendAssign flipCoord
        by_cases hvn : v < n
        · simp only [hvn, ↓reduceDIte, Function.update_apply]
          have hne : (⟨v, hvn⟩ : Fin n) ≠ kv := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [kv]; omega)
          simp [hne]
        · simp [hvn]
      rw [← sum_if_split_coord w hw1 kv _ _ hP0 hP1]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [evalBDD_bddRef_of_lt hmgr hid]
      have hkv : extendAssign α (mgr[id]).bddVar = α kv := by
        simp [extendAssign, kv, hmax]
      rw [hkv]
    | bddComp id =>
      simp only [BDD.boundIdx] at hk
      subst hk
      rw [IsOrderedAbove.eq_def] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddComp_of_lt w hmgr hid]
      have ⟨hlo_lt, hhi_lt⟩ := hmgr id hid
      have hlo_b : (bddNot (mgr[id]).bddLow).boundIdx < id + 1 := by
        cases h : (mgr[id]).bddLow with
        | bddTrue | bddFalse => simp only [bddNot, BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hlo_lt
          simp only [bddNot, BDD.boundIdx]; exact Nat.succ_lt_succ hlo_lt
      have hhi_b : (bddNot (mgr[id]).bddHigh).boundIdx < id + 1 := by
        cases h : (mgr[id]).bddHigh with
        | bddTrue | bddFalse => simp only [bddNot, BDD.boundIdx]; omega
        | bddRef cid | bddComp cid =>
          simp only [h, BDD.allRefsLt, decide_eq_true_eq] at hhi_lt
          simp only [bddNot, BDD.boundIdx]; exact Nat.succ_lt_succ hhi_lt
      have hlo_ord := isOrderedAbove_bddNot hlo
      have hhi_ord := isOrderedAbove_bddNot hhi
      rw [ih _ hlo_b hlo_ord rfl, ih _ hhi_b hhi_ord rfl]
      let kv : Fin n := ⟨(mgr[id]).bddVar, hmax⟩
      have hP0 : ∀ α : Fin n → Bool,
          evalBDD mgr (bddNot (mgr[id]).bddLow) (extendAssign (flipCoord kv α)) =
          evalBDD mgr (bddNot (mgr[id]).bddLow) (extendAssign α) := by
        intro α
        refine evalBDD_congr_of_isOrderedAbove hlo_ord fun v hv1 hv2 ↦ ?_
        unfold extendAssign flipCoord
        by_cases hvn : v < n
        · simp only [hvn, ↓reduceDIte, Function.update_apply]
          have hne : (⟨v, hvn⟩ : Fin n) ≠ kv := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [kv]; omega)
          simp [hne]
        · simp [hvn]
      have hP1 : ∀ α : Fin n → Bool,
          evalBDD mgr (bddNot (mgr[id]).bddHigh) (extendAssign (flipCoord kv α)) =
          evalBDD mgr (bddNot (mgr[id]).bddHigh) (extendAssign α) := by
        intro α
        refine evalBDD_congr_of_isOrderedAbove hhi_ord fun v hv1 hv2 ↦ ?_
        unfold extendAssign flipCoord
        by_cases hvn : v < n
        · simp only [hvn, ↓reduceDIte, Function.update_apply]
          have hne : (⟨v, hvn⟩ : Fin n) ≠ kv := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [kv]; omega)
          simp [hne]
        · simp [hvn]
      rw [← sum_if_split_coord w hw1 kv _ _ hP0 hP1]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hcomp_eval : evalBDD mgr (.bddComp id) (extendAssign α) =
          !(evalBDD mgr (.bddRef id) (extendAssign α)) := by
        simp [evalBDD, evalBDDWithTable]
      rw [hcomp_eval, evalBDD_bddRef_of_lt hmgr hid]
      have hkv : extendAssign α (mgr[id]).bddVar = α kv := by
        simp [extendAssign, kv, hmax]
      rw [hkv]
      cases α kv <;> simp

/-- `wmc` depends only on the weights of variables appearing in `[minVar, maxVar)`. -/
theorem wmc_congr_of_isOrderedAbove {S : Type*} [CommSemiring S] (w₁ w₂ : SemiringWeights S)
    {mgr : BDDManager} {hmgr : IsValidMgr mgr} {minVar maxVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove mgr hmgr minVar maxVar b)
    (hw : ∀ v, minVar ≤ v → v < maxVar → w₁ v = w₂ v) :
    wmc w₁ mgr b = wmc w₂ mgr b := by
  generalize hk : b.boundIdx = k
  induction k using Nat.strong_induction_on generalizing b minVar with
  | ind k ih =>
    cases b with
    | bddTrue => simp
    | bddFalse => simp
    | bddRef id =>
      simp only [BDD.boundIdx] at hk
      subst hk
      rw [IsOrderedAbove.eq_def] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddRef_of_lt w₁ hmgr hid, wmc_bddRef_of_lt w₂ hmgr hid, hw _ hmin hmax]
      rw [ih _ (boundIdx_low_lt hmgr hid) hlo (fun v hv1 hv2 ↦ hw v (by omega) hv2) rfl,
          ih _ (boundIdx_high_lt hmgr hid) hhi (fun v hv1 hv2 ↦ hw v (by omega) hv2) rfl]
    | bddComp id =>
      simp only [BDD.boundIdx] at hk
      subst hk
      rw [IsOrderedAbove.eq_def] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddComp_of_lt w₁ hmgr hid, wmc_bddComp_of_lt w₂ hmgr hid, hw _ hmin hmax]
      have hnot_eq : ∀ c : BDD, (bddNot c).boundIdx = c.boundIdx := fun c ↦ by
        cases c <;> simp [bddNot, BDD.boundIdx]
      have hlo_b : (bddNot (mgr[id]).bddLow).boundIdx < id + 1 := by
        rw [hnot_eq]; exact boundIdx_low_lt hmgr hid
      have hhi_b : (bddNot (mgr[id]).bddHigh).boundIdx < id + 1 := by
        rw [hnot_eq]; exact boundIdx_high_lt hmgr hid
      rw [ih _ hlo_b (isOrderedAbove_bddNot hlo) (fun v hv1 hv2 ↦ hw v (by omega) hv2) rfl,
          ih _ hhi_b (isOrderedAbove_bddNot hhi) (fun v hv1 hv2 ↦ hw v (by omega) hv2) rfl]

end Papers.arxiv_2607_20801
