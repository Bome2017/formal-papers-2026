module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Optimal Matching Cost Schemes, Edit Paths, and Gap-Augmented Alphabet

This module formalizes Optimal Matching (OM) cost schemes, metric OM cost schemes, elementary edit
operations and edit paths, and the gap-augmented metric alphabet `\Sigma_\bot = \Sigma \cup
\{\bot\}` with extended metric `\bar{d}`.

## Main declarations

- `IsOMCost`, `isOMCost_def`, `isOMCost_iff`: basic OM substitution, insertion, and deletion
  cost predicates.
- `IsMetricOMCost`, `isMetricOMCost_def`, `isMetricOMCost_iff`: metric OM cost scheme conditions.
- `EditOp`, `applyEditOp`, `editOpCost`, `EditPath`, `editPathCost`, `omDissim`, `omDistVec`:
  elementary edit operations, edit paths, OM dissimilarity on strings, and fixed-length vector
  wrapper.
- `dBar`, `GapAlphabet`, `instMetricSpaceGapAlphabet`, `instFintypeGapAlphabet`,
  `instOpensMeasurableSpaceGapAlphabet`: metric extension of substitution and gap costs to
  `Option \alpha` and canonical `MetricSpace`/`Fintype`/`MeasurableSpace` instances.

## Source correspondence

- `main.tex` (Section 2.1):
  - `def:OM` and `ass:metric`: `IsOMCost`, `IsMetricOMCost`, `EditOp`, `EditPath`, `omDissim`.
  - Equation `\eqref{eq:dbar}` and `\Sigma_\bot`: `dBar`, `GapAlphabet`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2609_21985

/-! ### 1. Optimal Matching Cost Schemes -/

section CostSchemes

variable {α : Type*}

/-- An Optimal Matching (OM) cost scheme consists of a nonnegative symmetric substitution cost
vanishing on the diagonal and strictly positive insertion and deletion costs. -/
structure IsOMCost (cSub : α → α → ℝ) (cIns cDel : α → ℝ) : Prop where
  /-- Substitution costs are nonnegative. -/
  sub_nonneg : ∀ a b, 0 ≤ cSub a b
  /-- Substituting a symbol by itself has zero cost. -/
  sub_self : ∀ a, cSub a a = 0
  /-- Substitution cost is symmetric. -/
  sub_symm : ∀ a b, cSub a b = cSub b a
  /-- Insertion costs are strictly positive. -/
  ins_pos : ∀ a, 0 < cIns a
  /-- Deletion costs are strictly positive. -/
  del_pos : ∀ a, 0 < cDel a

/-- Definitional equation for `IsOMCost`. -/
theorem isOMCost_def (cSub : α → α → ℝ) (cIns cDel : α → ℝ) :
    IsOMCost cSub cIns cDel =
      ((∀ a b, 0 ≤ cSub a b) ∧ (∀ a, cSub a a = 0) ∧ (∀ a b, cSub a b = cSub b a) ∧
        (∀ a, 0 < cIns a) ∧ (∀ a, 0 < cDel a)) :=
  propext ⟨fun h ↦ ⟨h.sub_nonneg, h.sub_self, h.sub_symm, h.ins_pos, h.del_pos⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Characterization of `IsOMCost`. -/
@[simp, grind =]
theorem isOMCost_iff (cSub : α → α → ℝ) (cIns cDel : α → ℝ) :
    IsOMCost cSub cIns cDel ↔
      (∀ a b, 0 ≤ cSub a b) ∧ (∀ a, cSub a a = 0) ∧ (∀ a b, cSub a b = cSub b a) ∧
        (∀ a, 0 < cIns a) ∧ (∀ a, 0 < cDel a) :=
  ⟨fun h ↦ ⟨h.sub_nonneg, h.sub_self, h.sub_symm, h.ins_pos, h.del_pos⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- A metric Optimal Matching cost scheme satisfies `IsOMCost` together with equal insertion and
deletion costs, the triangle inequality for substitutions, triangle compatibility with gap costs,
and strict positivity of off-diagonal substitution costs. -/
structure IsMetricOMCost (cSub : α → α → ℝ) (cIns cDel : α → ℝ) : Prop where
  /-- Underlying OM cost scheme axioms. -/
  toIsOMCost : IsOMCost cSub cIns cDel
  /-- Insertion and deletion costs coincide. -/
  ins_eq_del : ∀ a, cIns a = cDel a
  /-- Triangle inequality for substitution costs. -/
  sub_triangle : ∀ a b c, cSub a c ≤ cSub a b + cSub b c
  /-- Substituting `a` by `b` is no costlier than deleting `a` and inserting `b`. -/
  sub_le_ins_add_ins : ∀ a b, cSub a b ≤ cIns a + cIns b
  /-- Deleting/inserting `a` is no costlier than substituting `a` by `b` and deleting/inserting
  `b`. -/
  ins_le_sub_add_ins : ∀ a b, cIns a ≤ cSub a b + cIns b
  /-- Distinct symbols have strictly positive substitution cost. -/
  sub_pos_of_ne : ∀ a b, a ≠ b → 0 < cSub a b

/-- Definitional equation for `IsMetricOMCost`. -/
theorem isMetricOMCost_def (cSub : α → α → ℝ) (cIns cDel : α → ℝ) :
    IsMetricOMCost cSub cIns cDel =
      (IsOMCost cSub cIns cDel ∧ (∀ a, cIns a = cDel a) ∧ (∀ a b, cSub a b = cSub b a) ∧
        (∀ a b c, cSub a c ≤ cSub a b + cSub b c) ∧ (∀ a b, cSub a b ≤ cIns a + cIns b) ∧
        (∀ a b, cIns a ≤ cSub a b + cIns b) ∧ (∀ a b, a ≠ b → 0 < cSub a b)) :=
  propext ⟨fun h ↦ ⟨h.toIsOMCost, h.ins_eq_del, h.toIsOMCost.sub_symm, h.sub_triangle,
    h.sub_le_ins_add_ins, h.ins_le_sub_add_ins, h.sub_pos_of_ne⟩,
    fun ⟨h1, h2, _, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h4, h5, h6, h7⟩⟩

/-- Characterization of `IsMetricOMCost`. -/
@[simp, grind =]
theorem isMetricOMCost_iff (cSub : α → α → ℝ) (cIns cDel : α → ℝ) :
    IsMetricOMCost cSub cIns cDel ↔
      IsOMCost cSub cIns cDel ∧ (∀ a, cIns a = cDel a) ∧ (∀ a b, cSub a b = cSub b a) ∧
        (∀ a b c, cSub a c ≤ cSub a b + cSub b c) ∧ (∀ a b, cSub a b ≤ cIns a + cIns b) ∧
        (∀ a b, cIns a ≤ cSub a b + cIns b) ∧ (∀ a b, a ≠ b → 0 < cSub a b) :=
  ⟨fun h ↦ ⟨h.toIsOMCost, h.ins_eq_del, h.toIsOMCost.sub_symm, h.sub_triangle,
    h.sub_le_ins_add_ins, h.ins_le_sub_add_ins, h.sub_pos_of_ne⟩,
    fun ⟨h1, h2, _, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h4, h5, h6, h7⟩⟩

namespace IsMetricOMCost

variable {cSub : α → α → ℝ} {cIns cDel : α → ℝ}

/-- Substitution costs are nonnegative under `IsMetricOMCost`. -/
theorem sub_nonneg (h : IsMetricOMCost cSub cIns cDel) (a b : α) : 0 ≤ cSub a b :=
  h.toIsOMCost.sub_nonneg a b

/-- Diagonal substitution costs vanish under `IsMetricOMCost`. -/
theorem sub_self (h : IsMetricOMCost cSub cIns cDel) (a : α) : cSub a a = 0 :=
  h.toIsOMCost.sub_self a

/-- Substitution costs are symmetric under `IsMetricOMCost`. -/
theorem sub_symm (h : IsMetricOMCost cSub cIns cDel) (a b : α) : cSub a b = cSub b a :=
  h.toIsOMCost.sub_symm a b

/-- Insertion costs are strictly positive under `IsMetricOMCost`. -/
theorem ins_pos (h : IsMetricOMCost cSub cIns cDel) (a : α) : 0 < cIns a :=
  h.toIsOMCost.ins_pos a

/-- Deletion costs are strictly positive under `IsMetricOMCost`. -/
theorem del_pos (h : IsMetricOMCost cSub cIns cDel) (a : α) : 0 < cDel a :=
  h.toIsOMCost.del_pos a

/-- Replacing `cDel` by `cIns` preserves `IsMetricOMCost`. -/
theorem eq_ins (h : IsMetricOMCost cSub cIns cDel) : IsMetricOMCost cSub cIns cIns :=
  ⟨⟨h.sub_nonneg, h.sub_self, h.sub_symm, h.ins_pos, h.ins_pos⟩, fun _ ↦ rfl,
    h.sub_triangle, h.sub_le_ins_add_ins, h.ins_le_sub_add_ins, h.sub_pos_of_ne⟩

end IsMetricOMCost

end CostSchemes

/-! ### 2. Elementary Edit Operations, Edit Paths, and OM Dissimilarity -/

section EditOperations

variable {α : Type*}

/-- Elementary edit operations on finite strings over `α`: positional substitution, deletion,
and insertion. -/
inductive EditOp (α : Type*) where
  /-- Substitute letter `a` at index `pos` by letter `b`. -/
  | subst (pos : ℕ) (a b : α) : EditOp α
  /-- Delete letter `a` at index `pos`. -/
  | del (pos : ℕ) (a : α) : EditOp α
  /-- Insert letter `b` at index `pos`. -/
  | ins (pos : ℕ) (b : α) : EditOp α
  deriving DecidableEq

/-- Apply an elementary edit operation to a string `xs : List α`, returning `none` if the
operation is out of bounds or the expected letter does not match. -/
def applyEditOp (op : EditOp α) (xs : List α) : Option (List α) := by
  classical
  exact match op with
  | .subst pos a b => if xs[pos]? = some a then some (xs.set pos b) else none
  | .del pos a => if xs[pos]? = some a then some (xs.eraseIdx pos) else none
  | .ins pos b => if pos ≤ xs.length then some (xs.insertIdx pos b) else none

theorem applyEditOp_subst (pos : ℕ) (a b : α) (xs : List α) :
    applyEditOp (.subst pos a b) xs =
      @ite _ (xs[pos]? = some a) (Classical.propDecidable _) (some (xs.set pos b)) none := by
  unfold applyEditOp; dsimp only; congr

theorem applyEditOp_del (pos : ℕ) (a : α) (xs : List α) :
    applyEditOp (.del pos a) xs =
      @ite _ (xs[pos]? = some a) (Classical.propDecidable _) (some (xs.eraseIdx pos)) none := by
  unfold applyEditOp; dsimp only; congr

theorem applyEditOp_ins (pos : ℕ) (b : α) (xs : List α) :
    applyEditOp (.ins pos b) xs =
      if pos ≤ xs.length then some (xs.insertIdx pos b) else none := rfl

/-- Cost of a single elementary edit operation under `(cSub, cIns, cDel)`. -/
def editOpCost (cSub : α → α → ℝ) (cIns cDel : α → ℝ) : EditOp α → ℝ
  | .subst _ a b => cSub a b
  | .del _ a => cDel a
  | .ins _ b => cIns b

@[simp, grind =] theorem editOpCost_subst (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    (pos : ℕ) (a b : α) : editOpCost cSub cIns cDel (.subst pos a b) = cSub a b := rfl

@[simp, grind =] theorem editOpCost_del (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    (pos : ℕ) (a : α) : editOpCost cSub cIns cDel (.del pos a) = cDel a := rfl

@[simp, grind =] theorem editOpCost_ins (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    (pos : ℕ) (b : α) : editOpCost cSub cIns cDel (.ins pos b) = cIns b := rfl

/-- Nonnegativity of `editOpCost` under `IsOMCost`. -/
theorem editOpCost_nonneg {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (op : EditOp α) : 0 ≤ editOpCost cSub cIns cDel op := by
  cases op with
  | subst _ a b => exact h.sub_nonneg a b
  | del _ a => exact (h.del_pos a).le
  | ins _ b => exact (h.ins_pos b).le

/-- An edit path transforming a string `x : List α` into `y : List α` via a finite sequence of
valid elementary edit operations. -/
inductive EditPath (α : Type*) : List α → List α → Type _ where
  /-- Empty edit path from `x` to `x`. -/
  | nil (x : List α) : EditPath α x x
  /-- Prepend a single valid edit step `op` from `x` to `y` onto an edit path from `y` to `z`. -/
  | cons {x y z : List α} (op : EditOp α) (h : applyEditOp op x = some y)
      (rest : EditPath α y z) : EditPath α x z

/-- Total cost of an edit path. -/
def editPathCost (cSub : α → α → ℝ) (cIns cDel : α → ℝ) :
    {x y : List α} → EditPath α x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons op _ rest => editOpCost cSub cIns cDel op + editPathCost cSub cIns cDel rest

@[simp, grind =] theorem editPathCost_nil (cSub : α → α → ℝ) (cIns cDel : α → ℝ) (x : List α) :
    editPathCost cSub cIns cDel (.nil x) = 0 := rfl

@[simp, grind =] theorem editPathCost_cons (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    {x y z : List α} (op : EditOp α) (h : applyEditOp op x = some y) (rest : EditPath α y z) :
    editPathCost cSub cIns cDel (.cons op h rest) =
      editOpCost cSub cIns cDel op + editPathCost cSub cIns cDel rest := rfl

/-- Nonnegativity of `editPathCost` under `IsOMCost`. -/
theorem editPathCost_nonneg {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) {x y : List α} (π : EditPath α x y) :
    0 ≤ editPathCost cSub cIns cDel π := by
  induction π with
  | nil _ => exact le_rfl
  | cons op _ _ ih => exact add_nonneg (editOpCost_nonneg h op) ih

/-- Concatenation of two edit paths. -/
def EditPath.trans {x y z : List α} : EditPath α x y → EditPath α y z → EditPath α x z
  | .nil _, q => q
  | .cons op h rest, q => .cons op h (rest.trans q)

/-- Edit path cost is additive under concatenation. -/
@[simp] theorem editPathCost_trans (cSub : α → α → ℝ) (cIns cDel : α → ℝ) {x y z : List α}
    (p : EditPath α x y) (q : EditPath α y z) :
    editPathCost cSub cIns cDel (p.trans q) =
      editPathCost cSub cIns cDel p + editPathCost cSub cIns cDel q := by
  induction p with
  | nil _ => simp [EditPath.trans]
  | cons op h rest ih => simp [EditPath.trans, ih, add_assoc]

theorem list_insertIdx_append_left (pref x : List α) (k : ℕ) (b : α) :
    (pref ++ x).insertIdx (pref.length + k) b = pref ++ x.insertIdx k b := by
  induction pref with
  | nil => simp
  | cons c pref ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.insertIdx_succ_cons, ih]; rfl

private def editPathToNil : (x : List α) → EditPath α x []
  | [] => .nil []
  | a :: x =>
    have hop : applyEditOp (.del 0 a) (a :: x) = some x := by
      dsimp [applyEditOp]; rw [List.getElem?_cons_zero, ite_eq_left rfl]
    .cons (.del 0 a) hop (editPathToNil x)

private def editPathFromNil (y : List α) : EditPath α [] y :=
  @List.reverseRecOn _ (fun y ↦ EditPath α [] y) y (.nil []) fun y b ih ↦
    have hop : applyEditOp (.ins y.length b) y = some (y ++ [b]) := by
      classical
      dsimp [applyEditOp]
      rw [ite_eq_left le_rfl]
      have h1 := list_insertIdx_append_left y [] 0 b
      simpa only [List.append_nil, Nat.add_zero, List.insertIdx_zero] using congrArg some h1
    ih.trans (.cons (.ins y.length b) hop (.nil _))

/-- Every pair of finite strings admits an edit path between them. -/
theorem editPath_nonempty (x y : List α) : Nonempty (EditPath α x y) :=
  ⟨(editPathToNil x).trans (editPathFromNil y)⟩

theorem list_insertIdx_append_right {pref : List α} (x : List α) {k : ℕ}
    (hk : k ≤ pref.length) (b : α) :
    (pref ++ x).insertIdx k b = pref.insertIdx k b ++ x := by
  induction pref generalizing k with
  | nil => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | cons c pref ih =>
    cases k with
    | zero => rfl
    | succ k => simp [List.insertIdx_succ_cons, ih (Nat.succ_le_succ_iff.1 hk)]

theorem list_eraseIdx_append_self (pref : List α) (a₀ : α) (u : List α) :
    (pref ++ a₀ :: u).eraseIdx pref.length = pref ++ u := by
  induction pref with
  | nil => rfl
  | cons c pref ih => simp [List.eraseIdx_cons_succ, ih]

/-- Optimal Matching dissimilarity `d_OM(x, y)` between finite strings `x, y : List α`, defined as
the infimum of costs of edit paths from `x` to `y`. -/
def omDissim (cSub : α → α → ℝ) (cIns cDel : α → ℝ) (x y : List α) : ℝ :=
  sInf {r : ℝ | ∃ π : EditPath α x y, editPathCost cSub cIns cDel π = r}

/-- Definitional equation for `omDissim`. -/
theorem omDissim_def (cSub : α → α → ℝ) (cIns cDel : α → ℝ) (x y : List α) :
    omDissim cSub cIns cDel x y =
      sInf {r : ℝ | ∃ π : EditPath α x y, editPathCost cSub cIns cDel π = r} := rfl

/-- Optimal Matching distance/dissimilarity on equal-length vectors `Fin n → α`. -/
def omDistVec (cSub : α → α → ℝ) (cIns cDel : α → ℝ) {n : ℕ} (x y : Fin n → α) : ℝ :=
  omDissim cSub cIns cDel (List.ofFn x) (List.ofFn y)

/-- Definitional equation for `omDistVec`. -/
theorem omDistVec_def (cSub : α → α → ℝ) (cIns cDel : α → ℝ) {n : ℕ} (x y : Fin n → α) :
    omDistVec cSub cIns cDel x y = omDissim cSub cIns cDel (List.ofFn x) (List.ofFn y) := rfl

end EditOperations

/-! ### 3. Gap-Augmented Alphabet and Extended Metric -/

section GapAlphabet

variable {α : Type*}

/-- Extended cost function `\bar d` on `Option α` (where `none` represents the gap symbol `\bot`).
-/
def dBar (cSub : α → α → ℝ) (δ : α → ℝ) : Option α → Option α → ℝ
  | some a, some b => cSub a b
  | some a, none => δ a
  | none, some b => δ b
  | none, none => 0

@[simp, grind =] theorem dBar_some_some (cSub : α → α → ℝ) (δ : α → ℝ) (a b : α) :
    dBar cSub δ (some a) (some b) = cSub a b := rfl

@[simp, grind =] theorem dBar_some_none (cSub : α → α → ℝ) (δ : α → ℝ) (a : α) :
    dBar cSub δ (some a) none = δ a := rfl

@[simp, grind =] theorem dBar_none_some (cSub : α → α → ℝ) (δ : α → ℝ) (b : α) :
    dBar cSub δ none (some b) = δ b := rfl

@[simp, grind =] theorem dBar_none_none (cSub : α → α → ℝ) (δ : α → ℝ) :
    dBar cSub δ none none = 0 := rfl

/-- Nonnegativity of `dBar` under a metric OM cost scheme. -/
theorem dBar_nonneg {cSub : α → α → ℝ} {δ : α → ℝ} (h : IsMetricOMCost cSub δ δ)
    (x y : Option α) : 0 ≤ dBar cSub δ x y := by
  cases x <;> cases y
  · exact le_rfl
  · exact (h.ins_pos _).le
  · exact (h.ins_pos _).le
  · exact h.sub_nonneg _ _

/-- Diagonal vanishing of `dBar` under a metric OM cost scheme. -/
theorem dBar_self {cSub : α → α → ℝ} {δ : α → ℝ} (h : IsMetricOMCost cSub δ δ)
    (x : Option α) : dBar cSub δ x x = 0 := by cases x <;> simp [h.sub_self]

/-- Symmetry of `dBar` under a metric OM cost scheme. -/
theorem dBar_comm {cSub : α → α → ℝ} {δ : α → ℝ} (h : IsMetricOMCost cSub δ δ)
    (x y : Option α) : dBar cSub δ x y = dBar cSub δ y x := by
  cases x <;> cases y <;> simp [h.sub_symm]

/-- Triangle inequality for `dBar` on `Option α` under a metric OM cost scheme. -/
theorem dBar_triangle {cSub : α → α → ℝ} {δ : α → ℝ} (h : IsMetricOMCost cSub δ δ)
    (x y z : Option α) : dBar cSub δ x z ≤ dBar cSub δ x y + dBar cSub δ y z := by
  cases x <;> cases y <;> cases z
  · simp
  · simp
  · rename_i b; simp only [dBar_none_some, dBar_some_none, dBar_none_none]; linarith [h.ins_pos b]
  · rename_i b c; simp only [dBar_none_some, dBar_some_some]
    rw [add_comm, h.sub_symm b c]; exact h.ins_le_sub_add_ins c b
  · simp
  · exact h.sub_le_ins_add_ins _ _
  · exact h.ins_le_sub_add_ins _ _
  · exact h.sub_triangle _ _ _

/-- Definiteness of `dBar` on `Option α` under a metric OM cost scheme. -/
theorem eq_of_dBar_eq_zero {cSub : α → α → ℝ} {δ : α → ℝ} (h : IsMetricOMCost cSub δ δ)
    {x y : Option α} (hxy : dBar cSub δ x y = 0) : x = y := by
  cases x with
  | none => cases y with | none => rfl | some b => exact absurd hxy (h.ins_pos b).ne'
  | some a => cases y with
    | none => exact absurd hxy (h.ins_pos a).ne'
    | some b => congr 1; by_contra hab; exact absurd hxy (h.sub_pos_of_ne a b hab).ne'

/-- The gap-augmented alphabet `\Sigma_\bot = \Sigma \cup \{\bot\}` equipped with the metric
induced by a metric OM cost scheme `(cSub, \delta)`. -/
@[ext]
structure GapAlphabet (α : Type*) (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) where
  /-- Underlying `Option α` value (`none` corresponds to the gap symbol `\bot`). -/
  toOption : Option α

/-- Canonical `MetricSpace` instance on `GapAlphabet`. -/
instance instMetricSpaceGapAlphabet (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : MetricSpace (GapAlphabet α cSub δ h) where
  dist x y := dBar cSub δ x.toOption y.toOption
  dist_self x := dBar_self h x.toOption
  dist_comm x y := dBar_comm h x.toOption y.toOption
  dist_triangle x y z := dBar_triangle h x.toOption y.toOption z.toOption
  eq_of_dist_eq_zero hxy := GapAlphabet.ext (eq_of_dBar_eq_zero h hxy)

/-- Distance formula on `GapAlphabet`. -/
@[simp, grind =] theorem gapAlphabet_dist_eq (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) (x y : GapAlphabet α cSub δ h) :
    dist x y = dBar cSub δ x.toOption y.toOption := rfl

/-- Canonical equivalence between `GapAlphabet α cSub δ h` and `Option α`. -/
def gapAlphabetEquivOption (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : GapAlphabet α cSub δ h ≃ Option α where
  toFun := GapAlphabet.toOption; invFun := GapAlphabet.mk
  left_inv _ := rfl; right_inv _ := rfl

/-- Canonical `Fintype` instance on `GapAlphabet` when `α` is finite. -/
instance instFintypeGapAlphabet [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : Fintype (GapAlphabet α cSub δ h) :=
  Fintype.ofEquiv (Option α) (gapAlphabetEquivOption cSub δ h).symm

/-- Canonical `DecidableEq` instance on `GapAlphabet` when `α` has decidable equality. -/
instance instDecidableEqGapAlphabet [DecidableEq α] (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : DecidableEq (GapAlphabet α cSub δ h)
  | ⟨a⟩, ⟨b⟩ => match decEq a b with
    | isTrue hab => isTrue (by subst hab; rfl)
    | isFalse hab => isFalse (fun h1 ↦ hab (congrArg GapAlphabet.toOption h1))

/-- Canonical `Inhabited` instance on `GapAlphabet` pointed at the gap symbol. -/
instance instInhabitedGapAlphabet (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : Inhabited (GapAlphabet α cSub δ h) := ⟨⟨none⟩⟩

/-- Canonical discrete `MeasurableSpace` instance on `GapAlphabet`. -/
instance instMeasurableSpaceGapAlphabet (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : MeasurableSpace (GapAlphabet α cSub δ h) := ⊤

/-- Canonical `MeasurableSingletonClass` instance on `GapAlphabet`. -/
instance instMeasurableSingletonClassGapAlphabet (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : MeasurableSingletonClass (GapAlphabet α cSub δ h) :=
  ⟨fun _ ↦ trivial⟩

/-- Canonical `OpensMeasurableSpace` instance on `GapAlphabet`. -/
instance instOpensMeasurableSpaceGapAlphabet (cSub : α → α → ℝ) (δ : α → ℝ)
    (h : IsMetricOMCost cSub δ δ) : OpensMeasurableSpace (GapAlphabet α cSub δ h) :=
  ⟨fun _ _ ↦ trivial⟩

end GapAlphabet

end Papers.arxiv_2609_21985
