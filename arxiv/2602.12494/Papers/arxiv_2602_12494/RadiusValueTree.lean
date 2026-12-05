module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2602_12494.CenteredPath
public import Papers.arxiv_2602_12494.TildeCH2Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius-Value Trees and Subtree Involution

This module formalizes rooted plane ternary labeled trees
(`Papers.arxiv_2602_12494.PlaneTernaryTree`), radius-value trees
(`Papers.arxiv_2602_12494.PlaneTernaryTree.IsRVTree`), the finite tree families
$\mathrm{RV}_{n;2}$ (`Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoSet`), $\mathrm{RV}_{n;2}(k)$
(`Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoValSet`), $\mathrm{RV}_{n;2}^+$
(`Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoPosSet`), and $\mathrm{RV}_{n;2}'$
(`Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoPrimeSet`), the subtree-preserving involution
$\mathrm{Inv}$ (`Papers.arxiv_2602_12494.PlaneTernaryTree.inv`), the tree index and radius
functions (`Papers.arxiv_2602_12494.PlaneTernaryTree.ind`,
`Papers.arxiv_2602_12494.PlaneTernaryTree.rad`,
`Papers.arxiv_2602_12494.PlaneTernaryTree.radPair`), the sharp maximum-value tree
(`Papers.arxiv_2602_12494.PlaneTernaryTree.maxRVTree`), and the range-path and node-embedding
constructors (`Papers.arxiv_2602_12494.PlaneTernaryTree.rangePath`,
`Papers.arxiv_2602_12494.PlaneTernaryTree.nodeEmb`) from Sections 4 and 5 of Mario DeFranco,
*"On recurrence relations arising from NRS(2) applied to a cubic polynomial"*
(`arXiv:2602.12494v1`).

## Main declarations

* `Papers.arxiv_2602_12494.PlaneTernaryTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.height`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.AllLeavesEq`: rooted plane ternary labeled trees,
  root value, height, and uniform leaf-label predicate.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.IsRVTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.sgn`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.mem_rvTwoSet_iff`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoValSet`: radius-value trees of height $n$, tree
  sign $\mathrm{sgn}(T) \in \{\pm 1\}$, and the finite sets $\mathrm{RV}_{n;2}$ and
  $\mathrm{RV}_{n;2}(k)$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.inv`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.inv_inv`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.IsRVTree.inv`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_inv_of_mem_rvTwoSet`: the involution
  $\mathrm{Inv}$ on radius-value trees and its reflection formula
  $\mathrm{val}(\mathrm{Inv}(T)) = 2^{n + 1} - j$ on $\mathrm{RV}_{n;2}$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.ind`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rad`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.radPair`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.IsRVPosTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoPosSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoPrimeSet`: tree index $\mathrm{ind}(T)$, tree
  radius $\mathrm{rad}(T)$, and the positive-sign subfamilies $\mathrm{RV}_{n;2}^+$ and
  $\mathrm{RV}_{n;2}'$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.radUnshifted`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.exists_counterexample_unshifted_rad_partition`:
  witness showing that passing the unshifted root value $\mathrm{val}(T)$ rather than the offset
  $\mathrm{val}(T) - \mathrm{val}(T_1) - \mathrm{val}(T_3)$ into $\rho$ precludes any centered-path
  partition already at $n = 1$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.maxRVTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.maxRVTree_mem_rvTwoPosSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.abs_val_le_of_mem_rvTwoSet`: the extremal tree
  achieving the sharp maximum root value $2 \cdot 3^n$ and radius $2(3^n - 2^n)$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.rangePath`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.nodeEmb`: canonical range centered path $P_{T_2}$
  and injective ternary node constructor embedding.

## Source correspondence

* Section 4, Definition 5 (`arXiv:2602.12494v1`, lines 511–536):
  `Papers.arxiv_2602_12494.PlaneTernaryTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.height`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.AllLeavesEq`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.IsRVTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.sgn`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.mem_rvTwoSet_iff`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoValSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.inv`.
* Section 4, Definition 6 (`arXiv:2602.12494v1`, lines 538–565) and Section 5 (line 824):
  `Papers.arxiv_2602_12494.PlaneTernaryTree.ind`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rad`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.radPair`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.IsRVPosTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoPosSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoPrimeSet`.
* Section 4, Remark 3 (`arXiv:2602.12494v1`, lines 567–569):
  `Papers.arxiv_2602_12494.PlaneTernaryTree.height_inv`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.IsRVTree.inv`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.inv_mem_rvTwoSet_iff`.
* Section 4, Lemma 8 (`\label{l inv on 2}`, `arXiv:2602.12494v1`, lines 571–602):
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_inv_add_val_of_mem_rvTwoSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_inv_of_mem_rvTwoSet`.
* Section 5, Theorem 2 (`\label{t partition}`, `arXiv:2602.12494v1`, lines 847–866):
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rangePath`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.nodeEmb`.
* Section 5, extremal root value in Corollary 1 (`\label{c partition}`, `arXiv:2602.12494v1`,
  lines 927–930): `Papers.arxiv_2602_12494.PlaneTernaryTree.maxRVTree`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.maxRVTree_mem_rvTwoPosSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.abs_val_le_of_mem_rvTwoSet`.

## Formalization Notes

* Section 4, Definition 6 (`arXiv:2602.12494v1`, lines 544–547): after writing $T = (l, T_1, T_2,
  T_3)$ with $\mathrm{val}(T) = l$ in Definition 5 (line 518), Definition 6 writes "For $T = (j,
  T_1, T_2, T_3)$ define $\mathrm{rad}(T) = \rho(\mathrm{rad}(T_1, T_3), \tau(\mathrm{val}(T_2)),
  \mathrm{ind}(T_1) + \mathrm{ind}(T_3), j)$", using the tuple shorthand $(j, T_1, T_2, T_3)$ from
  lines 850 and 859 where $j = \mathrm{val}(T) - \mathrm{val}(T_1) - \mathrm{val}(T_3)$ denotes the
  centered offset rather than $\mathrm{val}(T)$ (and in line 866 of the proof of Theorem 2, the
  third argument of $\rho$ is written $\mathrm{val}(T_1) + \mathrm{val}(T_3)$ in place of
  $\mathrm{ind}(T_1) + \mathrm{ind}(T_3)$ from line 546). Accordingly,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rad` passes `l - T₁.val - T₃.val` as the fourth
  argument and `T₁.ind + T₃.ind` as the third argument of `CenteredPath.rho`. If the unshifted root
  label `l` were passed as the fourth argument
  (`Papers.arxiv_2602_12494.PlaneTernaryTree.radUnshifted`), then at $n = 1$ the three trees of
  $\mathrm{RV}_{1;2} = \mathrm{RV}_{1;2}^+$ would have unshifted radii $\{2, 4, 6\}$, and any
  centered path of radius $4$ has $5 > 3 = |\mathrm{RV}_{1;2}|$ vertices, so no centered-path
  partition of $\mathrm{RV}_{1;2}$ could satisfy Theorem 2(iii)
  (`Papers.arxiv_2602_12494.PlaneTernaryTree.exists_counterexample_unshifted_rad_partition`).
-/

@[expose] public section

namespace Papers.arxiv_2602_12494

/-- A rooted plane ternary tree with vertices labeled by `α`, either a single labeled leaf or an
internal root labeled by `α` with ordered `left`, `mid`, and `right` subtrees. -/
inductive PlaneTernaryTree (α : Type*) : Type _
  /-- A height-`0` leaf vertex carrying `label`. -/
  | leaf (label : α) : PlaneTernaryTree α
  /-- An internal root carrying `label` and ordered `left`, `mid`, and `right` subtrees. -/
  | node (label : α) (left mid right : PlaneTernaryTree α) : PlaneTernaryTree α
  deriving DecidableEq, Repr

namespace PlaneTernaryTree

section Polymorphic

variable {α : Type*}

/-- The root label $\mathrm{val}(T)$ of a plane ternary tree $T$. -/
def val : PlaneTernaryTree α → α
  | .leaf l => l
  | .node l _ _ _ => l

/-- Case-split formula for `PlaneTernaryTree.val`. -/
theorem val_def (T : PlaneTernaryTree α) :
    T.val = match T with | .leaf l => l | .node l _ _ _ => l := by cases T <;> rfl

@[simp, grind =] theorem val_leaf (l : α) : (leaf l).val = l := rfl

@[simp, grind =]
theorem val_node (l : α) (T₁ T₂ T₃ : PlaneTernaryTree α) : (node l T₁ T₂ T₃).val = l := rfl

/-- The height of a plane ternary tree, equal to `0` on leaves and `1` plus the maximum child
height on internal nodes. -/
def height : PlaneTernaryTree α → ℕ
  | .leaf _ => 0
  | .node _ T₁ T₂ T₃ => max T₁.height (max T₂.height T₃.height) + 1

/-- Recursive formula for `PlaneTernaryTree.height`. -/
theorem height_def (T : PlaneTernaryTree α) :
    T.height = match T with
      | .leaf _ => 0
      | .node _ T₁ T₂ T₃ => max T₁.height (max T₂.height T₃.height) + 1 := by cases T <;> rfl

@[simp, grind =] theorem height_leaf (l : α) : (leaf l).height = 0 := rfl

@[simp, grind =]
theorem height_node (l : α) (T₁ T₂ T₃ : PlaneTernaryTree α) :
    (node l T₁ T₂ T₃).height = max T₁.height (max T₂.height T₃.height) + 1 := rfl

/-- Predicate asserting that every leaf vertex of a plane ternary tree carries the label `a`. -/
def AllLeavesEq (a : α) : PlaneTernaryTree α → Prop
  | .leaf l => l = a
  | .node _ T₁ T₂ T₃ => T₁.AllLeavesEq a ∧ T₂.AllLeavesEq a ∧ T₃.AllLeavesEq a

/-- Recursive characterization of `PlaneTernaryTree.AllLeavesEq`. -/
theorem allLeavesEq_def (a : α) (T : PlaneTernaryTree α) :
    T.AllLeavesEq a ↔ match T with
      | .leaf l => l = a
      | .node _ T₁ T₂ T₃ => T₁.AllLeavesEq a ∧ T₂.AllLeavesEq a ∧ T₃.AllLeavesEq a := by
  cases T <;> rfl

@[simp, grind =] theorem allLeavesEq_leaf {a l : α} : (leaf l).AllLeavesEq a ↔ l = a := Iff.rfl

@[simp, grind =]
theorem allLeavesEq_node {a l : α} {T₁ T₂ T₃ : PlaneTernaryTree α} :
    (node l T₁ T₂ T₃).AllLeavesEq a ↔
      T₁.AllLeavesEq a ∧ T₂.AllLeavesEq a ∧ T₃.AllLeavesEq a := Iff.rfl

end Polymorphic

section RVTree

/-- Predicate `IsRVTree n T` stating that `T` is a radius-value tree of height `n` ($T \in
\mathrm{RV}_n$): all vertex labels are even integers, leaves have height `0`, and each internal
node $(l, T_1, T_2, T_3)$ of height $n + 1$ has subtrees in $\mathrm{RV}_n$ satisfying
$|l - \mathrm{val}(T_1) - \mathrm{val}(T_3)| \le \tau(\mathrm{val}(T_2))$. -/
def IsRVTree : ℕ → PlaneTernaryTree ℤ → Prop
  | 0, .leaf l => Even l
  | 0, .node _ _ _ _ => False
  | _ + 1, .leaf _ => False
  | n + 1, .node l T₁ T₂ T₃ =>
    Even l ∧ IsRVTree n T₁ ∧ IsRVTree n T₂ ∧ IsRVTree n T₃ ∧
      |l - T₁.val - T₃.val| ≤ tau T₂.val

@[simp, grind =] theorem isRVTree_zero_leaf {l : ℤ} : IsRVTree 0 (.leaf l) ↔ Even l := Iff.rfl

@[simp]
theorem not_isRVTree_zero_node (l : ℤ) (T₁ T₂ T₃ : PlaneTernaryTree ℤ) :
    ¬IsRVTree 0 (.node l T₁ T₂ T₃) := id

@[simp] theorem not_isRVTree_succ_leaf (n : ℕ) (l : ℤ) : ¬IsRVTree (n + 1) (.leaf l) := id

@[simp, grind =]
theorem isRVTree_succ_node {n : ℕ} {l : ℤ} {T₁ T₂ T₃ : PlaneTernaryTree ℤ} :
    IsRVTree (n + 1) (.node l T₁ T₂ T₃) ↔
      Even l ∧ IsRVTree n T₁ ∧ IsRVTree n T₂ ∧ IsRVTree n T₃ ∧
        |l - T₁.val - T₃.val| ≤ tau T₂.val := Iff.rfl

/-- Height-`0` characterization of `PlaneTernaryTree.IsRVTree`. -/
theorem isRVTree_zero_iff {T : PlaneTernaryTree ℤ} :
    IsRVTree 0 T ↔ ∃ l : ℤ, T = .leaf l ∧ Even l := by cases T <;> simp

/-- Successor-height characterization of `PlaneTernaryTree.IsRVTree`. -/
theorem isRVTree_succ_iff {n : ℕ} {T : PlaneTernaryTree ℤ} :
    IsRVTree (n + 1) T ↔
      ∃ (l : ℤ) (T₁ T₂ T₃ : PlaneTernaryTree ℤ),
        T = .node l T₁ T₂ T₃ ∧ Even l ∧ IsRVTree n T₁ ∧ IsRVTree n T₂ ∧ IsRVTree n T₃ ∧
          |l - T₁.val - T₃.val| ≤ tau T₂.val := by cases T <;> simp

/-- Every radius-value tree has an even root value. -/
theorem IsRVTree.even_val {n : ℕ} {T : PlaneTernaryTree ℤ} (h : IsRVTree n T) : Even T.val := by
  cases n with
  | zero => rcases isRVTree_zero_iff.mp h with ⟨l, rfl, hl⟩; exact hl
  | succ n => rcases isRVTree_succ_iff.mp h with ⟨l, _, _, _, rfl, hl, -⟩; exact hl

/-- Every tree in $\mathrm{RV}_n$ has height $n$. -/
theorem IsRVTree.height_eq {n : ℕ} {T : PlaneTernaryTree ℤ} (h : IsRVTree n T) : T.height = n := by
  induction n generalizing T with
  | zero => rcases isRVTree_zero_iff.mp h with ⟨l, rfl, -⟩; rfl
  | succ n ih =>
    rcases isRVTree_succ_iff.mp h with ⟨l, T₁, T₂, T₃, rfl, -, h₁, h₂, h₃, -⟩
    simp [ih h₁, ih h₂, ih h₃]

/-- The root value of a radius-value tree is never equal to $-1$. -/
theorem IsRVTree.val_ne_neg_one {n : ℕ} {T : PlaneTernaryTree ℤ} (h : IsRVTree n T) :
    T.val ≠ -1 := by rcases h.even_val with ⟨k, hk⟩; omega

/-- For any radius-value tree $T$, $\tau(\mathrm{val}(T)) \ge 0$. -/
theorem IsRVTree.tau_val_nonneg {n : ℕ} {T : PlaneTernaryTree ℤ} (h : IsRVTree n T) :
    0 ≤ tau T.val :=
  tau_nonneg_of_ne_neg_one h.val_ne_neg_one

/-- The recursive sign $\mathrm{sgn}(T)$ of an integer-labeled plane ternary tree, equal to `1` on
leaves and $\mathrm{sgn}(\mathrm{val}(T_2) + 1) \mathrm{sgn}(T_1) \mathrm{sgn}(T_2)
\mathrm{sgn}(T_3)$ on internal nodes. -/
def sgn : PlaneTernaryTree ℤ → ℤ
  | .leaf _ => 1
  | .node _ T₁ T₂ T₃ => Int.sign (T₂.val + 1) * T₁.sgn * T₂.sgn * T₃.sgn

/-- Recursive formula for `PlaneTernaryTree.sgn`. -/
theorem sgn_def (T : PlaneTernaryTree ℤ) :
    T.sgn = match T with
      | .leaf _ => 1
      | .node _ T₁ T₂ T₃ => Int.sign (T₂.val + 1) * T₁.sgn * T₂.sgn * T₃.sgn := by
  cases T <;> rfl

@[simp, grind =] theorem sgn_leaf (l : ℤ) : (leaf l).sgn = 1 := rfl

@[simp, grind =]
theorem sgn_node (l : ℤ) (T₁ T₂ T₃ : PlaneTernaryTree ℤ) :
    (node l T₁ T₂ T₃).sgn = Int.sign (T₂.val + 1) * T₁.sgn * T₂.sgn * T₃.sgn := rfl

private lemma mul_unit_int {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Every radius-value tree $T \in \mathrm{RV}_n$ has sign $\mathrm{sgn}(T) \in \{1, -1\}$. -/
theorem IsRVTree.sgn_eq_one_or_neg_one {n : ℕ} {T : PlaneTernaryTree ℤ} (h : IsRVTree n T) :
    T.sgn = 1 ∨ T.sgn = -1 := by
  induction n generalizing T with
  | zero => rcases isRVTree_zero_iff.mp h with ⟨l, rfl, -⟩; exact Or.inl rfl
  | succ n ih =>
    rcases isRVTree_succ_iff.mp h with ⟨l, T₁, T₂, T₃, rfl, -, h₁, h₂, h₃, -⟩
    have hs₂ : Int.sign (T₂.val + 1) = 1 ∨ Int.sign (T₂.val + 1) = -1 := by
      rcases lt_or_gt_of_ne h₂.val_ne_neg_one with hlt | hgt
      · exact Or.inr (Int.sign_eq_neg_one_of_neg (by omega))
      · exact Or.inl (Int.sign_eq_one_of_pos (by omega))
    rw [sgn_node]
    exact mul_unit_int (mul_unit_int (mul_unit_int hs₂ (ih h₁)) (ih h₂)) (ih h₃)

/-- The finite set $\mathrm{RV}_{n;2}$ of radius-value trees of height $n$ whose leaves all carry
the label `2`. -/
def rvTwoSet : ℕ → Finset (PlaneTernaryTree ℤ)
  | 0 => {.leaf 2}
  | n + 1 =>
    (rvTwoSet n ×ˢ (rvTwoSet n ×ˢ rvTwoSet n)).biUnion fun ⟨T₁, T₂, T₃⟩ ↦
      (CenteredPath.indexSet (tau T₂.val).toNat).image fun j ↦
        .node (T₁.val + T₃.val + j) T₁ T₂ T₃

@[simp] theorem rvTwoSet_zero : rvTwoSet 0 = {.leaf 2} := rfl

/-- Recursive unfolding formula for `PlaneTernaryTree.rvTwoSet` at height `n + 1`. -/
theorem rvTwoSet_succ (n : ℕ) :
    rvTwoSet (n + 1) =
      (rvTwoSet n ×ˢ (rvTwoSet n ×ˢ rvTwoSet n)).biUnion fun ⟨T₁, T₂, T₃⟩ ↦
        (CenteredPath.indexSet (tau T₂.val).toNat).image fun j ↦
          .node (T₁.val + T₃.val + j) T₁ T₂ T₃ := rfl

/-- Exact faithfulness characterization of $\mathrm{RV}_{n;2}$: a plane ternary tree belongs to
`rvTwoSet n` if and only if it is a radius-value tree of height `n` whose leaves all carry label
`2`. -/
@[grind =]
theorem mem_rvTwoSet_iff {n : ℕ} {T : PlaneTernaryTree ℤ} :
    T ∈ rvTwoSet n ↔ IsRVTree n T ∧ T.AllLeavesEq 2 := by
  induction n generalizing T with
  | zero =>
    cases T with
    | leaf l =>
      simp only [rvTwoSet_zero, Finset.mem_singleton, leaf.injEq, isRVTree_zero_leaf,
        allLeavesEq_leaf]
      exact ⟨fun h ↦ ⟨h ▸ even_two, h⟩, fun ⟨_, h⟩ ↦ h⟩
    | node l T₁ T₂ T₃ => simp [rvTwoSet_zero]
  | succ n ih =>
    cases T with
    | leaf l => simp [rvTwoSet_succ]
    | node l T₁ T₂ T₃ =>
      simp only [rvTwoSet_succ, Finset.mem_biUnion, Finset.mem_product, Prod.exists,
        Finset.mem_image]
      constructor
      · rintro ⟨S₁, S₂, S₃, ⟨hS₁, hS₂, hS₃⟩, j, hj_mem, heq⟩
        injection heq with hl_eq h₁_eq h₂_eq h₃_eq
        subst h₁_eq h₂_eq h₃_eq
        rcases ih.mp hS₁ with ⟨hrv₁, hleaf₁⟩
        rcases ih.mp hS₂ with ⟨hrv₂, hleaf₂⟩
        rcases ih.mp hS₃ with ⟨hrv₃, hleaf₃⟩
        rw [CenteredPath.mem_indexSet_iff, Int.toNat_of_nonneg hrv₂.tau_val_nonneg] at hj_mem
        rcases hj_mem with ⟨hj_lo, hj_hi, hj_even⟩
        have htau_even : Even (tau S₂.val) := even_tau_iff.mpr hrv₂.even_val
        have hl_even : Even l := by
          rcases hrv₁.even_val with ⟨a, ha⟩
          rcases hrv₃.even_val with ⟨c, hc⟩
          rcases htau_even with ⟨b, hb⟩
          rcases hj_even with ⟨m, hm⟩
          exact ⟨a + c + m - b, by omega⟩
        exact ⟨⟨hl_even, hrv₁, hrv₂, hrv₃, abs_le.mpr ⟨by omega, by omega⟩⟩,
          hleaf₁, hleaf₂, hleaf₃⟩
      · rintro ⟨⟨hl_even, hrv₁, hrv₂, hrv₃, hbound⟩, hleaf₁, hleaf₂, hleaf₃⟩
        refine ⟨T₁, T₂, T₃, ⟨ih.mpr ⟨hrv₁, hleaf₁⟩, ih.mpr ⟨hrv₂, hleaf₂⟩, ih.mpr ⟨hrv₃, hleaf₃⟩⟩,
          l - T₁.val - T₃.val, ?_, by congr 1; ring⟩
        rw [CenteredPath.mem_indexSet_iff, Int.toNat_of_nonneg hrv₂.tau_val_nonneg]
        rw [abs_le] at hbound
        have htau_even : Even (tau T₂.val) := even_tau_iff.mpr hrv₂.even_val
        rcases hl_even with ⟨m, hm⟩
        rcases hrv₁.even_val with ⟨a, ha⟩
        rcases hrv₃.even_val with ⟨c, hc⟩
        rcases htau_even with ⟨b, hb⟩
        exact ⟨hbound.1, hbound.2, ⟨m - a - c + b, by omega⟩⟩

/-- The finite subset $\mathrm{RV}_{n;2}(k)$ of trees in $\mathrm{RV}_{n;2}$ having root value $k$.
-/
def rvTwoValSet (n : ℕ) (k : ℤ) : Finset (PlaneTernaryTree ℤ) :=
  (rvTwoSet n).filter fun T ↦ T.val = k

/-- Definitional expansion of `PlaneTernaryTree.rvTwoValSet`. -/
theorem rvTwoValSet_def (n : ℕ) (k : ℤ) :
    rvTwoValSet n k = (rvTwoSet n).filter fun T ↦ T.val = k := rfl

@[simp, grind =]
theorem mem_rvTwoValSet_iff {n : ℕ} {k : ℤ} {T : PlaneTernaryTree ℤ} :
    T ∈ rvTwoValSet n k ↔ T ∈ rvTwoSet n ∧ T.val = k := Finset.mem_filter

/-- The subtree-preserving involution $\mathrm{Inv}$ on integer-labeled plane ternary trees, fixing
leaves and sending $(\mathrm{val}(T_1) + \mathrm{val}(T_3) + j, T_1, T_2, T_3)$ to
$(\mathrm{val}(\mathrm{Inv}(T_1)) + \mathrm{val}(\mathrm{Inv}(T_3)) - j, \mathrm{Inv}(T_1), T_2,
\mathrm{Inv}(T_3))$. -/
def inv : PlaneTernaryTree ℤ → PlaneTernaryTree ℤ
  | .leaf l => .leaf l
  | .node l T₁ T₂ T₃ =>
    .node ((inv T₁).val + (inv T₃).val - (l - T₁.val - T₃.val)) (inv T₁) T₂ (inv T₃)

/-- Recursive formula for `PlaneTernaryTree.inv`. -/
theorem inv_def (T : PlaneTernaryTree ℤ) :
    T.inv = match T with
      | .leaf l => .leaf l
      | .node l T₁ T₂ T₃ =>
        .node ((inv T₁).val + (inv T₃).val - (l - T₁.val - T₃.val)) (inv T₁) T₂ (inv T₃) := by
  cases T <;> rfl

@[simp, grind =] theorem inv_leaf (l : ℤ) : (leaf l).inv = leaf l := rfl

@[simp, grind =]
theorem inv_node (l : ℤ) (T₁ T₂ T₃ : PlaneTernaryTree ℤ) :
    (node l T₁ T₂ T₃).inv =
      node (T₁.inv.val + T₃.inv.val - (l - T₁.val - T₃.val)) T₁.inv T₂ T₃.inv := rfl

/-- `PlaneTernaryTree.inv` is an involution on all integer-labeled plane ternary trees. -/
@[simp]
theorem inv_inv (T : PlaneTernaryTree ℤ) : T.inv.inv = T := by
  induction T with
  | leaf l => rfl
  | node l T₁ T₂ T₃ ih₁ _ ih₃ =>
    simp only [inv_node, ih₁, ih₃]
    congr 1; ring

/-- `PlaneTernaryTree.inv` preserves the height of every plane ternary tree. -/
@[simp]
theorem height_inv (T : PlaneTernaryTree ℤ) : T.inv.height = T.height := by
  induction T with
  | leaf l => rfl
  | node l T₁ T₂ T₃ ih₁ _ ih₃ => simp [ih₁, ih₃]

/-- `PlaneTernaryTree.inv` preserves leaf labels. -/
@[simp]
theorem allLeavesEq_inv {a : ℤ} {T : PlaneTernaryTree ℤ} :
    T.inv.AllLeavesEq a ↔ T.AllLeavesEq a := by
  induction T with
  | leaf l => rfl
  | node l T₁ T₂ T₃ ih₁ _ ih₃ => simp [ih₁, ih₃]

/-- `PlaneTernaryTree.inv` preserves the sign $\mathrm{sgn}(T)$ of every plane ternary tree. -/
@[simp]
theorem sgn_inv (T : PlaneTernaryTree ℤ) : T.inv.sgn = T.sgn := by
  induction T with
  | leaf l => rfl
  | node l T₁ T₂ T₃ ih₁ _ ih₃ => simp [ih₁, ih₃]

/-- `PlaneTernaryTree.inv` maps $\mathrm{RV}_n$ to itself because it preserves subtree heights and
leaves the range-determiner subtree $T_2$ unchanged. -/
theorem IsRVTree.inv {n : ℕ} {T : PlaneTernaryTree ℤ} (h : IsRVTree n T) : IsRVTree n T.inv := by
  induction n generalizing T with
  | zero => rcases isRVTree_zero_iff.mp h with ⟨l, rfl, hl⟩; exact hl
  | succ n ih =>
    rcases isRVTree_succ_iff.mp h with ⟨l, T₁, T₂, T₃, rfl, hl, h₁, h₂, h₃, hbound⟩
    have h₁' := ih h₁; have h₃' := ih h₃
    simp only [inv_node, isRVTree_succ_node]
    refine ⟨?_, h₁', h₂, h₃', ?_⟩
    · rcases h₁'.even_val with ⟨a', ha'⟩; rcases h₃'.even_val with ⟨c', hc'⟩
      rcases hl with ⟨m, hm⟩; rcases h₁.even_val with ⟨a, ha⟩; rcases h₃.even_val with ⟨c, hc⟩
      exact ⟨a' + c' - m + a + c, by omega⟩
    · rw [show T₁.inv.val + T₃.inv.val - (l - T₁.val - T₃.val) - T₁.inv.val - T₃.inv.val =
          -(l - T₁.val - T₃.val) by ring, abs_neg]
      exact hbound

/-- Membership in $\mathrm{RV}_{n;2}$ is invariant under `PlaneTernaryTree.inv`. -/
@[simp]
theorem inv_mem_rvTwoSet_iff {n : ℕ} {T : PlaneTernaryTree ℤ} :
    T.inv ∈ rvTwoSet n ↔ T ∈ rvTwoSet n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_rvTwoSet_iff.mp h with ⟨hrv, hleaf⟩
    simpa only [inv_inv] using mem_rvTwoSet_iff.mpr ⟨hrv.inv, allLeavesEq_inv.mpr hleaf⟩
  · rcases mem_rvTwoSet_iff.mp h with ⟨hrv, hleaf⟩
    exact mem_rvTwoSet_iff.mpr ⟨hrv.inv, allLeavesEq_inv.mpr hleaf⟩

/-- For every $T \in \mathrm{RV}_{n;2}$, the root values of $\mathrm{Inv}(T)$ and $T$ sum to
$2^{n + 2}$. -/
theorem val_inv_add_val_of_mem_rvTwoSet {n : ℕ} {T : PlaneTernaryTree ℤ} (hT : T ∈ rvTwoSet n) :
    T.inv.val + T.val = 2 ^ (n + 2) := by
  induction n generalizing T with
  | zero => rw [rvTwoSet_zero, Finset.mem_singleton] at hT; subst hT; norm_num
  | succ n ih =>
    rcases mem_rvTwoSet_iff.mp hT with ⟨hrv, hleaf⟩
    rcases isRVTree_succ_iff.mp hrv with ⟨l, T₁, T₂, T₃, rfl, -, h₁, -, h₃, -⟩
    rw [allLeavesEq_node] at hleaf
    have hs₁ := ih (mem_rvTwoSet_iff.mpr ⟨h₁, hleaf.1⟩)
    have hs₃ := ih (mem_rvTwoSet_iff.mpr ⟨h₃, hleaf.2.2⟩)
    simp only [inv_node, val_node]
    calc
      T₁.inv.val + T₃.inv.val - (l - T₁.val - T₃.val) + l
          = (T₁.inv.val + T₁.val) + (T₃.inv.val + T₃.val) := by ring
      _ = 2 ^ (n + 2) + 2 ^ (n + 2) := by rw [hs₁, hs₃]
      _ = 2 ^ (n + 3) := by ring

/-- Reflection formula for $\mathrm{val}(\mathrm{Inv}(T))$ on $\mathrm{RV}_{n;2}$: if
$\mathrm{val}(T) = 2^{n + 1} + j$, then $\mathrm{val}(\mathrm{Inv}(T)) = 2^{n + 1} - j$. -/
theorem val_inv_of_mem_rvTwoSet {n : ℕ} {T : PlaneTernaryTree ℤ} (hT : T ∈ rvTwoSet n)
    {j : ℤ} (hj : T.val = 2 ^ (n + 1) + j) : T.inv.val = 2 ^ (n + 1) - j := by
  have hsum := val_inv_add_val_of_mem_rvTwoSet hT
  have hpow : (2 : ℤ) ^ (n + 2) = 2 * (2 : ℤ) ^ (n + 1) := by ring
  omega

end RVTree

section RadiusAndPosSet

/-- The centered tree index $\mathrm{ind}(T) = \mathrm{val}(T) - 2^{\mathrm{height}(T) + 1}$. -/
def ind (T : PlaneTernaryTree ℤ) : ℤ := T.val - 2 ^ (T.height + 1)

/-- Definitional expansion of `PlaneTernaryTree.ind`. -/
theorem ind_def (T : PlaneTernaryTree ℤ) : T.ind = T.val - 2 ^ (T.height + 1) := rfl

/-- On any radius-value tree of height `n`, `T.ind = T.val - 2 ^ (n + 1)`. -/
theorem ind_of_isRVTree {n : ℕ} {T : PlaneTernaryTree ℤ} (hT : IsRVTree n T) :
    T.ind = T.val - 2 ^ (n + 1) := by rw [ind_def, hT.height_eq]

/-- On any tree in $\mathrm{RV}_{n;2}$, `T.ind = T.val - 2 ^ (n + 1)`. -/
theorem ind_of_mem_rvTwoSet {n : ℕ} {T : PlaneTernaryTree ℤ} (hT : T ∈ rvTwoSet n) :
    T.ind = T.val - 2 ^ (n + 1) := ind_of_isRVTree (mem_rvTwoSet_iff.mp hT).1

@[simp] theorem ind_leaf_two : (leaf (2 : ℤ)).ind = 0 := by simp [ind_def]

/-- The tree radius $\mathrm{rad}(T)$, equal to `0` on leaves and recursively given on
$(l, T_1, T_2, T_3)$ by $\rho(\mathrm{rad}(T_1, T_3), \tau(\mathrm{val}(T_2)), \mathrm{ind}(T_1) +
\mathrm{ind}(T_3), l - \mathrm{val}(T_1) - \mathrm{val}(T_3))$. -/
def rad : PlaneTernaryTree ℤ → ℤ
  | .leaf _ => 0
  | .node l T₁ T₂ T₃ =>
    CenteredPath.rho (CenteredPath.rho T₁.rad T₃.rad T₁.ind T₃.ind)
      (tau T₂.val) (T₁.ind + T₃.ind) (l - T₁.val - T₃.val)

/-- The pair radius $\mathrm{rad}(T_1, T_3) = \rho(\mathrm{rad}(T_1), \mathrm{rad}(T_3),
\mathrm{ind}(T_1), \mathrm{ind}(T_3))$. -/
def radPair (T₁ T₃ : PlaneTernaryTree ℤ) : ℤ :=
  CenteredPath.rho T₁.rad T₃.rad T₁.ind T₃.ind

/-- Definitional expansion of `PlaneTernaryTree.radPair`. -/
theorem radPair_def (T₁ T₃ : PlaneTernaryTree ℤ) :
    radPair T₁ T₃ = CenteredPath.rho T₁.rad T₃.rad T₁.ind T₃.ind := rfl

/-- Recursive formula for `PlaneTernaryTree.rad`. -/
theorem rad_def (T : PlaneTernaryTree ℤ) :
    T.rad = match T with
      | .leaf _ => 0
      | .node l T₁ T₂ T₃ =>
        CenteredPath.rho (radPair T₁ T₃) (tau T₂.val) (T₁.ind + T₃.ind)
          (l - T₁.val - T₃.val) := by cases T <;> rfl

@[simp, grind =] theorem rad_leaf (l : ℤ) : (leaf l).rad = 0 := rfl

@[simp, grind =]
theorem rad_node (l : ℤ) (T₁ T₂ T₃ : PlaneTernaryTree ℤ) :
    (node l T₁ T₂ T₃).rad =
      CenteredPath.rho (radPair T₁ T₃) (tau T₂.val) (T₁.ind + T₃.ind)
        (l - T₁.val - T₃.val) := rfl

/-- Recursive predicate `IsRVPosTree n T` characterizing membership in $\mathrm{RV}_{n;2}^+$: all
leaves equal `2`, `T` is a radius-value tree of height `n`, and every range-determiner subtree
$T_2$ at height $k$ satisfies $\mathrm{val}(T_2) \ge \max(\mathrm{rad}(T_2) - 2^{k + 1}, 0)$. -/
def IsRVPosTree : ℕ → PlaneTernaryTree ℤ → Prop
  | 0, T => IsRVTree 0 T ∧ T.AllLeavesEq 2
  | _ + 1, .leaf _ => False
  | n + 1, .node l T₁ T₂ T₃ =>
    IsRVTree (n + 1) (.node l T₁ T₂ T₃) ∧
      IsRVPosTree n T₁ ∧ IsRVPosTree n T₂ ∧ IsRVPosTree n T₃ ∧
      max (T₂.rad - 2 ^ (n + 1)) 0 ≤ T₂.val

@[simp, grind =]
theorem isRVPosTree_zero_iff {T : PlaneTernaryTree ℤ} :
    IsRVPosTree 0 T ↔ IsRVTree 0 T ∧ T.AllLeavesEq 2 := Iff.rfl

@[simp] theorem not_isRVPosTree_succ_leaf (n : ℕ) (l : ℤ) : ¬IsRVPosTree (n + 1) (.leaf l) := id

@[simp, grind =]
theorem isRVPosTree_succ_node {n : ℕ} {l : ℤ} {T₁ T₂ T₃ : PlaneTernaryTree ℤ} :
    IsRVPosTree (n + 1) (.node l T₁ T₂ T₃) ↔
      IsRVTree (n + 1) (.node l T₁ T₂ T₃) ∧
        IsRVPosTree n T₁ ∧ IsRVPosTree n T₂ ∧ IsRVPosTree n T₃ ∧
        max (T₂.rad - 2 ^ (n + 1)) 0 ≤ T₂.val := Iff.rfl

/-- Node-level step condition defining `PlaneTernaryTree.rvTwoPosSet` at height `n + 1` from a
height-`n` subtree family `s`. -/
def RvTwoPosStep (n : ℕ) (s : Finset (PlaneTernaryTree ℤ)) : PlaneTernaryTree ℤ → Prop
  | .leaf _ => False
  | .node _ T₁ T₂ T₃ =>
    T₁ ∈ s ∧ T₂ ∈ s ∧ T₃ ∈ s ∧ max (T₂.rad - 2 ^ (n + 1)) 0 ≤ T₂.val

/-- Decidability of `PlaneTernaryTree.RvTwoPosStep`. -/
instance instDecidablePredRvTwoPosStep (n : ℕ) (s : Finset (PlaneTernaryTree ℤ)) :
    DecidablePred (RvTwoPosStep n s)
  | .leaf _ => isFalse not_false
  | .node _ T₁ T₂ T₃ =>
    inferInstanceAs
      (Decidable (T₁ ∈ s ∧ T₂ ∈ s ∧ T₃ ∈ s ∧ max (T₂.rad - 2 ^ (n + 1)) 0 ≤ T₂.val))

@[simp]
theorem not_rvTwoPosStep_leaf (n : ℕ) (s : Finset (PlaneTernaryTree ℤ)) (l : ℤ) :
    ¬RvTwoPosStep n s (.leaf l) := id

@[simp, grind =]
theorem rvTwoPosStep_node_iff {n : ℕ} {s : Finset (PlaneTernaryTree ℤ)} {l : ℤ}
    {T₁ T₂ T₃ : PlaneTernaryTree ℤ} :
    RvTwoPosStep n s (.node l T₁ T₂ T₃) ↔
      T₁ ∈ s ∧ T₂ ∈ s ∧ T₃ ∈ s ∧ max (T₂.rad - 2 ^ (n + 1)) 0 ≤ T₂.val := Iff.rfl

/-- The positive-sign finite subset $\mathrm{RV}_{n;2}^+ \subseteq \mathrm{RV}_{n;2}$. -/
def rvTwoPosSet : ℕ → Finset (PlaneTernaryTree ℤ)
  | 0 => rvTwoSet 0
  | n + 1 => (rvTwoSet (n + 1)).filter (RvTwoPosStep n (rvTwoPosSet n))

@[simp] theorem rvTwoPosSet_zero : rvTwoPosSet 0 = rvTwoSet 0 := rfl

/-- Recursive unfolding formula for `PlaneTernaryTree.rvTwoPosSet` at height `n + 1`. -/
theorem rvTwoPosSet_succ (n : ℕ) :
    rvTwoPosSet (n + 1) = (rvTwoSet (n + 1)).filter (RvTwoPosStep n (rvTwoPosSet n)) := rfl

/-- Every tree in $\mathrm{RV}_{n;2}^+$ belongs to $\mathrm{RV}_{n;2}$. -/
theorem rvTwoPosSet_subset_rvTwoSet (n : ℕ) : rvTwoPosSet n ⊆ rvTwoSet n := by
  cases n with
  | zero => exact Finset.Subset.refl _
  | succ n => exact Finset.filter_subset _ _

/-- Equivalence between `PlaneTernaryTree.rvTwoPosSet` and `PlaneTernaryTree.IsRVPosTree`. -/
@[grind =]
theorem mem_rvTwoPosSet_iff {n : ℕ} {T : PlaneTernaryTree ℤ} :
    T ∈ rvTwoPosSet n ↔ IsRVPosTree n T := by
  induction n generalizing T with
  | zero => rw [rvTwoPosSet_zero, mem_rvTwoSet_iff, isRVPosTree_zero_iff]
  | succ n ih =>
    cases T with
    | leaf l => simp [rvTwoPosSet_succ]
    | node l T₁ T₂ T₃ =>
      rw [rvTwoPosSet_succ, Finset.mem_filter, rvTwoPosStep_node_iff, mem_rvTwoSet_iff,
        isRVPosTree_succ_node, allLeavesEq_node, ih, ih, ih]
      constructor
      · rintro ⟨⟨hrv, -⟩, h₁, h₂, h₃, hmax⟩; exact ⟨hrv, h₁, h₂, h₃, hmax⟩
      · rintro ⟨hrv, h₁, h₂, h₃, hmax⟩
        exact ⟨⟨hrv,
          (mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n (ih.mpr h₁))).2,
          (mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n (ih.mpr h₂))).2,
          (mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n (ih.mpr h₃))).2⟩,
          h₁, h₂, h₃, hmax⟩

/-- The filtered subset $\mathrm{RV}_{n;2}' = \{T \in \mathrm{RV}_{n;2}^+ : \mathrm{val}(T) \ge
\max(\mathrm{rad}(T) - 2^{n + 1}, 0)\}$. -/
def rvTwoPrimeSet (n : ℕ) : Finset (PlaneTernaryTree ℤ) :=
  (rvTwoPosSet n).filter fun T ↦ max (T.rad - 2 ^ (n + 1)) 0 ≤ T.val

/-- Definitional expansion of `PlaneTernaryTree.rvTwoPrimeSet`. -/
theorem rvTwoPrimeSet_def (n : ℕ) :
    rvTwoPrimeSet n = (rvTwoPosSet n).filter fun T ↦ max (T.rad - 2 ^ (n + 1)) 0 ≤ T.val := rfl

@[simp, grind =]
theorem mem_rvTwoPrimeSet_iff {n : ℕ} {T : PlaneTernaryTree ℤ} :
    T ∈ rvTwoPrimeSet n ↔ T ∈ rvTwoPosSet n ∧ max (T.rad - 2 ^ (n + 1)) 0 ≤ T.val :=
  Finset.mem_filter

/-- Every tree in $\mathrm{RV}_{n;2}'$ belongs to $\mathrm{RV}_{n;2}^+$. -/
theorem rvTwoPrimeSet_subset_rvTwoPosSet (n : ℕ) : rvTwoPrimeSet n ⊆ rvTwoPosSet n :=
  Finset.filter_subset _ _

/-- Every tree in $\mathrm{RV}_{n;2}'$ has nonnegative root value $\mathrm{val}(T) \ge 0$. -/
theorem val_nonneg_of_mem_rvTwoPrimeSet {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPrimeSet n) : 0 ≤ T.val := by
  have h := (mem_rvTwoPrimeSet_iff.mp hT).2; omega

/-- Every tree in $\mathrm{RV}_{n;2}^+$ has sign $\mathrm{sgn}(T) = 1$. -/
theorem sgn_eq_one_of_mem_rvTwoPosSet {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n) : T.sgn = 1 := by
  induction n generalizing T with
  | zero => rw [rvTwoPosSet_zero, rvTwoSet_zero, Finset.mem_singleton] at hT; subst hT; rfl
  | succ n ih =>
    cases T with
    | leaf l => simp [rvTwoPosSet_succ] at hT
    | node l T₁ T₂ T₃ =>
      rw [rvTwoPosSet_succ, Finset.mem_filter, rvTwoPosStep_node_iff] at hT
      rcases hT with ⟨-, h₁, h₂, h₃, hmax⟩
      rw [sgn_node, Int.sign_eq_one_of_pos (by omega : 0 < T₂.val + 1), ih h₁, ih h₂, ih h₃]
      norm_num

/-- Node membership characterization for $\mathrm{RV}_{n + 1; 2}^+$ in terms of
$\mathrm{RV}_{n;2}^+$, $\mathrm{RV}_{n;2}'$, and `CenteredPath.indexSet`. -/
theorem mem_rvTwoPosSet_succ_node_iff {n : ℕ} {l : ℤ} {T₁ T₂ T₃ : PlaneTernaryTree ℤ} :
    node l T₁ T₂ T₃ ∈ rvTwoPosSet (n + 1) ↔
      T₁ ∈ rvTwoPosSet n ∧ T₂ ∈ rvTwoPrimeSet n ∧ T₃ ∈ rvTwoPosSet n ∧
        l - T₁.val - T₃.val ∈ CenteredPath.indexSet T₂.val.toNat := by
  rw [rvTwoPosSet_succ, Finset.mem_filter, rvTwoPosStep_node_iff, mem_rvTwoPrimeSet_iff]
  constructor
  · rintro ⟨hmem, h₁, h₂, h₃, hmax⟩
    have hnn : 0 ≤ T₂.val := by omega
    rcases mem_rvTwoSet_iff.mp hmem with ⟨⟨hl_even, hrv₁, hrv₂, hrv₃, hbound⟩, -⟩
    rw [tau_of_nonneg hnn, abs_le] at hbound
    refine ⟨h₁, ⟨h₂, hmax⟩, h₃, ?_⟩
    rw [CenteredPath.mem_indexSet_iff, Int.toNat_of_nonneg hnn]
    rcases hl_even with ⟨m, hm⟩; rcases hrv₁.even_val with ⟨a, ha⟩
    rcases hrv₂.even_val with ⟨b, hb⟩; rcases hrv₃.even_val with ⟨c, hc⟩
    exact ⟨hbound.1, hbound.2, ⟨m - a - c + b, by omega⟩⟩
  · rintro ⟨h₁, ⟨h₂, hmax⟩, h₃, hj⟩
    have hnn : 0 ≤ T₂.val := by omega
    rcases mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n h₁) with ⟨hrv₁, hl₁⟩
    rcases mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n h₂) with ⟨hrv₂, hl₂⟩
    rcases mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n h₃) with ⟨hrv₃, hl₃⟩
    rw [CenteredPath.mem_indexSet_iff, Int.toNat_of_nonneg hnn] at hj
    rcases hj with ⟨hj_lo, hj_hi, hj_even⟩
    refine ⟨mem_rvTwoSet_iff.mpr ⟨⟨?_, hrv₁, hrv₂, hrv₃, ?_⟩, hl₁, hl₂, hl₃⟩, h₁, h₂, h₃, hmax⟩
    · rcases hj_even with ⟨m, hm⟩; rcases hrv₁.even_val with ⟨a, ha⟩
      rcases hrv₂.even_val with ⟨b, hb⟩; rcases hrv₃.even_val with ⟨c, hc⟩
      exact ⟨m + a + c - b, by omega⟩
    · rw [tau_of_nonneg hnn, abs_le]; exact ⟨hj_lo, hj_hi⟩

/-- Unshifted tree-radius variant passing the raw root value `l` rather than the offset
`l - T₁.val - T₃.val` as the fourth argument of `CenteredPath.rho`. -/
def radUnshifted : PlaneTernaryTree ℤ → ℤ
  | .leaf _ => 0
  | .node l T₁ T₂ T₃ =>
    CenteredPath.rho (CenteredPath.rho (radUnshifted T₁) (radUnshifted T₃) T₁.ind T₃.ind)
      (tau T₂.val) (T₁.ind + T₃.ind) l

@[simp] theorem radUnshifted_leaf (l : ℤ) : radUnshifted (.leaf l) = 0 := rfl

@[simp]
theorem radUnshifted_node (l : ℤ) (T₁ T₂ T₃ : PlaneTernaryTree ℤ) :
    radUnshifted (.node l T₁ T₂ T₃) =
      CenteredPath.rho (CenteredPath.rho (radUnshifted T₁) (radUnshifted T₃) T₁.ind T₃.ind)
        (tau T₂.val) (T₁.ind + T₃.ind) l := rfl

private lemma rvTwoSet_one_eq :
    rvTwoSet 1 =
      {.node 2 (.leaf 2) (.leaf 2) (.leaf 2),
       .node 4 (.leaf 2) (.leaf 2) (.leaf 2),
       .node 6 (.leaf 2) (.leaf 2) (.leaf 2)} := by
  have htau : (tau (leaf (2 : ℤ)).val).toNat = 2 := by
    rw [val_leaf, tau_of_nonneg (by omega)]; rfl
  have hidx : CenteredPath.indexSet 2 = {-2, 0, 2} := by rw [CenteredPath.indexSet_def]; decide
  rw [rvTwoSet_succ, rvTwoSet_zero, Finset.singleton_product_singleton,
    Finset.singleton_product_singleton, Finset.singleton_biUnion]
  dsimp only
  rw [htau, hidx]
  simp only [val_leaf, Finset.image_insert, Finset.image_singleton]
  norm_num

/-- Counterexample showing that the unshifted fourth argument in `radUnshifted` cannot satisfy the
constant-radius centered-path partition property at height `1`: `rvTwoPosSet 1 = rvTwoSet 1` has
cardinality `3` and unshifted radii `{2, 4, 6}`, whereas any centered path containing the tree of
unshifted radius `4` must have `4 + 1 = 5 > 3` vertices. -/
theorem exists_counterexample_unshifted_rad_partition :
    rvTwoPosSet 1 = rvTwoSet 1 ∧
      (rvTwoSet 1).card = 3 ∧
      (rvTwoSet 1).image radUnshifted = {2, 4, 6} ∧
      ¬∃ S : Finset (CenteredPath (PlaneTernaryTree ℤ)),
        S.biUnion CenteredPath.vertexSet = rvTwoSet 1 ∧
          ∀ P ∈ S, ∀ T ∈ P.vertexSet, (P.rad : ℤ) = radUnshifted T := by
  have hset := rvTwoSet_one_eq
  have hpos : rvTwoPosSet 1 = rvTwoSet 1 := by
    refine Finset.Subset.antisymm (rvTwoPosSet_subset_rvTwoSet 1) fun T hT ↦ ?_
    rw [rvTwoPosSet_succ, Finset.mem_filter]
    refine ⟨hT, ?_⟩
    rw [hset] at hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> simp
  have hcard : (rvTwoSet 1).card = 3 := by rw [hset]; decide
  have hrad2 : radUnshifted (.node 2 (.leaf 2) (.leaf 2) (.leaf 2)) = 2 := by
    simp only [radUnshifted_node, radUnshifted_leaf, ind_leaf_two, val_leaf,
      CenteredPath.rho_eq_max, tau_def]; norm_num
  have hrad4 : radUnshifted (.node 4 (.leaf 2) (.leaf 2) (.leaf 2)) = 4 := by
    simp only [radUnshifted_node, radUnshifted_leaf, ind_leaf_two, val_leaf,
      CenteredPath.rho_eq_max, tau_def]; norm_num
  have hrad6 : radUnshifted (.node 6 (.leaf 2) (.leaf 2) (.leaf 2)) = 6 := by
    simp only [radUnshifted_node, radUnshifted_leaf, ind_leaf_two, val_leaf,
      CenteredPath.rho_eq_max, tau_def]; norm_num
  have himg : (rvTwoSet 1).image radUnshifted = {2, 4, 6} := by
    rw [hset]; simp only [Finset.image_insert, Finset.image_singleton, hrad2, hrad4, hrad6]
  refine ⟨hpos, hcard, himg, ?_⟩
  rintro ⟨S, hcov, hrad⟩
  let T₄ : PlaneTernaryTree ℤ := .node 4 (.leaf 2) (.leaf 2) (.leaf 2)
  have hT₄ : T₄ ∈ rvTwoSet 1 := by rw [hset]; simp [T₄]
  rw [← hcov, Finset.mem_biUnion] at hT₄
  rcases hT₄ with ⟨P, hPS, hTP⟩
  have hPrad : (P.rad : ℤ) = 4 := (hrad P hPS T₄ hTP).trans hrad4
  have hle : P.vertexSet.card ≤ (rvTwoSet 1).card :=
    Finset.card_le_card (hcov ▸ Finset.subset_biUnion_of_mem CenteredPath.vertexSet hPS)
  rw [CenteredPath.card_vertexSet, hcard] at hle
  omega

/-- The explicit extremal tree in $\mathrm{RV}_{n;2}^+$ achieving the maximum root value
$2 \cdot 3^n$ at every subtree. -/
def maxRVTree : ℕ → PlaneTernaryTree ℤ
  | 0 => .leaf 2
  | n + 1 => .node (2 * 3 ^ (n + 1)) (maxRVTree n) (maxRVTree n) (maxRVTree n)

@[simp] theorem maxRVTree_zero : maxRVTree 0 = .leaf 2 := rfl

/-- Recursive formula for `PlaneTernaryTree.maxRVTree` at height `n + 1`. -/
theorem maxRVTree_succ (n : ℕ) :
    maxRVTree (n + 1) = .node (2 * 3 ^ (n + 1)) (maxRVTree n) (maxRVTree n) (maxRVTree n) := rfl

/-- The root value of `maxRVTree n` is $2 \cdot 3^n$. -/
@[simp]
theorem val_maxRVTree (n : ℕ) : (maxRVTree n).val = 2 * 3 ^ n := by cases n <;> simp [maxRVTree]

/-- The height of `maxRVTree n` is `n`. -/
@[simp]
theorem height_maxRVTree (n : ℕ) : (maxRVTree n).height = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [maxRVTree_succ, ih]

/-- The index of `maxRVTree n` is $2(3^n - 2^n)$. -/
theorem ind_maxRVTree (n : ℕ) : (maxRVTree n).ind = 2 * (3 ^ n - 2 ^ n) := by
  rw [ind_def, val_maxRVTree, height_maxRVTree]; ring

private lemma two_pow_le_three_pow_int (n : ℕ) : (2 : ℤ) ^ n ≤ (3 : ℤ) ^ n := by
  exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 3) n

/-- The radius of `maxRVTree n` is $2(3^n - 2^n)$. -/
@[simp]
theorem rad_maxRVTree (n : ℕ) : (maxRVTree n).rad = 2 * (3 ^ n - 2 ^ n) := by
  induction n with
  | zero => simp [maxRVTree_zero]
  | succ n ih =>
    have hle : (2 : ℤ) ^ n ≤ (3 : ℤ) ^ n := two_pow_le_three_pow_int n
    have hpos : 0 ≤ (2 : ℤ) * 3 ^ n := by positivity
    rw [maxRVTree_succ, rad_node, radPair_def, ih, ind_maxRVTree, val_maxRVTree,
      tau_of_nonneg hpos, CenteredPath.rho_eq_max, CenteredPath.rho_eq_max]
    have hpair :
        max (2 * ((3 : ℤ) ^ n - 2 ^ n) + 2 * (3 ^ n - 2 ^ n))
            (2 * (3 ^ n - 2 ^ n) - 2 * (3 ^ n - 2 ^ n)) =
          4 * ((3 : ℤ) ^ n - 2 ^ n) := by omega
    rw [hpair, show (2 : ℤ) * 3 ^ (n + 1) - 2 * 3 ^ n - 2 * 3 ^ n = 2 * 3 ^ n by ring]
    have houter :
        max (4 * ((3 : ℤ) ^ n - 2 ^ n) + 2 * 3 ^ n)
            (2 * 3 ^ n - (2 * (3 ^ n - 2 ^ n) + 2 * (3 ^ n - 2 ^ n))) =
          4 * ((3 : ℤ) ^ n - 2 ^ n) + 2 * 3 ^ n := by omega
    rw [houter]; ring

/-- For every $n \in \mathbb{N}$, `maxRVTree n` belongs to $\mathrm{RV}_{n;2}^+$. -/
theorem maxRVTree_mem_rvTwoPosSet (n : ℕ) : maxRVTree n ∈ rvTwoPosSet n := by
  induction n with
  | zero => simp [maxRVTree_zero]
  | succ n ih =>
    rw [maxRVTree_succ, mem_rvTwoPosSet_succ_node_iff]
    have hle : (2 : ℤ) ^ n ≤ (3 : ℤ) ^ n := two_pow_le_three_pow_int n
    have hnn : 0 ≤ (2 : ℤ) * 3 ^ n := by positivity
    have hpow2 : 0 ≤ (2 : ℤ) ^ n := by positivity
    refine ⟨ih, mem_rvTwoPrimeSet_iff.mpr ⟨ih, ?_⟩, ih, ?_⟩
    · rw [rad_maxRVTree, val_maxRVTree,
        show 2 * ((3 : ℤ) ^ n - 2 ^ n) - 2 ^ (n + 1) = 2 * 3 ^ n - 4 * 2 ^ n by ring]
      omega
    · rw [val_maxRVTree, CenteredPath.mem_indexSet_iff, Int.toNat_of_nonneg hnn,
        show (2 : ℤ) * 3 ^ (n + 1) - 2 * 3 ^ n - 2 * 3 ^ n = 2 * 3 ^ n by ring]
      exact ⟨by omega, by omega, ⟨2 * 3 ^ n, by ring⟩⟩

/-- Sharp absolute-value bound on $\mathrm{RV}_{n;2}$: every $T \in \mathrm{RV}_{n;2}$ satisfies
$|\mathrm{val}(T)| \le 2 \cdot 3^n$. -/
theorem abs_val_le_of_mem_rvTwoSet {n : ℕ} {T : PlaneTernaryTree ℤ} (hT : T ∈ rvTwoSet n) :
    |T.val| ≤ 2 * 3 ^ n := by
  induction n generalizing T with
  | zero => rw [rvTwoSet_zero, Finset.mem_singleton] at hT; subst hT; norm_num
  | succ n ih =>
    rcases mem_rvTwoSet_iff.mp hT with ⟨hrv, hleaf⟩
    rcases isRVTree_succ_iff.mp hrv with ⟨l, T₁, T₂, T₃, rfl, -, h₁, h₂, h₃, hbound⟩
    rw [allLeavesEq_node] at hleaf
    have hb₁ := ih (mem_rvTwoSet_iff.mpr ⟨h₁, hleaf.1⟩)
    have hb₂ := ih (mem_rvTwoSet_iff.mpr ⟨h₂, hleaf.2.1⟩)
    have hb₃ := ih (mem_rvTwoSet_iff.mpr ⟨h₃, hleaf.2.2⟩)
    have htau_abs : tau T₂.val ≤ |T₂.val| := by
      rw [tau_def, abs_eq_max_neg, abs_eq_max_neg]; omega
    have htau_le : tau T₂.val ≤ 2 * 3 ^ n := htau_abs.trans hb₂
    have hpow : (2 : ℤ) * 3 ^ (n + 1) = 2 * 3 ^ n + 2 * 3 ^ n + 2 * 3 ^ n := by ring
    rw [val_node]
    rw [abs_le] at hb₁ hb₃ hbound ⊢
    omega

/-- Upper root-value bound on $\mathrm{RV}_{n;2}$: every $T \in \mathrm{RV}_{n;2}$ satisfies
$\mathrm{val}(T) \le 2 \cdot 3^n$. -/
theorem val_le_of_mem_rvTwoSet {n : ℕ} {T : PlaneTernaryTree ℤ} (hT : T ∈ rvTwoSet n) :
    T.val ≤ 2 * 3 ^ n :=
  (le_abs_self T.val).trans (abs_val_le_of_mem_rvTwoSet hT)

end RadiusAndPosSet

section RangeAndNodeEmb

/-- The canonical range centered path $P_{T_2}$ on $\mathbb{Z}$ of radius
$(\mathrm{val}(T_2)).\mathrm{toNat}$ whose vertex at coordinate $j$ is $j$. -/
def rangePath (T₂ : PlaneTernaryTree ℤ) : CenteredPath ℤ :=
  CenteredPath.ofCenteredFn T₂.val.toNat id Function.injective_id.injOn

/-- Definitional expansion of `PlaneTernaryTree.rangePath`. -/
theorem rangePath_def (T₂ : PlaneTernaryTree ℤ) :
    rangePath T₂ = CenteredPath.ofCenteredFn T₂.val.toNat id Function.injective_id.injOn := rfl

@[simp] theorem rangePath_rad (T₂ : PlaneTernaryTree ℤ) : (rangePath T₂).rad = T₂.val.toNat := rfl

@[simp]
theorem rangePath_vertexSet (T₂ : PlaneTernaryTree ℤ) :
    (rangePath T₂).vertexSet = CenteredPath.indexSet T₂.val.toNat := by
  ext j; rw [rangePath_def, CenteredPath.mem_ofCenteredFn_vertexSet_iff]; simp

@[simp, grind =]
theorem rangePath_hasVertexAt_iff {T₂ : PlaneTernaryTree ℤ} {y j : ℤ} :
    (rangePath T₂).hasVertexAt y j ↔ y ∈ CenteredPath.indexSet T₂.val.toNat ∧ y = j := by
  rw [rangePath_def, CenteredPath.ofCenteredFn_hasVertexAt]; rfl

/-- For a fixed range-determiner subtree $T_2$, the injective constructor embedding sending
$((T_1, T_3), j)$ to the tree node $(\mathrm{val}(T_1) + \mathrm{val}(T_3) + j, T_1, T_2, T_3)$. -/
def nodeEmb (T₂ : PlaneTernaryTree ℤ) :
    ((PlaneTernaryTree ℤ × PlaneTernaryTree ℤ) × ℤ) ↪ PlaneTernaryTree ℤ where
  toFun p := .node (p.1.1.val + p.1.2.val + p.2) p.1.1 T₂ p.1.2
  inj' p q h := by
    rcases p with ⟨⟨T₁, T₃⟩, j⟩; rcases q with ⟨⟨T₁', T₃'⟩, j'⟩
    dsimp only at h
    injection h with hl h₁ _ h₃
    subst h₁ h₃
    have hj : j = j' := by omega
    subst hj; rfl

/-- Evaluation formula for `PlaneTernaryTree.nodeEmb`. -/
@[simp]
theorem nodeEmb_apply (T₂ T₁ T₃ : PlaneTernaryTree ℤ) (j : ℤ) :
    nodeEmb T₂ ((T₁, T₃), j) = .node (T₁.val + T₃.val + j) T₁ T₂ T₃ := rfl

end RangeAndNodeEmb

end PlaneTernaryTree

end Papers.arxiv_2602_12494

end
