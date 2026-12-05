module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, Jean Cardinal,
   John Iacono, László Kozma, "The chromatic number of the associahedron: simple and
   logarithmic", arXiv:2610.11426, https://arxiv.org/abs/2610.11426. Original paper copyright
   (c) 2026 Benjamin Aram Berendsohn, Jean Cardinal, John Iacono, László Kozma, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11426.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Heavy Paths, Path Color, and Combined Tree Coloring

This module defines the heavy-path graph edges $P(T)$ (`IsHeavyEdge`), heavy path depth
(`heavyPathDepth`), the path color $c_p(T)$ (`pathColor`), and the combined tree color
$c(T) = 6 c_h(T) + 2 c_\ell(T) + c_p(T)$ (`treeColor`) from the Preliminaries of Berendsohn,
Cardinal, Iacono, and Kozma (`arXiv:2610.11426`).

We establish the edge-by-edge heavy-path depth characterization, the recursive evaluation
`evenDepthLeftHeavyCountAux`, the range bounds $c(T) < 6 \lceil \log_2 n + 1 \rceil$ and
$c(T) \le 6 \log_2 n + 17$, and the component-separation lemma `treeColor_ne_of_component_ne`.

## Main declarations

* `Papers.arxiv_2610_11426.IsHeavyEdge`: directed heavy edges of $P(T)$.
* `Papers.arxiv_2610_11426.heavyPathDepthAux`, `Papers.arxiv_2610_11426.heavyPathDepth`:
  heavy path depth of a node relative to the shallowest node on its heavy path.
* `Papers.arxiv_2610_11426.heavyPathDepth_append_of_isHeavyEdge`,
  `Papers.arxiv_2610_11426.heavyPathDepth_append_of_not_isHeavyEdge`: edge-step
  characterization of heavy path depth.
* `Papers.arxiv_2610_11426.evenDepthLeftHeavySet`, `Papers.arxiv_2610_11426.pathColor`,
  `Papers.arxiv_2610_11426.evenDepthLeftHeavyCountAux`,
  `Papers.arxiv_2610_11426.card_evenDepthLeftHeavy_eq`,
  `Papers.arxiv_2610_11426.pathColor_eq_mod`: path color $c_p(T)$ and its recursive form.
* `Papers.arxiv_2610_11426.treeColor`, `Papers.arxiv_2610_11426.treeColor_lt`,
  `Papers.arxiv_2610_11426.treeColor_le_real`,
  `Papers.arxiv_2610_11426.treeColor_ne_of_component_ne`: combined tree color $c(T)$.
-/

@[expose] public section

namespace Papers.arxiv_2610_11426

open Finset
open scoped BinaryTree

/-! ### Heavy paths $P(T)$, heavy path depth, and path color $c_p(T)$ -/

/-- A directed heavy edge `(x, y)` in $P(T)$ connects an internal node `x` to its heavy child
`y`. -/
def IsHeavyEdge (t : BinaryTree Unit) (x y : List Bool) : Prop :=
  x ∈ nodes t ∧ heavyChild? t x = some y

/-- Heavy path depth of address `x` in `t`, starting from initial depth `d` at the root of `t`. -/
def heavyPathDepthAux (d : ℕ) : BinaryTree Unit → List Bool → ℕ
  | _, [] => d
  | .nil, _ :: _ => 0
  | .node () l r, false :: p =>
      heavyPathDepthAux (if r.numNodes < l.numNodes then d + 1 else 0) l p
  | .node () l r, true :: p =>
      heavyPathDepthAux (if r.numNodes < l.numNodes then 0 else d + 1) r p

/-- The heavy path depth of a node `x` in `t`: its depth relative to the shallowest node on its
heavy path in $P(T)$. -/
def heavyPathDepth (t : BinaryTree Unit) (x : List Bool) : ℕ :=
  heavyPathDepthAux 0 t x

@[simp]
theorem heavyPathDepth_root (t : BinaryTree Unit) : heavyPathDepth t [] = 0 := by
  cases t <;> rfl

/-- Along a heavy edge `(x, x ++ [b])`, heavy path depth increases by 1. -/
theorem heavyPathDepthAux_append_of_isHeavyEdge (d : ℕ) {t : BinaryTree Unit}
    {x : List Bool} {b : Bool} (h : IsHeavyEdge t x (x ++ [b])) :
    heavyPathDepthAux d t (x ++ [b]) = heavyPathDepthAux d t x + 1 := by
  induction t using BinaryTree.unitRecOn generalizing d x with
  | base => exact absurd h.1 (by simp)
  | ind l r ihl ihr =>
    cases x with
    | nil =>
      rcases h with ⟨_, hhc⟩
      rw [heavyChild?_root, List.nil_append] at hhc
      cases b with
      | false =>
        split_ifs at hhc with hlr hr
        · simp [heavyPathDepthAux, hlr]
        · simp at hhc
      | true =>
        split_ifs at hhc with hlr hr
        · simp at hhc
        · simp [heavyPathDepthAux, hlr]
    | cons c p =>
      cases c with
      | false =>
        have h' : IsHeavyEdge l p (p ++ [b]) := by
          refine ⟨cons_false_mem_nodes_node.mp h.1, ?_⟩
          have hhc := h.2
          rw [heavyChild?_node_false, List.cons_append, Option.map_eq_some_iff] at hhc
          rcases hhc with ⟨q, hq, hqeq⟩
          exact (List.cons.inj hqeq).2 ▸ hq
        simpa [heavyPathDepthAux] using
          ihl (if r.numNodes < l.numNodes then d + 1 else 0) h'
      | true =>
        have h' : IsHeavyEdge r p (p ++ [b]) := by
          refine ⟨cons_true_mem_nodes_node.mp h.1, ?_⟩
          have hhc := h.2
          rw [heavyChild?_node_true, List.cons_append, Option.map_eq_some_iff] at hhc
          rcases hhc with ⟨q, hq, hqeq⟩
          exact (List.cons.inj hqeq).2 ▸ hq
        simpa [heavyPathDepthAux] using
          ihr (if r.numNodes < l.numNodes then 0 else d + 1) h'

/-- Along a non-heavy child edge `(x, x ++ [b])` where `x ++ [b] ∈ nodes t`, the child starts a
new heavy path at depth 0. -/
theorem heavyPathDepthAux_append_of_not_isHeavyEdge (d : ℕ) {t : BinaryTree Unit}
    {x : List Bool} {b : Bool} (hmem : x ++ [b] ∈ nodes t)
    (hnot : ¬ IsHeavyEdge t x (x ++ [b])) :
    heavyPathDepthAux d t (x ++ [b]) = 0 := by
  induction t using BinaryTree.unitRecOn generalizing d x with
  | base => simp at hmem
  | ind l r ihl ihr =>
    cases x with
    | nil =>
      cases b with
      | false =>
        have hnot' : ¬ r.numNodes < l.numNodes := by
          intro hlr
          apply hnot
          exact ⟨nil_mem_nodes_node l r, by simp [heavyChild?_root, hlr]⟩
        simp [heavyPathDepthAux, hnot']
      | true =>
        have hr_ne : r ≠ .nil := by
          have := cons_true_mem_nodes_node.mp hmem
          intro hr; subst hr; simp at this
        have hr_pos : 0 < r.numNodes := by
          cases r with
          | nil => exact absurd rfl hr_ne
          | node _ _ _ => simp [BinaryTree.numNodes]
        have hlr : r.numNodes < l.numNodes := by
          by_contra hnot'
          apply hnot
          exact ⟨nil_mem_nodes_node l r, by simp [heavyChild?_root, hnot', hr_pos]⟩
        simp [heavyPathDepthAux, hlr]
    | cons c p =>
      cases c with
      | false =>
        have hmem' : p ++ [b] ∈ nodes l := cons_false_mem_nodes_node.mp hmem
        have hnot' : ¬ IsHeavyEdge l p (p ++ [b]) := by
          intro hhe
          apply hnot
          exact ⟨cons_false_mem_nodes_node.mpr hhe.1, by simp [hhe.2]⟩
        simpa [heavyPathDepthAux] using
          ihl (if r.numNodes < l.numNodes then d + 1 else 0) hmem' hnot'
      | true =>
        have hmem' : p ++ [b] ∈ nodes r := cons_true_mem_nodes_node.mp hmem
        have hnot' : ¬ IsHeavyEdge r p (p ++ [b]) := by
          intro hhe
          apply hnot
          exact ⟨cons_true_mem_nodes_node.mpr hhe.1, by simp [hhe.2]⟩
        simpa [heavyPathDepthAux] using
          ihr (if r.numNodes < l.numNodes then 0 else d + 1) hmem' hnot'

/-- Specialization of `heavyPathDepthAux_append_of_isHeavyEdge` to `heavyPathDepth`. -/
theorem heavyPathDepth_append_of_isHeavyEdge {t : BinaryTree Unit}
    {x : List Bool} {b : Bool} (h : IsHeavyEdge t x (x ++ [b])) :
    heavyPathDepth t (x ++ [b]) = heavyPathDepth t x + 1 :=
  heavyPathDepthAux_append_of_isHeavyEdge 0 h

/-- Specialization of `heavyPathDepthAux_append_of_not_isHeavyEdge` to `heavyPathDepth`. -/
theorem heavyPathDepth_append_of_not_isHeavyEdge {t : BinaryTree Unit}
    {x : List Bool} {b : Bool} (hmem : x ++ [b] ∈ nodes t)
    (hnot : ¬ IsHeavyEdge t x (x ++ [b])) :
    heavyPathDepth t (x ++ [b]) = 0 :=
  heavyPathDepthAux_append_of_not_isHeavyEdge 0 hmem hnot

/-- The set of left-heavy nodes of even heavy path depth in `t`. -/
def evenDepthLeftHeavySet (t : BinaryTree Unit) : Finset (List Bool) :=
  (leftHeavySet t).filter fun x => Even (heavyPathDepth t x)

/-- The path color $c_p(T)$: the parity of the number of left-heavy nodes of even heavy path
depth. -/
def pathColor (t : BinaryTree Unit) : ℕ :=
  (evenDepthLeftHeavySet t).card % 2

/-- Definitional expansion of `pathColor`. -/
theorem pathColor_def (t : BinaryTree Unit) :
    pathColor t = (evenDepthLeftHeavySet t).card % 2 := rfl

/-- `pathColor t` lies in `{0, 1}`. -/
theorem pathColor_lt (t : BinaryTree Unit) : pathColor t < 2 :=
  Nat.mod_lt _ (by decide)

/-- Recursive count of left-heavy nodes whose heavy path depth (starting from `d` at the root) is
even. -/
def evenDepthLeftHeavyCountAux (d : ℕ) : BinaryTree Unit → ℕ
  | .nil => 0
  | .node () l r =>
      (if r.numNodes < l.numNodes ∧ Even d then 1 else 0) +
        evenDepthLeftHeavyCountAux (if r.numNodes < l.numNodes then d + 1 else 0) l +
        evenDepthLeftHeavyCountAux (if r.numNodes < l.numNodes then 0 else d + 1) r

@[simp]
theorem evenDepthLeftHeavyCountAux_nil (d : ℕ) :
    evenDepthLeftHeavyCountAux d .nil = 0 := rfl

@[simp]
theorem evenDepthLeftHeavyCountAux_node (d : ℕ) (l r : BinaryTree Unit) :
    evenDepthLeftHeavyCountAux d (l △ r) =
      (if r.numNodes < l.numNodes ∧ Even d then 1 else 0) +
        evenDepthLeftHeavyCountAux (if r.numNodes < l.numNodes then d + 1 else 0) l +
        evenDepthLeftHeavyCountAux (if r.numNodes < l.numNodes then 0 else d + 1) r := rfl

/-- The number of left-heavy nodes in `t` with even `heavyPathDepthAux d t x` equals
`evenDepthLeftHeavyCountAux d t`. -/
theorem card_evenDepthLeftHeavy_eq (d : ℕ) (t : BinaryTree Unit) :
    ((leftHeavySet t).filter fun x => Even (heavyPathDepthAux d t x)).card =
      evenDepthLeftHeavyCountAux d t := by
  induction t using BinaryTree.unitRecOn generalizing d with
  | base => simp
  | ind l r ihl ihr =>
    set dL := if r.numNodes < l.numNodes then d + 1 else 0
    set dR := if r.numNodes < l.numNodes then 0 else d + 1
    have hsplit :
        ((leftHeavySet (l △ r)).filter fun x => Even (heavyPathDepthAux d (l △ r) x)) =
          (if r.numNodes < l.numNodes ∧ Even d then {[]} else ∅) ∪
            (((leftHeavySet l).filter fun x => Even (heavyPathDepthAux dL l x)).image (false :: ·) ∪
             ((leftHeavySet r).filter fun x => Even (heavyPathDepthAux dR r x)).image
               (true :: ·)) := by
      ext x
      cases x with
      | nil =>
        by_cases h : r.numNodes < l.numNodes ∧ Even d
        · simp [heavyPathDepthAux, h.1, h.2]
        · simp [heavyPathDepthAux, h]
      | cons b p =>
        cases b with
        | false =>
          by_cases h : r.numNodes < l.numNodes ∧ Even d <;>
            simp [heavyPathDepthAux, dL, h]
        | true =>
          by_cases h : r.numNodes < l.numNodes ∧ Even d <;>
            simp [heavyPathDepthAux, dR, h]
    rw [hsplit, card_union_of_disjoint, card_union_of_disjoint,
      card_image_of_injective _ (List.cons_injective),
      card_image_of_injective _ (List.cons_injective), ihl dL, ihr dR]
    · by_cases h : r.numNodes < l.numNodes ∧ Even d <;>
        simp [h, dL, dR, Nat.add_assoc]
    · rw [Finset.disjoint_left]
      intro x hx hy
      rcases mem_image.mp hx with ⟨_, _, rfl⟩
      rcases mem_image.mp hy with ⟨_, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1
    · rw [Finset.disjoint_left]
      intro x hx hy
      have hx' : x = [] := by
        split_ifs at hx with h
        · exact mem_singleton.mp hx
        · simp at hx
      subst hx'
      simp at hy

/-- `pathColor t` equals `evenDepthLeftHeavyCountAux 0 t % 2`. -/
theorem pathColor_eq_mod (t : BinaryTree Unit) :
    pathColor t = evenDepthLeftHeavyCountAux 0 t % 2 := by
  rw [pathColor, evenDepthLeftHeavySet, ← card_evenDepthLeftHeavy_eq 0 t]
  rfl

/-! ### Combined tree color $c(T) = 6 c_h(T) + 2 c_\ell(T) + c_p(T)$ -/

/-- The combined color $c(T) = 6 c_h(T) + 2 c_\ell(T) + c_p(T)$ of a binary tree `t` with $n$
nodes. -/
noncomputable def treeColor (n : ℕ) (t : BinaryTree Unit) : ℕ :=
  6 * heavyColor n t + 2 * leftColor t + pathColor t

/-- Definitional expansion of `treeColor`. -/
theorem treeColor_def (n : ℕ) (t : BinaryTree Unit) :
    treeColor n t = 6 * heavyColor n t + 2 * leftColor t + pathColor t := rfl

/-- For $n \ge 1$, the color `treeColor n t` is strictly less than $6 \lceil \log_2 n + 1 \rceil$.
-/
theorem treeColor_lt {n : ℕ} (hn : 0 < n) (t : BinaryTree Unit) :
    treeColor n t < 6 * heavyModulus n := by
  have hh := heavyColor_lt hn t
  have hl := leftColor_lt t
  have hp := pathColor_lt t
  unfold treeColor
  omega

/-- For $n \ge 1$, the color `treeColor n t` satisfies the range bound
$c(T) \le 6 \log_2 n + 17$ stated in the paper's Preliminaries. -/
theorem treeColor_le_real {n : ℕ} (hn : 0 < n) (t : BinaryTree Unit) :
    (treeColor n t : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) + 17 := by
  have hlt : treeColor n t + 1 ≤ 6 * heavyModulus n := treeColor_lt hn t
  have hceil : (heavyModulus n : ℝ) < Real.logb 2 (n : ℝ) + 2 := heavyModulus_lt_real hn
  have hlt_real : (treeColor n t : ℝ) + 1 ≤ 6 * (heavyModulus n : ℝ) := by
    exact_mod_cast hlt
  linarith

/-- If any one of the heavy child color, left color, or path color differs between two trees,
then their combined colors `treeColor n` differ. -/
theorem treeColor_ne_of_component_ne {n : ℕ} {t t' : BinaryTree Unit}
    (h : heavyColor n t ≠ heavyColor n t' ∨
      leftColor t ≠ leftColor t' ∨
      pathColor t ≠ pathColor t') :
    treeColor n t ≠ treeColor n t' := by
  have hl := leftColor_lt t
  have hl' := leftColor_lt t'
  have hp := pathColor_lt t
  have hp' := pathColor_lt t'
  unfold treeColor
  omega

end Papers.arxiv_2610_11426
