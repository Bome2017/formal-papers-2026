module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikihiro Fujiwara, "Farey Structure in
   Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge",
   arXiv:2609.01270, https://arxiv.org/abs/2609.01270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01270.UniqueDecomposition
public import Papers.arxiv_2609_01270.TemplateSplicing
public import PaperLib.NumberTheory.Farey.DyadicSubdivision
public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stern--Brocot Tree Generation and Separation of Generation and Decoration

This module formalizes Corollary 5.3 and Theorem 6.1 of Mikihiro Fujiwara, *Farey Structure in
Modulo Krinkle Tilings:
Mediant Splicing and Generation of Prototiles from a Single Edge* (`arXiv:2609.01270`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_01270.decompTree`, `Papers.arxiv_2609_01270.treeDenom`,
  `Papers.arxiv_2609_01270.treeLeaves`, `Papers.arxiv_2609_01270.mem_treeLeaves_decompTree`:
  the terminating Stern--Brocot decomposition tree and its seed leaves `(0, 1)` and `(1, 1)`.
- `Papers.arxiv_2609_01270.not_isSimple_seed_prototilePolygon_two`,
  `Papers.arxiv_2609_01270.isSimple_seed_prototilePolygon`:
  simplicity of the seed unit rhombus for $t \ge 3$ and degeneracy at $t = 2$.
- `Papers.arxiv_2609_01270.canonicalParents_eq_fareyIntervalAt`,
  `Papers.arxiv_2609_01270.canonicalLeft_fareyIntervalAt_ancestor`,
  `Papers.arxiv_2609_01270.canonicalRight_fareyIntervalAt_ancestor`:
  canonical Farey-parent correspondence with `Int.fareyIntervalAt` starting at
  `Int.unitFareyInterval = ((0, 1), (1, 1))` and ancestor descent along `Int.fareyLeftSubinterval` /
  `Int.fareyRightSubinterval`.
- `Papers.arxiv_2609_01270.reconstructCoreEdges`,
  `Papers.arxiv_2609_01270.reconstructLowerEdges`,
  `Papers.arxiv_2609_01270.reconstructLowerPath`,
  `Papers.arxiv_2609_01270.reconstructUpperEdges`,
  `Papers.arxiv_2609_01270.reconstructUpperPath`,
  `Papers.arxiv_2609_01270.canonical_upper_splicePath`, `Papers.arxiv_2609_01270.seedCarryBit`,
  `Papers.arxiv_2609_01270.carryWord_eq_map_treeLeaves`,
  `Papers.arxiv_2609_01270.generation_from_single_edge`,
  `Papers.arxiv_2609_01270.decompTree_three_eight_leaves`:
  upward generation of both lower and upper boundary paths from a single horizontal unit edge
  `[unitVec 0]`, leaf carry-word readout, Corollary 5.3, and verification on `(3, 8)`.
- `Papers.arxiv_2609_01270.separation_core_generation`,
  `Papers.arxiv_2609_01270.BoundaryTemplate.attachDecorations`,
  `Papers.arxiv_2609_01270.BoundaryTemplate.attachDecorations_coreEdges`,
  `Papers.arxiv_2609_01270.separation_of_generation_and_decoration`:
  Theorem 6.1 separating single-edge core generation from decoration attachment across closed
  template pairs and all seven Table 1 variants, specializing to Corollary 5.3.

## Source correspondence

- `main.tex`, `\label{cor:generation}` (lines 466--482):
  `decompTree`, `treeDenom`, `treeLeaves`, `not_isSimple_seed_prototilePolygon_two`,
  `isSimple_seed_prototilePolygon`, `canonicalParents_eq_fareyIntervalAt`,
  `canonicalLeft_fareyIntervalAt_ancestor`,
  `canonicalRight_fareyIntervalAt_ancestor`, `reconstructCoreEdges`,
  `reconstructLowerEdges`, `reconstructLowerPath`, `reconstructUpperEdges`,
  `reconstructUpperPath`, `canonical_upper_splicePath`, `seedCarryBit`,
  `generation_from_single_edge`, `decompTree_three_eight_leaves`.
- `main.tex`, `\label{thm:separation}` (lines 528--585):
  `separation_core_generation`, `BoundaryTemplate.attachDecorations`,
  `separation_of_generation_and_decoration`.

## Formalization notes

None. (See `Papers/arxiv_2609_01270/UniqueDecomposition.lean` and
`Papers/arxiv_2609_01270/README.md` for Remark 5.2 `\label{rem:seeds}`.)
-/

public section

namespace Papers.arxiv_2609_01270

open EuclideanGeometry

/-! ### Stern--Brocot Decomposition Tree and Seed Leaves -/

/-- Canonical Stern--Brocot decomposition tree of `(m, k)`, branching recursively on the
canonical Farey parents when $k \ge 2$ and terminating at leaves when $k \le 1$. -/
def decompTree (m k : ℕ) : BinaryTree (ℕ × ℕ) :=
  if _hk : 2 ≤ k ∧ 1 ≤ canonicalLeftDen m k ∧ canonicalLeftDen m k < k then
    BinaryTree.node (m, k)
      (decompTree (canonicalLeftNum m k) (canonicalLeftDen m k))
      (decompTree (canonicalRightNum m k) (canonicalRightDen m k))
  else
    BinaryTree.node (m, k) BinaryTree.nil BinaryTree.nil
termination_by k
decreasing_by
  · omega
  · rw [canonicalRightDen_def]; omega

/-- Recursive unfolding of `decompTree` for reduced `(m, k)` with $k \ge 2$. -/
theorem decompTree_of_two_le {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    decompTree m k = BinaryTree.node (m, k)
      (decompTree (canonicalLeftNum m k) (canonicalLeftDen m k))
      (decompTree (canonicalRightNum m k) (canonicalRightDen m k)) := by
  have hcond : 2 ≤ k ∧ 1 ≤ canonicalLeftDen m k ∧ canonicalLeftDen m k < k :=
    ⟨hk, one_le_canonicalLeftDen h hk, canonicalLeftDen_lt m hk⟩
  conv_lhs => rw [decompTree, dite_eq_left hcond]

/-- Base-case unfolding of `decompTree` when $k \le 1$. -/
theorem decompTree_of_le_one (m : ℕ) {k : ℕ} (hk : k ≤ 1) :
    decompTree m k = BinaryTree.node (m, k) BinaryTree.nil BinaryTree.nil := by
  have hcond : ¬(2 ≤ k ∧ 1 ≤ canonicalLeftDen m k ∧ canonicalLeftDen m k < k) := by omega
  conv_lhs => rw [decompTree, dite_eq_right hcond]

/-- Every decomposition tree `decompTree m k` is nonempty (it always has a root node). -/
theorem decompTree_ne_nil (m k : ℕ) : decompTree m k ≠ BinaryTree.nil := by
  rw [decompTree]
  split_ifs <;> simp

/-- Denominator stored at the root of a parameter tree (`0` for `BinaryTree.nil`). -/
def treeDenom : BinaryTree (ℕ × ℕ) → ℕ
  | BinaryTree.nil => 0
  | BinaryTree.node (_, k) _ _ => k
theorem treeDenom_def (tr : BinaryTree (ℕ × ℕ)) :
    treeDenom tr = match tr with
      | BinaryTree.nil => 0
      | BinaryTree.node (_, k) _ _ => k := by
  cases tr <;> rfl
@[simp] theorem treeDenom_nil : treeDenom BinaryTree.nil = 0 := by rfl
@[simp] theorem treeDenom_node (p : ℕ × ℕ) (l r : BinaryTree (ℕ × ℕ)) :
    treeDenom (BinaryTree.node p l r) = p.2 := by rfl
@[simp] theorem treeDenom_decompTree (m k : ℕ) : treeDenom (decompTree m k) = k := by
  rw [decompTree]
  split_ifs <;> rfl

/-- Left-to-right list of leaf values (`node x nil nil`) of a `BinaryTree`. -/
def treeLeaves {α : Type*} : BinaryTree α → List α
  | BinaryTree.nil => []
  | BinaryTree.node x BinaryTree.nil BinaryTree.nil => [x]
  | BinaryTree.node _ l r => treeLeaves l ++ treeLeaves r
theorem treeLeaves_def {α : Type*} (tr : BinaryTree α) :
    treeLeaves tr = match tr with
      | BinaryTree.nil => []
      | BinaryTree.node x BinaryTree.nil BinaryTree.nil => [x]
      | BinaryTree.node _ l r => treeLeaves l ++ treeLeaves r := by
  cases tr with
  | nil => rfl
  | node x l r => cases l <;> cases r <;> rfl
@[simp] theorem treeLeaves_nil {α : Type*} :
    treeLeaves (BinaryTree.nil : BinaryTree α) = [] := by rfl
@[simp] theorem treeLeaves_leaf {α : Type*} (x : α) :
    treeLeaves (BinaryTree.node x BinaryTree.nil BinaryTree.nil) = [x] := by rfl
@[simp] theorem treeLeaves_node {α : Type*} (x : α) {l r : BinaryTree α}
    (h : l ≠ BinaryTree.nil ∨ r ≠ BinaryTree.nil) :
    treeLeaves (BinaryTree.node x l r) = treeLeaves l ++ treeLeaves r := by
  cases l <;> cases r
  · simp at h
  · rfl
  · rfl
  · rfl

/-- Leaves of `decompTree m k` when $k \le 1$. -/
theorem treeLeaves_decompTree_of_le_one (m : ℕ) {k : ℕ} (hk : k ≤ 1) :
    treeLeaves (decompTree m k) = [(m, k)] := by
  rw [decompTree_of_le_one m hk, treeLeaves_leaf]

/-- Leaves of `decompTree m k` for reduced `(m, k)` with $k \ge 2$. -/
theorem treeLeaves_decompTree_of_two_le {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    treeLeaves (decompTree m k) =
      treeLeaves (decompTree (canonicalLeftNum m k) (canonicalLeftDen m k)) ++
        treeLeaves (decompTree (canonicalRightNum m k) (canonicalRightDen m k)) := by
  rw [decompTree_of_two_le h hk, treeLeaves_node _ (Or.inl (decompTree_ne_nil _ _))]

/-- Every leaf of `decompTree m k` for a reduced parameter `(m, k)` is one of the two seeds
`(0, 1)` or `(1, 1)`. -/
theorem mem_treeLeaves_decompTree {m k : ℕ} (h : IsReducedParam m k) {p : ℕ × ℕ}
    (hp : p ∈ treeLeaves (decompTree m k)) : p = (0, 1) ∨ p = (1, 1) := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hk : 2 ≤ k
    · rw [treeLeaves_decompTree_of_two_le h hk, List.mem_append] at hp
      have hadj := canonical_areFareyAdjacent h hk
      rcases hp with hpL | hpR
      · exact ih (canonicalLeftDen m k) (canonicalLeftDen_lt m hk)
          (areFareyAdjacent_iff.mp hadj).1 hpL
      · exact ih (canonicalRightDen m k) (canonicalRightDen_lt h hk)
          (areFareyAdjacent_iff.mp hadj).2.1 hpR
    · have hk1 : k = 1 := by have := (isReducedParam_iff.mp h).1; omega
      subst hk1
      rw [treeLeaves_decompTree_of_le_one m (by omega), List.mem_singleton] at hp
      rcases isReducedParam_one_iff.mp h with rfl | rfl <;> simp [hp]

private theorem coreWord_one (m : ℕ) : coreWord m 1 = [0] := by
  simp [coreWord_def]

private theorem coreEdges_one (t m : ℕ) : coreEdges t m 1 = [unitVec 0] := by
  simp [coreEdges_def, coreWord_one]

/-- Both seeds `(0, 1)` and `(1, 1)` have identical lower edge sequences
`[unitVec 0, unitVec (2 * Real.pi / (t : ℝ))]`. -/
theorem seed_lowerEdges_eq (t : ℕ) :
    lowerEdges t 0 1 = [unitVec 0, unitVec (2 * Real.pi / (t : ℝ))] ∧
      lowerEdges t 1 1 = [unitVec 0, unitVec (2 * Real.pi / (t : ℝ))] := by
  have h1 : dirVec t 1 = unitVec (2 * Real.pi / (t : ℝ)) := by
    simpa [decVec_def] using dirVec_mul_eq_decVec (t := t) (k := 1) le_rfl 1
  simp [lowerEdges_def, seed_lowerWord_eq.1, seed_lowerWord_eq.2, h1]

/-- Both seeds `(0, 1)` and `(1, 1)` have identical upper edge sequences
`[unitVec (2 * Real.pi / (t : ℝ)), unitVec 0]`. -/
theorem seed_upperEdges_eq (t : ℕ) :
    upperEdges t 0 1 = [unitVec (2 * Real.pi / (t : ℝ)), unitVec 0] ∧
      upperEdges t 1 1 = [unitVec (2 * Real.pi / (t : ℝ)), unitVec 0] := by
  have h1 : dirVec t 1 = unitVec (2 * Real.pi / (t : ℝ)) := by
    simpa [decVec_def] using dirVec_mul_eq_decVec (t := t) (k := 1) le_rfl 1
  simp [upperEdges_def, seed_upperWord_eq.1, seed_upperWord_eq.2, h1]

/-- Both seeds `(0, 1)` and `(1, 1)` yield the exact same lower path and upper path. -/
theorem seed_paths_eq (t : ℕ) :
    lowerPath t 0 1 = lowerPath t 1 1 ∧ upperPath t 0 1 = upperPath t 1 1 := by
  rw [lowerPath_def, lowerPath_def, upperPath_def, upperPath_def,
    (seed_lowerEdges_eq t).1, (seed_lowerEdges_eq t).2,
    (seed_upperEdges_eq t).1, (seed_upperEdges_eq t).2]
  exact ⟨rfl, rfl⟩

/-- Both seed prototiles `(0, 1)` and `(1, 1)` are 4-gons. -/
theorem seed_prototilePolygon_length (t : ℕ) :
    (lowerEdges t 0 1).length + (upperEdges t 0 1).length = 4 ∧
      (lowerEdges t 1 1).length + (upperEdges t 1 1).length = 4 := by
  rw [(seed_lowerEdges_eq t).1, (seed_lowerEdges_eq t).2,
    (seed_upperEdges_eq t).1, (seed_upperEdges_eq t).2]
  exact ⟨rfl, rfl⟩

private theorem closedBoundaryPolygon_heq {eL₁ eU₁ eL₂ eU₂ : List (EuclideanSpace ℝ (Fin 2))}
    (hL : eL₁ = eL₂) (hU : eU₁ = eU₂) :
    HEq (closedBoundaryPolygon eL₁ eU₁) (closedBoundaryPolygon eL₂ eU₂) := by
  subst hL hU; rfl

/-- Both seeds `(0, 1)` and `(1, 1)` produce the same prototile polygon (`HEq` across the
unexposed edge-length index). -/
theorem seed_prototilePolygon_heq (t : ℕ) :
    HEq (prototilePolygon t 0 1) (prototilePolygon t 1 1) := by
  rw [prototilePolygon_def, prototilePolygon_def]
  exact closedBoundaryPolygon_heq
    ((seed_lowerEdges_eq t).1.trans (seed_lowerEdges_eq t).2.symm)
    ((seed_upperEdges_eq t).1.trans (seed_upperEdges_eq t).2.symm)

/-- Vertex-by-vertex coincidence of `prototilePolygon t 0 1` and `prototilePolygon t 1 1` as
4-vertex unit rhombi. -/
theorem seed_prototilePolygon_vertex (t : ℕ) (i : Fin 4) :
    prototilePolygon t 0 1 (Fin.cast (seed_prototilePolygon_length t).1.symm i) =
      prototilePolygon t 1 1 (Fin.cast (seed_prototilePolygon_length t).2.symm i) := by
  rw [prototilePolygon_def, prototilePolygon_def, closedBoundaryPolygon_apply,
    closedBoundaryPolygon_apply, Fin.val_cast, Fin.val_cast, (seed_lowerEdges_eq t).1,
    (seed_lowerEdges_eq t).2, (seed_upperEdges_eq t).1, (seed_upperEdges_eq t).2]

/-- Signed area of both seed prototiles equals $\sin(2\pi / t)$ for $t \ge 2$. -/
theorem seed_prototilePolygon_signedArea {t : ℕ} (ht : 2 ≤ t) :
    (prototilePolygon t 0 1).signedArea stdPlaneOrientation = Real.sin (2 * Real.pi / (t : ℝ)) ∧
      (prototilePolygon t 1 1).signedArea stdPlaneOrientation =
        Real.sin (2 * Real.pi / (t : ℝ)) := by
  constructor
  · simpa using signedArea_prototilePolygon isReducedParam_zero_one ht
  · simpa using signedArea_prototilePolygon isReducedParam_one_one ht

/-- At $t = 2$, both seed prototiles degenerate to signed area $0$. -/
theorem seed_prototilePolygon_signedArea_two :
    (prototilePolygon 2 0 1).signedArea stdPlaneOrientation = 0 ∧
      (prototilePolygon 2 1 1).signedArea stdPlaneOrientation = 0 := by
  rcases seed_prototilePolygon_signedArea (t := 2) (by omega) with ⟨h0, h1⟩
  have hpi : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  rw [hpi, Real.sin_pi] at h0 h1
  exact ⟨h0, h1⟩

/-- For $t \ge 3$, both seed prototiles are nondegenerate rhombi of strictly positive signed
area $\sin(2\pi / t) > 0$. -/
theorem seed_prototilePolygon_signedArea_pos {t : ℕ} (ht : 3 ≤ t) :
    0 < (prototilePolygon t 0 1).signedArea stdPlaneOrientation ∧
      0 < (prototilePolygon t 1 1).signedArea stdPlaneOrientation := by
  rcases seed_prototilePolygon_signedArea (t := t) (by omega) with ⟨h0, h1⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have h_pos : 0 < 2 * Real.pi / (t : ℝ) := by positivity
  have h_lt_pi : 2 * Real.pi / (t : ℝ) < Real.pi := by
    rw [div_lt_iff₀ ht_pos]
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi h_pos h_lt_pi
  exact ⟨h0 ▸ hsin, h1 ▸ hsin⟩

private theorem isSimple_of_eq_cast {R V P : Type*} [Ring R] [PartialOrder R]
    [AddCommGroup V] [Module R V] [AddTorsor V P] {m n : ℕ} (h : m = n)
    {p : Polygon P m} {q : Polygon P n} (hpq : ∀ i : Fin m, p i = q (Fin.cast h i))
    (hq : q.IsSimple R) : p.IsSimple R := by
  subst h; have hp : p = q := Polygon.ext fun i ↦ hpq i; rwa [hp]

private theorem unitSquarePolygon_edgeSet_coords {i : Fin 4} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Polygon.unitSquarePolygon.edgeSet ℝ i) :
    (i = 0 → x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ∧
      (i = 1 → x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∧
      (i = 2 → x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ∧
      (i = 3 → x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) := by
  rw [Polygon.edgeSet_eq_image_edgePath] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Polygon.edgePath, AffineMap.lineMap_apply_module] <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Polygon.edgePath, AffineMap.lineMap_apply_module] <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Polygon.edgePath, AffineMap.lineMap_apply_module] <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Polygon.edgePath, AffineMap.lineMap_apply_module] <;> linarith

private theorem isSimple_unitSquarePolygon : Polygon.unitSquarePolygon.IsSimple ℝ := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [finRotate_apply], fun i j x hij hxi hxj ↦ ?_⟩
  have hi := unitSquarePolygon_edgeSet_coords hxi
  have hj := unitSquarePolygon_edgeSet_coords hxj
  fin_cases i <;> fin_cases j <;> simp at hij
  · obtain ⟨hx1, _, _⟩ := hi.1 rfl; obtain ⟨hx0, _, _⟩ := hj.2.1 rfl
    exact Or.inl ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_one, hx0, hx1]⟩
  · obtain ⟨hx1, _, _⟩ := hi.1 rfl; obtain ⟨hx1', _, _⟩ := hj.2.2.1 rfl; linarith
  · obtain ⟨hx1, _, _⟩ := hi.1 rfl; obtain ⟨hx0, _, _⟩ := hj.2.2.2 rfl
    exact Or.inr ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_zero, hx0, hx1]⟩
  · obtain ⟨hx0, _, _⟩ := hi.2.1 rfl; obtain ⟨hx1, _, _⟩ := hj.1 rfl
    exact Or.inr ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_one, hx0, hx1]⟩
  · obtain ⟨hx0, _, _⟩ := hi.2.1 rfl; obtain ⟨hx1, _, _⟩ := hj.2.2.1 rfl
    exact Or.inl ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_two, hx0, hx1]⟩
  · obtain ⟨hx0, _, _⟩ := hi.2.1 rfl; obtain ⟨hx0', _, _⟩ := hj.2.2.2 rfl; linarith
  · obtain ⟨hx1, _, _⟩ := hi.2.2.1 rfl; obtain ⟨hx1', _, _⟩ := hj.1 rfl; linarith
  · obtain ⟨hx1, _, _⟩ := hi.2.2.1 rfl; obtain ⟨hx0, _, _⟩ := hj.2.1 rfl
    exact Or.inr ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_two, hx0, hx1]⟩
  · obtain ⟨hx1, _, _⟩ := hi.2.2.1 rfl; obtain ⟨hx0, _, _⟩ := hj.2.2.2 rfl
    exact Or.inl ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_three, hx0, hx1]⟩
  · obtain ⟨hx0, _, _⟩ := hi.2.2.2 rfl; obtain ⟨hx1, _, _⟩ := hj.1 rfl
    exact Or.inl ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_zero, hx0, hx1]⟩
  · obtain ⟨hx0, _, _⟩ := hi.2.2.2 rfl; obtain ⟨hx0', _, _⟩ := hj.2.1 rfl; linarith
  · obtain ⟨hx0, _, _⟩ := hi.2.2.2 rfl; obtain ⟨hx1, _, _⟩ := hj.2.2.1 rfl
    exact Or.inr ⟨by decide, by
      ext a; fin_cases a <;> simp [Polygon.unitSquarePolygon_three, hx0, hx1]⟩

/-- At $t = 2$, neither seed prototile polygon is simple: vertex `0` collides with vertex `2`. -/
theorem not_isSimple_seed_prototilePolygon_two :
    ¬ (prototilePolygon 2 0 1).IsSimple ℝ ∧ ¬ (prototilePolygon 2 1 1).IsSimple ℝ := by
  have hneg (m : ℕ) (hm : m = 0 ∨ m = 1) (hs : (prototilePolygon 2 m 1).IsSimple ℝ) : False := by
    have hlen : (lowerEdges 2 m 1).length + (upperEdges 2 m 1).length = 4 := by
      rcases hm with rfl | rfl <;>
        [exact (seed_prototilePolygon_length 2).1; exact (seed_prototilePolygon_length 2).2]
    let i0 : Fin ((lowerEdges 2 m 1).length + (upperEdges 2 m 1).length) := ⟨0, by omega⟩
    let i2 : Fin ((lowerEdges 2 m 1).length + (upperEdges 2 m 1).length) := ⟨2, by omega⟩
    have hne1 : i0 ≠ finRotate _ i2 := by
      intro heq; have hv := congr_arg Fin.val heq
      have : NeZero ((lowerEdges 2 m 1).length + (upperEdges 2 m 1).length) := ⟨by omega⟩
      rw [finRotate_apply, Fin.val_add, Fin.val_one'] at hv
      dsimp [i0, i2] at hv; rw [hlen] at hv; omega
    have hcoll : prototilePolygon 2 m 1 i0 = prototilePolygon 2 m 1 i2 := by
      have hle : lowerEdges 2 m 1 = [unitVec 0, unitVec (2 * Real.pi / ((2 : ℕ) : ℝ))] := by
        rcases hm with rfl | rfl <;>
          [exact (seed_lowerEdges_eq 2).1; exact (seed_lowerEdges_eq 2).2]
      have hue : upperEdges 2 m 1 = [unitVec (2 * Real.pi / ((2 : ℕ) : ℝ)), unitVec 0] := by
        rcases hm with rfl | rfl <;>
          [exact (seed_upperEdges_eq 2).1; exact (seed_upperEdges_eq 2).2]
      rw [prototilePolygon_def, closedBoundaryPolygon_apply, closedBoundaryPolygon_apply]
      have hi0 : (i0 : ℕ) = 0 := rfl
      have hi2 : (i2 : ℕ) = 2 := rfl
      rw [hi0, hi2, hle, hue]
      ext a; fin_cases a <;> simp [unitVec_apply_zero, unitVec_apply_one]
    exact hs.apply_notMem_edgeSet (by simp [Fin.ext_iff, i0, i2]) hne1
      (hcoll ▸ Polygon.apply_mem_edgeSet_self ℝ (prototilePolygon 2 m 1) i2)
  exact ⟨hneg 0 (Or.inl rfl), hneg 1 (Or.inr rfl)⟩

/-- For $t \ge 3$, both seed prototiles `(0, 1)` and `(1, 1)` are simple $4$-gons (each an
injective affine image of the unit square into a nondegenerate unit rhombus). -/
theorem isSimple_seed_prototilePolygon {t : ℕ} (ht : 3 ≤ t) :
    (prototilePolygon t 0 1).IsSimple ℝ ∧ (prototilePolygon t 1 1).IsSimple ℝ := by
  let θ : ℝ := 2 * Real.pi / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hθpi : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ ht_pos]
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) hθpi).ne'
  let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ !₂[v 0 + v 1 * Real.cos θ, v 1 * Real.sin θ]
      map_add' := fun u v ↦ by ext a; fin_cases a <;> simp <;> ring
      map_smul' := fun r v ↦ by ext a; fin_cases a <;> simp <;> ring }
  have hlin_inj : Function.Injective lin := by
    intro u v huv
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) huv
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) huv
    simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hu1 : u 1 = v 1 := mul_right_cancel₀ hsin_ne h1
    have hu0 : u 0 = v 0 := by rw [hu1] at h0; linarith
    ext a; fin_cases a <;> assumption
  have h01 : (prototilePolygon t 0 1).IsSimple ℝ := by
    refine isSimple_of_eq_cast (seed_prototilePolygon_length t).1
      (q := Polygon.unitSquarePolygon.map lin.toAffineMap) (fun i ↦ ?_)
      (isSimple_unitSquarePolygon.map hlin_inj)
    rw [Polygon.map_apply, prototilePolygon_def, closedBoundaryPolygon_apply]
    have hcast : ∀ j : Fin 4,
        ((([unitVec 0, unitVec θ] ++
            ([unitVec θ, unitVec 0] : List (EuclideanSpace ℝ (Fin 2))).reverse.map (- ·))).take
          j.1).sum = lin.toAffineMap (Polygon.unitSquarePolygon j) := by
      intro j
      fin_cases j
      · ext a; fin_cases a <;>
          simp [lin, Polygon.unitSquarePolygon_zero]
      · ext a; fin_cases a <;>
          simp [lin, Polygon.unitSquarePolygon_one]
      · ext a; fin_cases a <;>
          simp [lin, Polygon.unitSquarePolygon_two]
      · ext a; fin_cases a <;>
          simp [lin, Polygon.unitSquarePolygon_three]
    have htake : ∀ n : ℕ,
        (lowerEdges t 0 1 ++ (upperEdges t 0 1).reverse.map (- ·)).take n =
          ([unitVec 0, unitVec θ] ++
            ([unitVec θ, unitVec 0] : List (EuclideanSpace ℝ (Fin 2))).reverse.map (- ·)).take n :=
      fun n ↦ by
        rw [(seed_lowerEdges_eq t).1, (seed_upperEdges_eq t).1]
    exact (congr_arg List.sum (htake i.1)).trans
      (hcast (Fin.cast (seed_prototilePolygon_length t).1 i))
  have h11 : (prototilePolygon t 1 1).IsSimple ℝ := by
    refine isSimple_of_eq_cast
      ((seed_prototilePolygon_length t).2.trans (seed_prototilePolygon_length t).1.symm)
      (q := prototilePolygon t 0 1) (fun i ↦ ?_) h01
    have hi : Fin.cast (seed_prototilePolygon_length t).1.symm
        (Fin.cast (seed_prototilePolygon_length t).2 i) =
        Fin.cast ((seed_prototilePolygon_length t).2.trans
          (seed_prototilePolygon_length t).1.symm) i := rfl
    simpa [hi] using
      (seed_prototilePolygon_vertex t (Fin.cast (seed_prototilePolygon_length t).2 i)).symm
  exact ⟨h01, h11⟩

/-! ### Canonical Stern--Brocot Tree Bridge -/

private theorem coprime_of_farey_det {m₁ k₁ m₂ k₂ : ℕ} (hdet : m₁ * k₂ + 1 = m₂ * k₁) :
    Nat.Coprime m₁ k₁ ∧ Nat.Coprime m₂ k₂ := by
  rw [← Nat.isCoprime_iff_coprime, ← Nat.isCoprime_iff_coprime]
  have h1 : (m₁ : ℤ) * k₂ + 1 = m₂ * k₁ := by exact_mod_cast hdet
  exact ⟨⟨-(k₂ : ℤ), (m₂ : ℤ), by linarith⟩, ⟨(k₁ : ℤ), -(m₁ : ℤ), by linarith⟩⟩

private theorem fareyIntervalAt_left_lt_right_of_two_le {m₁ k₁ m₂ k₂ : ℕ}
    (hadj : AreFareyAdjacent m₁ k₁ m₂ k₂) (hk₁ : k₁ < k₂) :
    AreFareyAdjacent m₁ k₁ (m₂ - m₁) (k₂ - k₁) := by
  have h1 := isReducedParam_iff.mp (areFareyAdjacent_iff.mp hadj).1
  have hdet := hadj.star_det_nat
  have hm₁_le : m₁ ≤ m₂ := by
    by_cases hm₁ : m₁ = 0
    · omega
    · have : m₁ * k₁ < m₂ * k₁ := by nlinarith
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
  have hm₂_lt : m₂ < k₂ := ((isReducedParam_of_two_le_iff (by omega : 2 ≤ k₂)).mp
    (areFareyAdjacent_iff.mp hadj).2.1).2.1
  have hm₁_lt : m₁ < k₁ := by
    by_contra hge
    have hm₁_eq : m₁ = k₁ := by omega
    rw [hm₁_eq] at hdet
    have hk₁1 : k₁ = 1 := by nlinarith
    subst hk₁1; omega
  have hk_sub : k₁ - m₁ ≤ k₂ - m₂ := by
    have hdetz : (m₁ : ℤ) * ((k₁ : ℤ) + k₂) + 1 = k₁ * (m₁ + m₂) := by exact_mod_cast hdet
    have hmul : ((k₂ - m₂ : ℕ) : ℤ) * k₁ + 1 = ((k₁ - m₁ : ℕ) : ℤ) * k₂ := by
      zify [h1.2.1, hm₂_lt.le]; linear_combination hdetz
    have hk₁_ltz : (k₁ : ℤ) + 1 ≤ k₂ := by exact_mod_cast hk₁
    have hkm₁z : (1 : ℤ) ≤ (k₁ - m₁ : ℕ) := by exact_mod_cast (by omega : 1 ≤ k₁ - m₁)
    have hle : ((k₁ - m₁ : ℕ) : ℤ) * k₁ + 1 ≤ ((k₂ - m₂ : ℕ) : ℤ) * k₁ + 1 := by nlinarith
    have hle2 : ((k₁ - m₁ : ℕ) : ℤ) ≤ (k₂ - m₂ : ℕ) := by
      have hk₁_posz : (0 : ℤ) < k₁ := by exact_mod_cast h1.1
      nlinarith
    exact Int.ofNat_le.mp hle2
  have hdet' : m₁ * (k₂ - k₁) + 1 = (m₂ - m₁) * k₁ := by
    zify [hk₁.le, hm₁_le]; linarith
  have hc₂ := (coprime_of_farey_det hdet').2
  exact areFareyAdjacent_iff_nat.mpr
    ⟨(areFareyAdjacent_iff.mp hadj).1,
     isReducedParam_iff.mpr ⟨by omega, by omega, hc₂⟩, hdet'⟩

private theorem fareyIntervalAt_right_lt_left_of_two_le {m₁ k₁ m₂ k₂ : ℕ}
    (hadj : AreFareyAdjacent m₁ k₁ m₂ k₂) (hk₂ : k₂ < k₁) :
    AreFareyAdjacent (m₁ - m₂) (k₁ - k₂) m₂ k₂ := by
  have h1 := isReducedParam_iff.mp (areFareyAdjacent_iff.mp hadj).1
  have h2 := isReducedParam_iff.mp (areFareyAdjacent_iff.mp hadj).2.1
  have hdet := hadj.star_det_nat
  have hm₂_pos : 1 ≤ m₂ := by
    by_contra h0
    rw [show m₂ = 0 by omega] at hdet; nlinarith
  have hm₂_le : m₂ ≤ m₁ := by
    have : m₂ * k₂ ≤ m₁ * k₂ := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hsub_le : k₂ - m₂ ≤ k₁ - m₁ := by
    by_cases hkm₂ : k₂ - m₂ = 0
    · omega
    · have hmul : (k₁ - m₁) * k₂ = (k₂ - m₂) * k₁ + 1 := by
        zify [h1.2.1, h2.2.1]; linarith
      have : (k₂ - m₂) * k₂ < (k₁ - m₁) * k₂ := by nlinarith
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
  have hdet' : (m₁ - m₂) * k₂ + 1 = m₂ * (k₁ - k₂) := by
    zify [hk₂.le, hm₂_le]; linarith
  have hc₁ := (coprime_of_farey_det hdet').1
  exact areFareyAdjacent_iff_nat.mpr
    ⟨isReducedParam_iff.mpr ⟨by omega, by omega, hc₁⟩,
     (areFareyAdjacent_iff.mp hadj).2.1, hdet'⟩

/-- For every reduced parameter `(m, k)` with $k \ge 2$, the canonical Farey parents
`((m₁, k₁), (m₂, k₂))` appear as an exact node `Int.fareyIntervalAt n j` ($j < 2^n$) in the
unit-interval Farey--Stern--Brocot subdivision tree rooted at
`Int.unitFareyInterval = ((0, 1), (1, 1))`, with mediant `(m, k)`. -/
theorem canonicalParents_eq_fareyIntervalAt {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    ∃ n j : ℕ, j < 2 ^ n ∧
      Int.fareyIntervalAt n j =
        (((canonicalLeftNum m k : ℤ), (canonicalLeftDen m k : ℤ)),
          ((canonicalRightNum m k : ℤ), (canonicalRightDen m k : ℤ))) ∧
      Int.fareyMediant (Int.fareyIntervalAt n j).1 (Int.fareyIntervalAt n j).2 =
        ((m : ℤ), (k : ℤ)) := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have hm1 : m = 1 := by
        rcases (isReducedParam_of_two_le_iff (by omega)).mp h with ⟨hm, hmk, _⟩; omega
      subst hm1
      have h01 : AreFareyAdjacent 0 1 1 1 := by
        rw [areFareyAdjacent_iff_nat, isReducedParam_iff, isReducedParam_iff]; decide
      rcases eq_canonical_of_areFareyAdjacent_add h01 rfl rfl with
        ⟨hm₁_eq, hk₁_eq, hm₂_eq, hk₂_eq⟩
      refine ⟨0, 0, by simp, ?_, ?_⟩
      · rw [Int.fareyIntervalAt_zero, Int.unitFareyInterval_def, ← hm₁_eq, ← hk₁_eq,
          ← hm₂_eq, ← hk₂_eq]
        rfl
      · rw [Int.fareyIntervalAt_zero, Int.unitFareyInterval_def, Int.fareyMediant_mk]
        norm_num
    · have hadj := canonical_areFareyAdjacent h (by omega)
      have hk₁_pos := one_le_canonicalLeftDen h (by omega)
      have hk₂_pos := one_le_canonicalRightDen m (by omega)
      have hk₁_lt := canonicalLeftDen_lt m (by omega : 2 ≤ k)
      have hk₂_lt := canonicalRightDen_lt h (by omega : 2 ≤ k)
      have hk_sum := canonicalLeftDen_add_canonicalRightDen (m := m) (by omega : 2 ≤ k)
      have hm_sum := canonicalLeftNum_add_canonicalRightNum h (by omega : 2 ≤ k)
      have hne_den : canonicalLeftDen m k ≠ canonicalRightDen m k := by
        intro heq
        have hdet := hadj.star_det_nat
        rw [← heq] at hdet
        have hmul : (canonicalRightNum m k - canonicalLeftNum m k) * canonicalLeftDen m k = 1 := by
          zify [show canonicalLeftNum m k ≤ canonicalRightNum m k by
            by_contra hlt; nlinarith]
          linarith
        have := Nat.eq_one_of_mul_eq_one_left hmul
        omega
      rcases lt_or_gt_of_ne hne_den with hlt | hgt
      · have hadj' := fareyIntervalAt_left_lt_right_of_two_le hadj hlt
        have hredR := (areFareyAdjacent_iff.mp hadj).2.1
        have hk₂_ge : 2 ≤ canonicalRightDen m k := by omega
        have hm₁_le : canonicalLeftNum m k ≤ canonicalRightNum m k := by
          by_cases hm₁0 : canonicalLeftNum m k = 0
          · omega
          · have hdet := hadj.star_det_nat
            have : canonicalLeftNum m k * canonicalLeftDen m k <
                canonicalRightNum m k * canonicalLeftDen m k := by nlinarith
            exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
        rcases eq_canonical_of_areFareyAdjacent_add hadj'
            (by omega : canonicalLeftNum m k + (canonicalRightNum m k - canonicalLeftNum m k) =
              canonicalRightNum m k)
            (by omega : canonicalLeftDen m k + (canonicalRightDen m k - canonicalLeftDen m k) =
              canonicalRightDen m k) with ⟨hlm, hlk, hrm, hrk⟩
        rcases ih (canonicalRightDen m k) hk₂_lt hredR hk₂_ge with ⟨n', j', hj', hJ, _⟩
        refine ⟨n' + 1, 2 * j', by rw [pow_succ']; omega, ?_, ?_⟩
        · rw [Int.fareyIntervalAt_succ_two_mul, Int.fareyLeftSubinterval_def, hJ,
            Int.fareyMediant_mk, ← hlm, ← hlk, ← hrm, ← hrk]
          simp only [Nat.cast_sub hm₁_le, Nat.cast_sub hlt.le]
          ext <;> simp
        · rw [Int.fareyIntervalAt_succ_two_mul, Int.fareyLeftSubinterval_def, hJ,
            Int.fareyMediant_mk, Int.fareyMediant_mk, ← hlm, ← hlk, ← hrm, ← hrk]
          simp only [Nat.cast_sub hm₁_le, Nat.cast_sub hlt.le]
          ext <;> simp <;> omega
      · have hadj' := fareyIntervalAt_right_lt_left_of_two_le hadj hgt
        have hredL := (areFareyAdjacent_iff.mp hadj).1
        have hk₁_ge : 2 ≤ canonicalLeftDen m k := by omega
        have hm₂_le : canonicalRightNum m k ≤ canonicalLeftNum m k := by
          have hm₂_pos : 1 ≤ canonicalRightNum m k := one_le_canonicalRightNum h (by omega)
          have hdet := hadj.star_det_nat
          have : canonicalRightNum m k * canonicalRightDen m k ≤
              canonicalLeftNum m k * canonicalRightDen m k := by nlinarith
          exact Nat.le_of_mul_le_mul_right this (by omega)
        rcases eq_canonical_of_areFareyAdjacent_add hadj'
            (by omega : (canonicalLeftNum m k - canonicalRightNum m k) + canonicalRightNum m k =
              canonicalLeftNum m k)
            (by omega : (canonicalLeftDen m k - canonicalRightDen m k) + canonicalRightDen m k =
              canonicalLeftDen m k) with ⟨hlm, hlk, hrm, hrk⟩
        rcases ih (canonicalLeftDen m k) hk₁_lt hredL hk₁_ge with ⟨n', j', hj', hJ, _⟩
        refine ⟨n' + 1, 2 * j' + 1, by rw [pow_succ']; omega, ?_, ?_⟩
        · rw [Int.fareyIntervalAt_succ_two_mul_add_one, Int.fareyRightSubinterval_def, hJ,
            Int.fareyMediant_mk, ← hlm, ← hlk, ← hrm, ← hrk]
          simp only [Nat.cast_sub hm₂_le, Nat.cast_sub hgt.le]
          ext <;> simp
        · rw [Int.fareyIntervalAt_succ_two_mul_add_one, Int.fareyRightSubinterval_def, hJ,
            Int.fareyMediant_mk, Int.fareyMediant_mk, ← hlm, ← hlk, ← hrm, ← hrk]
          simp only [Nat.cast_sub hm₂_le, Nat.cast_sub hgt.le]
          ext <;> simp <;> omega

private theorem fareyIntervalAt_fst_ancestor {n j : ℕ} (hj : j < 2 ^ n)
    (hne : (Int.fareyIntervalAt n j).1 ≠ (0, 1)) :
    ∃ n' < n,
      let j' := j / 2 ^ (n - n')
      j' < 2 ^ n' ∧
        Int.fareyMediant (Int.fareyIntervalAt n' j').1 (Int.fareyIntervalAt n' j').2 =
          (Int.fareyIntervalAt n j).1 := by
  induction n generalizing j with
  | zero =>
    exfalso; apply hne
    rw [Int.fareyIntervalAt_zero, Int.unitFareyInterval_fst]
  | succ n ih =>
    have hj2 : j / 2 < 2 ^ n := by rw [pow_succ'] at hj; omega
    by_cases hmod : j % 2 = 0
    · rw [Int.fareyIntervalAt_succ_of_mod_two_eq_zero hmod, Int.fareyLeftSubinterval_fst] at hne ⊢
      rcases ih hj2 hne with ⟨n', hn', hj', hmed⟩
      refine ⟨n', Nat.lt_succ_of_lt hn', ?_⟩
      dsimp only at hj' hmed ⊢
      have hpow : 2 ^ (n + 1 - n') = 2 * 2 ^ (n - n') := by
        rw [show n + 1 - n' = (n - n') + 1 by omega, pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul]
      exact ⟨hj', hmed⟩
    · have hmod1 : j % 2 = 1 := by omega
      rw [Int.fareyIntervalAt_succ_of_mod_two_eq_one hmod1, Int.fareyRightSubinterval_fst]
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      dsimp only
      rw [show n + 1 - n = 1 by omega, pow_one]
      exact ⟨hj2, rfl⟩

private theorem fareyIntervalAt_snd_ancestor {n j : ℕ} (hj : j < 2 ^ n)
    (hne : (Int.fareyIntervalAt n j).2 ≠ (1, 1)) :
    ∃ n' < n,
      let j' := j / 2 ^ (n - n')
      j' < 2 ^ n' ∧
        Int.fareyMediant (Int.fareyIntervalAt n' j').1 (Int.fareyIntervalAt n' j').2 =
          (Int.fareyIntervalAt n j).2 := by
  induction n generalizing j with
  | zero =>
    exfalso; apply hne
    rw [Int.fareyIntervalAt_zero, Int.unitFareyInterval_snd]
  | succ n ih =>
    have hj2 : j / 2 < 2 ^ n := by rw [pow_succ'] at hj; omega
    by_cases hmod : j % 2 = 0
    · rw [Int.fareyIntervalAt_succ_of_mod_two_eq_zero hmod, Int.fareyLeftSubinterval_snd]
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      dsimp only
      rw [show n + 1 - n = 1 by omega, pow_one]
      exact ⟨hj2, rfl⟩
    · have hmod1 : j % 2 = 1 := by omega
      rw [Int.fareyIntervalAt_succ_of_mod_two_eq_one hmod1, Int.fareyRightSubinterval_snd] at hne ⊢
      rcases ih hj2 hne with ⟨n', hn', hj', hmed⟩
      refine ⟨n', Nat.lt_succ_of_lt hn', ?_⟩
      dsimp only at hj' hmed ⊢
      have hpow : 2 ^ (n + 1 - n') = 2 * 2 ^ (n - n') := by
        rw [show n + 1 - n' = (n - n') + 1 by omega, pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul]
      exact ⟨hj', hmed⟩

/-- When the canonical left parent of reduced `(m, k)` ($k \ge 2$) is non-seed
(`2 ≤ canonicalLeftDen m k`), it appears as the mediant of a strict dyadic-tree ancestor of
`(m, k)` in `Int.fareyIntervalAt`, strictly to the left of `m / k`. -/
theorem canonicalLeft_fareyIntervalAt_ancestor {m k : ℕ} (h : IsReducedParam m k)
    (hk : 2 ≤ k) (hk₁ : 2 ≤ canonicalLeftDen m k) :
    ∃ n j n' j' : ℕ, n' < n ∧ j < 2 ^ n ∧ j' = j / 2 ^ (n - n') ∧ j' < 2 ^ n' ∧
      Int.fareyIntervalAt n j =
        (((canonicalLeftNum m k : ℤ), (canonicalLeftDen m k : ℤ)),
          ((canonicalRightNum m k : ℤ), (canonicalRightDen m k : ℤ))) ∧
      Int.fareyMediant (Int.fareyIntervalAt n j).1 (Int.fareyIntervalAt n j).2 =
        ((m : ℤ), (k : ℤ)) ∧
      Int.fareyMediant (Int.fareyIntervalAt n' j').1 (Int.fareyIntervalAt n' j').2 =
        ((canonicalLeftNum m k : ℤ), (canonicalLeftDen m k : ℤ)) ∧
      ((canonicalLeftNum m k : ℚ) / (canonicalLeftDen m k : ℚ) < (m : ℚ) / (k : ℚ)) := by
  rcases canonicalParents_eq_fareyIntervalAt h hk with ⟨n, j, hj, hJ, hmed⟩
  have hne : (Int.fareyIntervalAt n j).1 ≠ (0, 1) := by
    rw [hJ]; intro heq; have hsnd := congr_arg Prod.snd heq; norm_num at hsnd; omega
  rcases fareyIntervalAt_fst_ancestor hj hne with ⟨n', hn', hj', hmedL⟩
  refine ⟨n, j, n', j / 2 ^ (n - n'), hn', hj, rfl, hj', hJ, hmed, ?_, ?_⟩
  · rw [hmedL, hJ]
  · have hadj := canonical_areFareyAdjacent h hk
    have hm_sum : (m : ℚ) = canonicalLeftNum m k + canonicalRightNum m k := by
      exact_mod_cast (canonicalLeftNum_add_canonicalRightNum h hk).symm
    have hk_sum : (k : ℚ) = canonicalLeftDen m k + canonicalRightDen m k := by
      exact_mod_cast (canonicalLeftDen_add_canonicalRightDen (m := m) hk).symm
    have hlt := hadj.slope_lt
    have h1 := (areFareyAdjacent_iff.mp hadj).1
    have h2 := (areFareyAdjacent_iff.mp hadj).2.1
    have hk₁_pos : (0 : ℚ) < (canonicalLeftDen m k : ℚ) :=
      Nat.cast_pos.mpr (isReducedParam_iff.mp h1).1
    have hk₂_pos : (0 : ℚ) < (canonicalRightDen m k : ℚ) :=
      Nat.cast_pos.mpr (isReducedParam_iff.mp h2).1
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hk₁_pos hk₂_pos] at hlt
    rw [div_lt_div_iff₀ hk₁_pos hk_pos]
    nlinarith

/-- When the canonical right parent of reduced `(m, k)` ($k \ge 2$) is non-seed
(`2 ≤ canonicalRightDen m k`), it appears as the mediant of a strict dyadic-tree ancestor of
`(m, k)` in `Int.fareyIntervalAt`, strictly to the right of `m / k`. -/
theorem canonicalRight_fareyIntervalAt_ancestor {m k : ℕ} (h : IsReducedParam m k)
    (hk : 2 ≤ k) (hk₂ : 2 ≤ canonicalRightDen m k) :
    ∃ n j n' j' : ℕ, n' < n ∧ j < 2 ^ n ∧ j' = j / 2 ^ (n - n') ∧ j' < 2 ^ n' ∧
      Int.fareyIntervalAt n j =
        (((canonicalLeftNum m k : ℤ), (canonicalLeftDen m k : ℤ)),
          ((canonicalRightNum m k : ℤ), (canonicalRightDen m k : ℤ))) ∧
      Int.fareyMediant (Int.fareyIntervalAt n j).1 (Int.fareyIntervalAt n j).2 =
        ((m : ℤ), (k : ℤ)) ∧
      Int.fareyMediant (Int.fareyIntervalAt n' j').1 (Int.fareyIntervalAt n' j').2 =
        ((canonicalRightNum m k : ℤ), (canonicalRightDen m k : ℤ)) ∧
      ((m : ℚ) / (k : ℚ) < (canonicalRightNum m k : ℚ) / (canonicalRightDen m k : ℚ)) := by
  rcases canonicalParents_eq_fareyIntervalAt h hk with ⟨n, j, hj, hJ, hmed⟩
  have hne : (Int.fareyIntervalAt n j).2 ≠ (1, 1) := by
    rw [hJ]; intro heq; have hsnd := congr_arg Prod.snd heq; norm_num at hsnd; omega
  rcases fareyIntervalAt_snd_ancestor hj hne with ⟨n', hn', hj', hmedR⟩
  refine ⟨n, j, n', j / 2 ^ (n - n'), hn', hj, rfl, hj', hJ, hmed, ?_, ?_⟩
  · rw [hmedR, hJ]
  · have hadj := canonical_areFareyAdjacent h hk
    have hm_sum : (m : ℚ) = canonicalLeftNum m k + canonicalRightNum m k := by
      exact_mod_cast (canonicalLeftNum_add_canonicalRightNum h hk).symm
    have hk_sum : (k : ℚ) = canonicalLeftDen m k + canonicalRightDen m k := by
      exact_mod_cast (canonicalLeftDen_add_canonicalRightDen (m := m) hk).symm
    have hlt := hadj.slope_lt
    have h1 := (areFareyAdjacent_iff.mp hadj).1
    have h2 := (areFareyAdjacent_iff.mp hadj).2.1
    have hk₁_pos : (0 : ℚ) < (canonicalLeftDen m k : ℚ) :=
      Nat.cast_pos.mpr (isReducedParam_iff.mp h1).1
    have hk₂_pos : (0 : ℚ) < (canonicalRightDen m k : ℚ) :=
      Nat.cast_pos.mpr (isReducedParam_iff.mp h2).1
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hk₁_pos hk₂_pos] at hlt
    rw [div_lt_div_iff₀ hk_pos hk₂_pos]
    nlinarith

/-! ### Upward Generation and Carry-Word Readout (Corollary 5.3) -/

/-- Upward core edge reconstruction along a decomposition tree starting from single horizontal
unit edges `[unitVec 0]` at the leaves and applying `fanTwistCoreSplice` at internal nodes. -/
noncomputable def reconstructCoreEdges (t : ℕ) :
    BinaryTree (ℕ × ℕ) → List (EuclideanSpace ℝ (Fin 2))
  | BinaryTree.nil => []
  | BinaryTree.node _ BinaryTree.nil BinaryTree.nil => [unitVec 0]
  | BinaryTree.node _ left right =>
      fanTwistCoreSplice t (treeDenom left) (treeDenom right)
        (reconstructCoreEdges t left) (reconstructCoreEdges t right)
theorem reconstructCoreEdges_def (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    reconstructCoreEdges t tr = match tr with
      | BinaryTree.nil => []
      | BinaryTree.node _ BinaryTree.nil BinaryTree.nil => [unitVec 0]
      | BinaryTree.node _ left right =>
          fanTwistCoreSplice t (treeDenom left) (treeDenom right)
            (reconstructCoreEdges t left) (reconstructCoreEdges t right) := by
  cases tr with
  | nil => rfl
  | node x l r => cases l <;> cases r <;> rfl
@[simp] theorem reconstructCoreEdges_nil (t : ℕ) :
    reconstructCoreEdges t BinaryTree.nil = [] := by rfl
@[simp] theorem reconstructCoreEdges_leaf (t : ℕ) (p : ℕ × ℕ) :
    reconstructCoreEdges t (BinaryTree.node p BinaryTree.nil BinaryTree.nil) = [unitVec 0] := by
  rfl
@[simp] theorem reconstructCoreEdges_node (t : ℕ) (p : ℕ × ℕ) {l r : BinaryTree (ℕ × ℕ)}
    (h : l ≠ BinaryTree.nil ∨ r ≠ BinaryTree.nil) :
    reconstructCoreEdges t (BinaryTree.node p l r) =
      fanTwistCoreSplice t (treeDenom l) (treeDenom r)
        (reconstructCoreEdges t l) (reconstructCoreEdges t r) := by
  cases l <;> cases r
  · simp at h
  · rfl
  · rfl
  · rfl

/-- Upward lower-edge reconstruction obtained by appending the invariant terminal edge of angle
$2\pi / t$ to `reconstructCoreEdges t tr`. -/
noncomputable def reconstructLowerEdges (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  reconstructCoreEdges t tr ++ [unitVec (2 * Real.pi / (t : ℝ))]
theorem reconstructLowerEdges_def (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    reconstructLowerEdges t tr =
      reconstructCoreEdges t tr ++ [unitVec (2 * Real.pi / (t : ℝ))] := by rfl

/-- Upward lower polygonal path starting at `0` reconstructed from `tr`. -/
noncomputable def reconstructLowerPath (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  edgePathVertices (reconstructLowerEdges t tr)
theorem reconstructLowerPath_def (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    reconstructLowerPath t tr = edgePathVertices (reconstructLowerEdges t tr) := by rfl

/-- Upward fan-twist splicing from `[unitVec 0]` along `decompTree m k` reconstructs
`coreEdges t m k` identically for every reduced `(m, k)` and $t \ge 2$. -/
theorem reconstructCoreEdges_decompTree {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    reconstructCoreEdges t (decompTree m k) = coreEdges t m k := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hk : 2 ≤ k
    · have hadj := canonical_areFareyAdjacent h hk
      have ihL := ih (canonicalLeftDen m k) (canonicalLeftDen_lt m hk)
        (areFareyAdjacent_iff.mp hadj).1
      have ihR := ih (canonicalRightDen m k) (canonicalRightDen_lt h hk)
        (areFareyAdjacent_iff.mp hadj).2.1
      rw [decompTree_of_two_le h hk,
        reconstructCoreEdges_node _ _ (Or.inl (decompTree_ne_nil _ _)),
        treeDenom_decompTree, treeDenom_decompTree, ihL, ihR,
        ← fanTwistCoreEdges_def, canonical_fanTwistCoreEdges h hk ht]
    · have hk1 : k = 1 := by have := (isReducedParam_iff.mp h).1; omega
      subst hk1
      rw [decompTree_of_le_one m (by omega), reconstructCoreEdges_leaf, coreEdges_one]

/-- Upward reconstruction along `decompTree m k` reproduces `lowerEdges t m k`. -/
theorem reconstructLowerEdges_decompTree {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    reconstructLowerEdges t (decompTree m k) = lowerEdges t m k := by
  have hk : 1 ≤ k := (isReducedParam_iff.mp h).1
  have hterm : dirVec (t * k) k = unitVec (2 * Real.pi / (t : ℝ)) := by
    simpa [decVec_def] using dirVec_mul_eq_decVec (t := t) hk 1
  rw [reconstructLowerEdges_def, reconstructCoreEdges_decompTree h ht, lowerEdges_def,
    lowerWord_def, List.map_append, List.map_singleton, ← coreEdges_def, hterm]

/-- Upward reconstruction along `decompTree m k` reproduces `lowerPath t m k`. -/
theorem reconstructLowerPath_decompTree {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    reconstructLowerPath t (decompTree m k) = lowerPath t m k := by
  rw [reconstructLowerPath_def, lowerPath_def, reconstructLowerEdges_decompTree h ht]

namespace BoundaryTemplate

/-- Attach the prefix and suffix decoration edges of `tmpl` around an arbitrary core edge
sequence `core` (dropping the initial `unitVec 0` edge when `tmpl.includeZeroCore = false`). -/
noncomputable def attachDecorations (tmpl : BoundaryTemplate) (t : ℕ)
    (core : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) :=
  tmpl.prefixDecs.map (decVec t) ++
    (if tmpl.includeZeroCore then core else core.tail) ++
    tmpl.suffixDecs.map (decVec t)
theorem attachDecorations_def (tmpl : BoundaryTemplate) (t : ℕ)
    (core : List (EuclideanSpace ℝ (Fin 2))) :
    tmpl.attachDecorations t core =
      tmpl.prefixDecs.map (decVec t) ++
        (if tmpl.includeZeroCore then core else core.tail) ++
        tmpl.suffixDecs.map (decVec t) := by rfl
@[simp] theorem length_attachDecorations (tmpl : BoundaryTemplate) (t : ℕ)
    (core : List (EuclideanSpace ℝ (Fin 2))) :
    (tmpl.attachDecorations t core).length =
      tmpl.prefixDecs.length +
        (if tmpl.includeZeroCore then core.length else core.length - 1) +
        tmpl.suffixDecs.length := by
  rw [attachDecorations_def]
  cases tmpl.includeZeroCore <;> simp [Nat.add_assoc]

/-- Attaching decorations to a fan-twist spliced core coincides with `spliceCoreEdges`. -/
theorem attachDecorations_fanTwistCoreSplice (tmpl : BoundaryTemplate) (t k₁ k₂ : ℕ)
    (core₁ core₂ : List (EuclideanSpace ℝ (Fin 2))) :
    tmpl.attachDecorations t (fanTwistCoreSplice t k₁ k₂ core₁ core₂) =
      tmpl.spliceCoreEdges t k₁ k₂ core₁ core₂ := by
  rw [attachDecorations_def, spliceCoreEdges_def]

/-- Attaching `tmpl`'s decorations to `coreEdges t m k` reproduces `tmpl.evalEdges t m k`
for all $k \ge 1$. -/
theorem attachDecorations_coreEdges {t m k : ℕ} (hk : 1 ≤ k) (tmpl : BoundaryTemplate) :
    tmpl.attachDecorations t (coreEdges t m k) = tmpl.evalEdges t m k := by
  rw [attachDecorations_def, tmpl.evalEdges_eq_of_one_le hk]

/-- Combining Part (1) and decoration attachment: attaching `tmpl`'s decorations to the
single-edge tree reconstruction `reconstructCoreEdges t (decompTree m k)` yields
`tmpl.evalEdges t m k` directly. -/
theorem attachDecorations_reconstructCoreEdges {t m k : ℕ} (h : IsReducedParam m k)
    (ht : 2 ≤ t) (tmpl : BoundaryTemplate) :
    tmpl.attachDecorations t (reconstructCoreEdges t (decompTree m k)) =
      tmpl.evalEdges t m k := by
  rw [reconstructCoreEdges_decompTree h ht,
    tmpl.attachDecorations_coreEdges (isReducedParam_iff.mp h).1]

/-- Vertex path version of `attachDecorations_reconstructCoreEdges`. -/
theorem edgePathVertices_attachDecorations_reconstructCoreEdges {t m k : ℕ}
    (h : IsReducedParam m k) (ht : 2 ≤ t) (tmpl : BoundaryTemplate) :
    edgePathVertices (tmpl.attachDecorations t (reconstructCoreEdges t (decompTree m k))) =
      tmpl.evalPath t m k := by
  rw [tmpl.attachDecorations_reconstructCoreEdges h ht, evalPath_def]

end BoundaryTemplate

/-- Upward upper-edge reconstruction obtained by attaching `Table1Variant.original.upperTemplate`
decorations around `reconstructCoreEdges t tr`. -/
noncomputable def reconstructUpperEdges (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  Table1Variant.original.upperTemplate.attachDecorations t (reconstructCoreEdges t tr)
theorem reconstructUpperEdges_def (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    reconstructUpperEdges t tr =
      Table1Variant.original.upperTemplate.attachDecorations t (reconstructCoreEdges t tr) := by
  rfl

/-- Upward upper polygonal path starting at `0` reconstructed from `tr`. -/
noncomputable def reconstructUpperPath (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  edgePathVertices (reconstructUpperEdges t tr)
theorem reconstructUpperPath_def (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    reconstructUpperPath t tr = edgePathVertices (reconstructUpperEdges t tr) := by rfl

/-- Upward reconstruction along `decompTree m k` reproduces `upperEdges t m k`. -/
theorem reconstructUpperEdges_decompTree {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    reconstructUpperEdges t (decompTree m k) = upperEdges t m k := by
  have hk : 1 ≤ k := (isReducedParam_iff.mp h).1
  rw [reconstructUpperEdges_def, reconstructCoreEdges_decompTree h ht,
    Table1Variant.original.upperTemplate.attachDecorations_coreEdges hk,
    Table1Variant.original_upperTemplate_evalEdges t hk]

/-- Upward reconstruction along `decompTree m k` reproduces `upperPath t m k`. -/
theorem reconstructUpperPath_decompTree {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    reconstructUpperPath t (decompTree m k) = upperPath t m k := by
  rw [reconstructUpperPath_def, upperPath_def, reconstructUpperEdges_decompTree h ht]

/-- Upper-boundary template splicing of the canonical Farey parents reproduces `upperPath t m k`. -/
theorem canonical_upper_splicePath {t m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k)
    (ht : 2 ≤ t) :
    Table1Variant.original.upperTemplate.splicePath t
        (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) =
      upperPath t m k := by
  have hsp := Table1Variant.original_upper_splicePath_eq_upperPath
    (canonical_areFareyAdjacent h hk) ht
  rwa [canonicalLeftNum_add_canonicalRightNum h hk,
    canonicalLeftDen_add_canonicalRightDen hk] at hsp

/-- Seed carry bit readout assigning `(0, 1) ↦ 0` and `(1, 1) ↦ 1`. -/
def seedCarryBit (p : ℕ × ℕ) : ℕ :=
  if p.1 = 0 then 0 else 1
theorem seedCarryBit_def (p : ℕ × ℕ) :
    seedCarryBit p = if p.1 = 0 then 0 else 1 := by rfl
@[simp, grind =] theorem seedCarryBit_zero_one : seedCarryBit (0, 1) = 0 := by rfl
@[simp, grind =] theorem seedCarryBit_one_one : seedCarryBit (1, 1) = 1 := by rfl

/-- Carry words of the two seeds: $c(0, 1) = (0)$ and $c(1, 1) = (1)$. -/
theorem seed_carryWord_eq : carryWord 0 1 = [0] ∧ carryWord 1 1 = [1] := by
  simp [carryWord_def]

/-- Reading the leaves of `decompTree m k` from left to right via `(0, 1) ↦ 0`, `(1, 1) ↦ 1`
spells `carryWord m k`. -/
theorem carryWord_eq_map_treeLeaves {m k : ℕ} (h : IsReducedParam m k) :
    carryWord m k = (treeLeaves (decompTree m k)).map seedCarryBit := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hk : 2 ≤ k
    · have hadj := canonical_areFareyAdjacent h hk
      have ihL := ih (canonicalLeftDen m k) (canonicalLeftDen_lt m hk)
        (areFareyAdjacent_iff.mp hadj).1
      have ihR := ih (canonicalRightDen m k) (canonicalRightDen_lt h hk)
        (areFareyAdjacent_iff.mp hadj).2.1
      rw [treeLeaves_decompTree_of_two_le h hk, List.map_append, ← ihL, ← ihR,
        ← carryWord_mediant_eq_append hadj,
        canonicalLeftNum_add_canonicalRightNum h hk,
        canonicalLeftDen_add_canonicalRightDen hk]
    · have hk1 : k = 1 := by have := (isReducedParam_iff.mp h).1; omega
      subst hk1
      rw [treeLeaves_decompTree_of_le_one m (by omega)]
      rcases isReducedParam_one_iff.mp h with rfl | rfl
      · simp [seed_carryWord_eq.1]
      · simp [seed_carryWord_eq.2]

/-- Corollary 5.3: for every reduced `(m, k)` and $t \ge 2$,
`decompTree m k` terminates at leaves `(0, 1)` and `(1, 1)` (whose seed prototiles are both the
same unit rhombus of signed area $\sin(2\pi / t)$ and single-edge core `[unitVec 0]`), upward
fan-twist splicing reconstructs `coreEdges t m k`, `lowerEdges t m k`, `lowerPath t m k`,
`upperEdges t m k`, and `upperPath t m k` exactly, and mapping `seedCarryBit` across the leaves
spells `carryWord m k`. -/
theorem generation_from_single_edge {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    (∀ p ∈ treeLeaves (decompTree m k), p = (0, 1) ∨ p = (1, 1)) ∧
      (lowerWord 0 1 = [0, 1] ∧ lowerWord 1 1 = [0, 1]) ∧
      (upperWord 0 1 = [1, 0] ∧ upperWord 1 1 = [1, 0]) ∧
      (coreEdges t 0 1 = [unitVec 0] ∧ coreEdges t 1 1 = [unitVec 0]) ∧
      HEq (prototilePolygon t 0 1) (prototilePolygon t 1 1) ∧
      ((prototilePolygon t 0 1).signedArea stdPlaneOrientation =
          Real.sin (2 * Real.pi / (t : ℝ)) ∧
        (prototilePolygon t 1 1).signedArea stdPlaneOrientation =
          Real.sin (2 * Real.pi / (t : ℝ))) ∧
      reconstructCoreEdges t (decompTree m k) = coreEdges t m k ∧
      reconstructLowerEdges t (decompTree m k) = lowerEdges t m k ∧
      reconstructLowerPath t (decompTree m k) = lowerPath t m k ∧
      carryWord m k = (treeLeaves (decompTree m k)).map seedCarryBit ∧
      reconstructUpperEdges t (decompTree m k) = upperEdges t m k ∧
      reconstructUpperPath t (decompTree m k) = upperPath t m k :=
  ⟨fun _ hp ↦ mem_treeLeaves_decompTree h hp, seed_lowerWord_eq, seed_upperWord_eq,
    seed_coreEdges_eq t, seed_prototilePolygon_heq t, seed_prototilePolygon_signedArea ht,
    reconstructCoreEdges_decompTree h ht, reconstructLowerEdges_decompTree h ht,
    reconstructLowerPath_decompTree h ht, carryWord_eq_map_treeLeaves h,
    reconstructUpperEdges_decompTree h ht, reconstructUpperPath_decompTree h ht⟩

private theorem canonical_eq_of_pair {m₁ k₁ m₂ k₂ : ℕ}
    (hadj : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    canonicalLeftNum (m₁ + m₂) (k₁ + k₂) = m₁ ∧
      canonicalLeftDen (m₁ + m₂) (k₁ + k₂) = k₁ ∧
      canonicalRightNum (m₁ + m₂) (k₁ + k₂) = m₂ ∧
      canonicalRightDen (m₁ + m₂) (k₁ + k₂) = k₂ := by
  have heq := eq_canonical_of_areFareyAdjacent_add hadj rfl rfl
  exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩

/-- Verification of Corollary 5.3 on the running example `(m, k) = (3, 8)`: its decomposition
tree leaves spell the 8-letter carry word `[0, 0, 1, 0, 0, 1, 0, 1]`. -/
theorem decompTree_three_eight_leaves :
    treeLeaves (decompTree 3 8) =
        [(0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (1, 1)] ∧
      carryWord 3 8 = [0, 0, 1, 0, 0, 1, 0, 1] := by
  have h12 : AreFareyAdjacent 0 1 1 1 := by
    rw [areFareyAdjacent_iff_nat, isReducedParam_iff, isReducedParam_iff]; decide
  have h13 : AreFareyAdjacent 0 1 1 2 := by
    rw [areFareyAdjacent_iff_nat, isReducedParam_iff, isReducedParam_iff]; decide
  have h25 : AreFareyAdjacent 1 3 1 2 := by
    rw [areFareyAdjacent_iff_nat, isReducedParam_iff, isReducedParam_iff]; decide
  have h38 : AreFareyAdjacent 1 3 2 5 := runningExample_areFareyAdjacent
  rcases canonical_eq_of_pair h12 with ⟨hm12L, hk12L, hm12R, hk12R⟩
  rcases canonical_eq_of_pair h13 with ⟨hm13L, hk13L, hm13R, hk13R⟩
  rcases canonical_eq_of_pair h25 with ⟨hm25L, hk25L, hm25R, hk25R⟩
  rcases canonical_eq_of_pair h38 with ⟨hm38L, hk38L, hm38R, hk38R⟩
  have hl12 : treeLeaves (decompTree 1 2) = [(0, 1), (1, 1)] := by
    rw [treeLeaves_decompTree_of_two_le (by simp) (by omega),
      hm12L, hk12L, hm12R, hk12R,
      treeLeaves_decompTree_of_le_one 0 (by omega), treeLeaves_decompTree_of_le_one 1 (by omega)]
    rfl
  have hl13 : treeLeaves (decompTree 1 3) = [(0, 1), (0, 1), (1, 1)] := by
    rw [treeLeaves_decompTree_of_two_le (by simp) (by omega),
      hm13L, hk13L, hm13R, hk13R, treeLeaves_decompTree_of_le_one 0 (by omega), hl12]
    rfl
  have hl25 : treeLeaves (decompTree 2 5) = [(0, 1), (0, 1), (1, 1), (0, 1), (1, 1)] := by
    rw [treeLeaves_decompTree_of_two_le (by simpa using h25.mediant_isReducedParam) (by omega),
      hm25L, hk25L, hm25R, hk25R, hl13, hl12]
    rfl
  have hl38 : treeLeaves (decompTree 3 8) =
      [(0, 1), (0, 1), (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (1, 1)] := by
    rw [treeLeaves_decompTree_of_two_le (by simpa using h38.mediant_isReducedParam) (by omega),
      hm38L, hk38L, hm38R, hk38R, hl13, hl25]
    rfl
  refine ⟨hl38, ?_⟩
  rw [carryWord_eq_map_treeLeaves runningExample_isReducedParam_mediant, hl38]
  simp

/-! ### Separation of Generation and Decoration (Theorem 6.1) -/

/-- Theorem 6.1 Part (1): for every reduced `(m, k)` and $t \ge 2$,
`coreEdges t m k` is reconstructed exactly from single unit edges `[unitVec 0]` at the leaves
of `decompTree m k` by iterated fan-twist splicing. -/
theorem separation_core_generation {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    reconstructCoreEdges t (decompTree m k) = coreEdges t m k :=
  reconstructCoreEdges_decompTree h ht

namespace Table1Variant

/-- Attaching `Table1Variant.original.lowerTemplate` decorations to any core edge list is
identical to appending the terminal edge `unitVec (2 * Real.pi / (t : ℝ))`. -/
theorem original_attachDecorations_lower (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    original.lowerTemplate.attachDecorations t (reconstructCoreEdges t tr) =
      reconstructLowerEdges t tr := by
  rw [BoundaryTemplate.attachDecorations_def, lowerTemplate_original, reconstructLowerEdges_def]
  simp [decVec_def]

/-- Path version of `original_attachDecorations_lower`. -/
theorem original_attachDecorations_lowerPath (t : ℕ) (tr : BinaryTree (ℕ × ℕ)) :
    edgePathVertices (original.lowerTemplate.attachDecorations t (reconstructCoreEdges t tr)) =
      reconstructLowerPath t tr := by
  rw [original_attachDecorations_lower, reconstructLowerPath_def]

end Table1Variant

/-- Theorem 6.1: complete separation of generation and decoration
for common $t \ge 2$, combining:
1. Core generation from single unit edges `[unitVec 0]` along `decompTree m k` and decoration
   attachment recovering `tmpl.evalEdges t m k` and `tmpl.evalPath t m k` for every template;
2. Mediant splice lifting and decoration-edge invariance for every closed template pair
   `IsClosedTemplatePair t ℓ u` and for all seven variant rows `v : Table1Variant` of Table 1;
3. Specialization to `Table1Variant.original`, recovering Corollary 5.3
   (`generation_from_single_edge`). -/
theorem separation_of_generation_and_decoration {t : ℕ} (ht : 2 ≤ t) :
    (∀ {m k : ℕ}, IsReducedParam m k →
      reconstructCoreEdges t (decompTree m k) = coreEdges t m k ∧
      ∀ tmpl : BoundaryTemplate,
        tmpl.attachDecorations t (reconstructCoreEdges t (decompTree m k)) =
            tmpl.evalEdges t m k ∧
          edgePathVertices
              (tmpl.attachDecorations t (reconstructCoreEdges t (decompTree m k))) =
            tmpl.evalPath t m k) ∧
    (∀ {m₁ k₁ m₂ k₂ : ℕ}, AreFareyAdjacent m₁ k₁ m₂ k₂ →
      (∀ c : ℕ, dirVec (t * (k₁ + k₂)) (c * (k₁ + k₂)) = decVec t c ∧
        dirVec (t * k₁) (c * k₁) = decVec t c ∧ dirVec (t * k₂) (c * k₂) = decVec t c) ∧
      ∀ {ℓ u : BoundaryTemplate}, IsClosedTemplatePair t ℓ u →
        ℓ.spliceEdges t m₁ k₁ m₂ k₂ = ℓ.evalEdges t (m₁ + m₂) (k₁ + k₂) ∧
        u.spliceEdges t m₁ k₁ m₂ k₂ = u.evalEdges t (m₁ + m₂) (k₁ + k₂) ∧
        ℓ.splicePath t m₁ k₁ m₂ k₂ = ℓ.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
        u.splicePath t m₁ k₁ m₂ k₂ = u.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
        (ℓ.splicePath t m₁ k₁ m₂ k₂).getLast (ℓ.splicePath_ne_nil t m₁ k₁ m₂ k₂) =
          (u.splicePath t m₁ k₁ m₂ k₂).getLast (u.splicePath_ne_nil t m₁ k₁ m₂ k₂) ∧
        (ℓ.evalPath t (m₁ + m₂) (k₁ + k₂)).getLast (ℓ.evalPath_ne_nil t (m₁ + m₂) (k₁ + k₂)) =
          (u.evalPath t (m₁ + m₂) (k₁ + k₂)).getLast (u.evalPath_ne_nil t (m₁ + m₂) (k₁ + k₂))) ∧
    (∀ v : Table1Variant,
      IsClosedTemplatePair t v.lowerTemplate v.upperTemplate ∧
      (∀ {m k : ℕ}, IsReducedParam m k →
        v.lowerTemplate.attachDecorations t (reconstructCoreEdges t (decompTree m k)) =
            v.lowerTemplate.evalEdges t m k ∧
          v.upperTemplate.attachDecorations t (reconstructCoreEdges t (decompTree m k)) =
            v.upperTemplate.evalEdges t m k ∧
          (v.lowerTemplate.evalPath t m k).getLast (v.lowerTemplate.evalPath_ne_nil t m k) =
            (v.upperTemplate.evalPath t m k).getLast (v.upperTemplate.evalPath_ne_nil t m k)) ∧
      (∀ {m₁ k₁ m₂ k₂ : ℕ}, AreFareyAdjacent m₁ k₁ m₂ k₂ →
        v.lowerTemplate.splicePath t m₁ k₁ m₂ k₂ =
            v.lowerTemplate.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
          v.upperTemplate.splicePath t m₁ k₁ m₂ k₂ =
            v.upperTemplate.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
          (v.lowerTemplate.splicePath t m₁ k₁ m₂ k₂).getLast
              (v.lowerTemplate.splicePath_ne_nil t m₁ k₁ m₂ k₂) =
            (v.upperTemplate.splicePath t m₁ k₁ m₂ k₂).getLast
              (v.upperTemplate.splicePath_ne_nil t m₁ k₁ m₂ k₂))) ∧
    ((∀ {m k : ℕ}, IsReducedParam m k →
        Table1Variant.original.lowerTemplate.attachDecorations t
            (reconstructCoreEdges t (decompTree m k)) = lowerEdges t m k ∧
          edgePathVertices (Table1Variant.original.lowerTemplate.attachDecorations t
              (reconstructCoreEdges t (decompTree m k))) = lowerPath t m k ∧
          Table1Variant.original.upperTemplate.attachDecorations t
              (reconstructCoreEdges t (decompTree m k)) = upperEdges t m k ∧
          reconstructLowerEdges t (decompTree m k) = lowerEdges t m k ∧
          reconstructLowerPath t (decompTree m k) = lowerPath t m k) ∧
      (∀ {m₁ k₁ m₂ k₂ : ℕ}, AreFareyAdjacent m₁ k₁ m₂ k₂ →
        Table1Variant.original.lowerTemplate.splicePath t m₁ k₁ m₂ k₂ =
            fanTwistSplicePath t m₁ k₁ m₂ k₂ ∧
          Table1Variant.original.lowerTemplate.splicePath t m₁ k₁ m₂ k₂ =
            lowerPath t (m₁ + m₂) (k₁ + k₂) ∧
          Table1Variant.original.upperTemplate.splicePath t m₁ k₁ m₂ k₂ =
            upperPath t (m₁ + m₂) (k₁ + k₂))) := by
  refine ⟨fun {_ _} h ↦ ⟨separation_core_generation h ht, fun tmpl ↦
    ⟨tmpl.attachDecorations_reconstructCoreEdges h ht,
     tmpl.edgePathVertices_attachDecorations_reconstructCoreEdges h ht⟩⟩, ?_, ?_, ?_⟩
  · intro _ _ _ _ hadj
    refine ⟨fun c ↦ mediant_decVec_invariant t c hadj, fun {ℓ u} hclosed ↦ ?_⟩
    rcases separation_decoration_attachment hadj ht hclosed with ⟨hLp, hUp, hs, he⟩
    exact ⟨ℓ.spliceEdges_eq_evalEdges hadj ht, u.spliceEdges_eq_evalEdges hadj ht,
      hLp, hUp, hs, he⟩
  · intro v
    have hclosed := v.isClosedTemplatePair t
    refine ⟨hclosed, fun {m k} h ↦ ?_, fun {_ _ _ _} hadj ↦ ?_⟩
    · refine ⟨v.lowerTemplate.attachDecorations_reconstructCoreEdges h ht,
        v.upperTemplate.attachDecorations_reconstructCoreEdges h ht, ?_⟩
      exact (evalPath_getLast_eq_iff_isClosedTemplatePair
        (isReducedParam_iff.mp h).1 v.lowerTemplate v.upperTemplate).mpr hclosed
    · rcases v.separation_decoration_attachment hadj ht with ⟨hL, hU, hs, _, _⟩
      exact ⟨hL, hU, hs⟩
  · refine ⟨fun {m k} h ↦ ?_, fun {m₁ k₁ m₂ k₂} hadj ↦ ?_⟩
    · have hk : 1 ≤ k := (isReducedParam_iff.mp h).1
      refine ⟨?_, ?_, ?_, reconstructLowerEdges_decompTree h ht,
        reconstructLowerPath_decompTree h ht⟩
      · rw [Table1Variant.original_attachDecorations_lower, reconstructLowerEdges_decompTree h ht]
      · rw [Table1Variant.original_attachDecorations_lowerPath,
          reconstructLowerPath_decompTree h ht]
      · rw [Table1Variant.original.upperTemplate.attachDecorations_reconstructCoreEdges h ht,
          Table1Variant.original_upperTemplate_evalEdges t hk]
    · have hk : 1 ≤ k₁ + k₂ := (isReducedParam_iff.mp hadj.mediant_isReducedParam).1
      exact ⟨Table1Variant.original_splicePath_eq_fanTwistSplicePath t _ _ _ _ hk,
        Table1Variant.original_lower_splicePath_eq_lowerPath hadj ht,
        Table1Variant.original_upper_splicePath_eq_upperPath hadj ht⟩

end Papers.arxiv_2609_01270
