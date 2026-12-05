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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2610_11426.RotationCases

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# Theorem 1: Logarithmic Upper Bound on the Chromatic Number of the Associahedron

This module assembles the proper coloring of the $(n-1)$-dimensional associahedron graph
(`associahedronColoring`) and proves Theorem 1 of Berendsohn, Cardinal, Iacono, and Kozma
(`arXiv:2610.11426`): for every positive integer $n$, the chromatic number of the
$(n-1)$-dimensional associahedron is at most $6 \log_2 n + 18$ (in fact at most
$6 \lceil \log_2 n + 1 \rceil < 6 \log_2 n + 12$).

It also includes concrete intended-domain witnesses in `associahedronGraph 3` and
`associahedronGraph 6` instantiating Case I, Case X, and Case XVI (including the $|A| = |B| = 0$
leaf boundary).

## Main declarations

* `Papers.arxiv_2610_11426.associahedronColoring`: explicit proper coloring of
  `associahedronGraph n` into `Fin (6 * heavyModulus n)`.
* `Papers.arxiv_2610_11426.associahedronGraph_colorable`: `Colorable` witness with
  $6 \lceil \log_2 n + 1 \rceil$ colors.
* `Papers.arxiv_2610_11426.chromaticNumber_associahedronGraph_le_six_mul_heavyModulus`:
  sharp bound $\chi(A_{n-1}) \le 6 \lceil \log_2 n + 1 \rceil$.
* `Papers.arxiv_2610_11426.chromaticNumber_associahedronGraph_toNat_le_add_twelve`,
  `Papers.arxiv_2610_11426.chromaticNumber_associahedronGraph_toNat_le`,
  `Papers.arxiv_2610_11426.chromaticNumber_associahedronGraph_le`: Theorem 1 in `ℝ` and `ℕ∞`.
* `Papers.arxiv_2610_11426.case_XVI_leaf_witness`, `Papers.arxiv_2610_11426.case_X_witness`,
  `Papers.arxiv_2610_11426.case_I_witness`: concrete non-vacuity edge witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2610_11426

open PaperLib
open scoped BinaryTree

/-! ### Proper coloring of the $(n-1)$-dimensional associahedron -/

/-- Explicit proper coloring of the $(n-1)$-dimensional associahedron `associahedronGraph n`
using $6 \lceil \log_2 n + 1 \rceil$ colors, mapping each $n$-node binary tree $T$ to
$c(T) = 6 c_h(T) + 2 c_\ell(T) + c_p(T)$. -/
noncomputable def associahedronColoring (n : ℕ) (hn : 0 < n) :
    (associahedronGraph n).Coloring (Fin (6 * heavyModulus n)) :=
  SimpleGraph.Coloring.mk
    (fun t => ⟨treeColor n t.1, treeColor_lt hn t.1⟩)
    (fun {t t'} hadj => by
      intro hfin
      have hcol : treeColor n t.1 = treeColor n t'.1 := congrArg Fin.val hfin
      have ht : t.1.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp t.2
      have ht' : t'.1.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp t'.2
      rcases hadj with hstep | hstep
      · exact treeColor_ne_of_rotationStep hn ht hstep hcol
      · exact treeColor_ne_of_rotationStep hn ht' hstep hcol.symm)

/-- The $(n-1)$-dimensional associahedron is $6 \lceil \log_2 n + 1 \rceil$-colorable for every
$n \ge 1$. -/
theorem associahedronGraph_colorable {n : ℕ} (hn : 0 < n) :
    (associahedronGraph n).Colorable (6 * heavyModulus n) :=
  ⟨associahedronColoring n hn⟩

/-- Sharp ceiling bound: $\chi(A_{n-1}) \le 6 \lceil \log_2 n + 1 \rceil$ for all $n \ge 1$. -/
theorem chromaticNumber_associahedronGraph_le_six_mul_heavyModulus {n : ℕ} (hn : 0 < n) :
    (associahedronGraph n).chromaticNumber ≤ (6 * heavyModulus n : ℕ) :=
  (associahedronGraph_colorable hn).chromaticNumber_le

/-- The chromatic number of the $(n-1)$-dimensional associahedron is finite for all $n \ge 1$. -/
theorem chromaticNumber_associahedronGraph_ne_top {n : ℕ} (hn : 0 < n) :
    (associahedronGraph n).chromaticNumber ≠ ⊤ :=
  SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, associahedronGraph_colorable hn⟩

/-! ### Theorem 1 -/

/-- Strengthened real-valued form of Theorem 1: for all $n \ge 1$, the chromatic number of the
$(n-1)$-dimensional associahedron is at most $6 \log_2 n + 12$. -/
theorem chromaticNumber_associahedronGraph_toNat_le_add_twelve {n : ℕ} (hn : 0 < n) :
    ((associahedronGraph n).chromaticNumber.toNat : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) + 12 := by
  have hle_enat : (associahedronGraph n).chromaticNumber ≤ (6 * heavyModulus n : ℕ) :=
    chromaticNumber_associahedronGraph_le_six_mul_heavyModulus hn
  have hle_nat : (associahedronGraph n).chromaticNumber.toNat ≤ 6 * heavyModulus n := by
    have hne := chromaticNumber_associahedronGraph_ne_top hn
    have hcoe : ((associahedronGraph n).chromaticNumber.toNat : ℕ∞) =
        (associahedronGraph n).chromaticNumber := ENat.natCast_toNat hne
    rw [← hcoe] at hle_enat
    exact Nat.cast_le.mp hle_enat
  have hceil : (heavyModulus n : ℝ) < Real.logb 2 (n : ℝ) + 2 := heavyModulus_lt_real hn
  have hle_real : ((associahedronGraph n).chromaticNumber.toNat : ℝ) ≤
      6 * (heavyModulus n : ℝ) := by
    exact_mod_cast hle_nat
  linarith

/-- **Theorem 1** (real-valued form): for every positive integer $n$, the chromatic number of the
$(n-1)$-dimensional associahedron is at most $6 \log_2 n + 18$. -/
theorem chromaticNumber_associahedronGraph_toNat_le {n : ℕ} (hn : 0 < n) :
    ((associahedronGraph n).chromaticNumber.toNat : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) + 18 := by
  linarith [chromaticNumber_associahedronGraph_toNat_le_add_twelve hn]

/-- **Theorem 1** (`ℕ∞` form): for every positive integer $n$, the chromatic number of the
$(n-1)$-dimensional associahedron is at most $\lfloor 6 \log_2 n + 18 \rfloor$. -/
theorem chromaticNumber_associahedronGraph_le {n : ℕ} (hn : 0 < n) :
    (associahedronGraph n).chromaticNumber ≤
      (Nat.floor (6 * Real.logb 2 (n : ℝ) + 18) : ℕ) := by
  have hceil : (heavyModulus n : ℝ) < Real.logb 2 (n : ℝ) + 2 := heavyModulus_lt_real hn
  have hfloor : 6 * heavyModulus n ≤ Nat.floor (6 * Real.logb 2 (n : ℝ) + 18) := by
    apply Nat.le_floor
    push_cast
    linarith
  exact (chromaticNumber_associahedronGraph_le_six_mul_heavyModulus hn).trans
    (Nat.cast_le.mpr hfloor)

/-! ### Intended-domain non-vacuity and concrete case witnesses -/

/-- Concrete Case XVI edge witness in `associahedronGraph 3` (the pentagon, $C_3 = 5$ vertices)
realizing the $|A| = |B| = 0, |C| = 1$ leaf boundary: the two trees are adjacent and receive
distinct colors. -/
theorem case_XVI_leaf_witness :
    let t₁ : BinaryTree.treesOfNumNodesEq 3 :=
      ⟨.nil △ (.nil △ (.nil △ .nil)), by simp [BinaryTree.numNodes]⟩
    let t₂ : BinaryTree.treesOfNumNodesEq 3 :=
      ⟨(.nil △ .nil) △ (.nil △ .nil), by simp [BinaryTree.numNodes]⟩
    (associahedronGraph 3).Adj t₁ t₂ ∧
      associahedronColoring 3 (by decide) t₁ ≠ associahedronColoring 3 (by decide) t₂ := by
  intro t₁ t₂
  have hadj : (associahedronGraph 3).Adj t₁ t₂ :=
    Or.inl (BinaryTree.RotationStep.root .nil .nil (.nil △ .nil))
  exact ⟨hadj, (associahedronColoring 3 (by decide)).valid hadj⟩

/-- Concrete Case X edge witness in `associahedronGraph 3` ($|A| = 0, |B| = 1, |C| = 0$):
the two trees are adjacent, have the same left color, and differ in path color. -/
theorem case_X_witness :
    let t₁ : BinaryTree.treesOfNumNodesEq 3 :=
      ⟨.nil △ ((.nil △ .nil) △ .nil), by simp [BinaryTree.numNodes]⟩
    let t₂ : BinaryTree.treesOfNumNodesEq 3 :=
      ⟨(.nil △ (.nil △ .nil)) △ .nil, by simp [BinaryTree.numNodes]⟩
    (associahedronGraph 3).Adj t₁ t₂ ∧
      leftColor t₁.1 = leftColor t₂.1 ∧
      pathColor t₁.1 ≠ pathColor t₂.1 := by
  intro t₁ t₂
  refine ⟨Or.inl (BinaryTree.RotationStep.root .nil (.nil △ .nil) .nil), ?_, ?_⟩
  · simp [t₁, t₂, leftColor_eq_mod, BinaryTree.numNodes]
  · simp [t₁, t₂, pathColor_eq_mod, BinaryTree.numNodes]

/-- Concrete Case I edge witness in `associahedronGraph 6` ($|A| = 3, |B| = 1, |C| = 0$):
the two trees are adjacent and receive distinct colors. -/
theorem case_I_witness :
    let A : BinaryTree Unit := (.nil △ .nil) △ (.nil △ .nil)
    let B : BinaryTree Unit := .nil △ .nil
    let t₁ : BinaryTree.treesOfNumNodesEq 6 :=
      ⟨A △ (B △ .nil), by simp [A, B, BinaryTree.numNodes]⟩
    let t₂ : BinaryTree.treesOfNumNodesEq 6 :=
      ⟨(A △ B) △ .nil, by simp [A, B, BinaryTree.numNodes]⟩
    (associahedronGraph 6).Adj t₁ t₂ ∧
      associahedronColoring 6 (by decide) t₁ ≠ associahedronColoring 6 (by decide) t₂ := by
  intro A B t₁ t₂
  have hadj : (associahedronGraph 6).Adj t₁ t₂ :=
    Or.inl (BinaryTree.RotationStep.root A B .nil)
  exact ⟨hadj, (associahedronColoring 6 (by decide)).valid hadj⟩

end Papers.arxiv_2610_11426
