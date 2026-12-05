/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for cubic Schrödinger equation molecule reduction",
   arXiv:2603.23298, https://arxiv.org/abs/2603.23298. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# Combinatorial and Analytical Foundations for Deng–Hani Molecule Reduction

Foundational definitions and APIs for *Kruskal-style algorithm for cubic Schrödinger equation
molecule reduction* (`arXiv:2603.23298`), covering Sections 1, 2, and 3.1–3.2 inside
`namespace Papers.arxiv_2603_23298`:
* **Section 1 (`WaveKinetic`)**: `WaveKinetic.torusDualLattice`, `WaveKinetic.twistedNormSq`,
  `WaveKinetic.resonantManifold`, `WaveKinetic.collisionIntegrand`.
* **Section 2 (`TernaryTree`, `SignedTernaryTree`, `TreeCouple`, `WaveKinetic`)**:
  `TernaryTree`, `TernaryTree.allNodes`, `TernaryTree.branchNodes`, `TernaryTree.leafNodes`,
  `TernaryTree.childSignFactor`, `TernaryTree.nodeSign`, `SignedTernaryTree`, `CoupleLeaf`,
  `coupleLeafSign`, `TreeCouple`, `CoupleAtom`, `TreeCouple.IsRegular`, `TreeCouple.IsIrregular`,
  `SignedTernaryTree.IsDecoration`, `TreeCouple.IsDecoration`, `WaveKinetic.resonanceModulus`,
  `WaveKinetic.treeTimeDomain`, `WaveKinetic.coupleTimeDomain`, `WaveKinetic.treeOscIntegral`,
  `WaveKinetic.coupleOscIntegral`.
* **Section 2 (`Graph`, `Molecule`)**: `Graph.Orientation.inEdgeSet`,
  `Graph.Orientation.outEdgeSet`, `Graph.IsMolecule`, `Molecule`,
  `Molecule.ncard_inEdgeSet_add_outEdgeSet_eq_degree`, `Molecule.degree_le_four`,
  `Molecule.IsBase`, `Molecule.HasNoTripleBond`, `Molecule.eulerChar`, `Molecule.IsTypeIChain`,
  `Molecule.IsTypeIIChain`, `CoupleBond`, `TreeCouple.moleculeGraph`,
  `TreeCouple.moleculeOrient`, `TreeCouple.molecule`, `Molecule.signedIncidence`,
  `AdmissibleBounds`, `Molecule.admissibleDecorations`, `Molecule.admissibleDecorationsExt`.
* **Sections 3.1–3.2 (`StepKind`, `Graph`, `Molecule`, `ReductionStep`, `ReductionTrace`)**:
  `StepKind`, `StepKind.deltaGamma`, `StepKind.deltaKappa`, `StepKind.IsNormalStepDelta`,
  `StepKind.IsGoodStepDelta`, `Graph.isolateVerts`, `Graph.addDirectedBond`,
  `Graph.Orientation.addDirectedBond`, `ReductionStep`, `Molecule.removedBonds`,
  `Molecule.addedBonds`, `ReductionTrace`.

## Source correspondence

Corresponds to `Algorithme_kruskal_NLS.tex` (lines 836–2151):
* Section 1: `WaveKinetic.torusDualLattice`, `WaveKinetic.twistedNormSq`,
  `WaveKinetic.resonantManifold`, `WaveKinetic.collisionIntegrand`.
* Definition `\label{def_tree_couple}`: `TernaryTree`, `SignedTernaryTree`, `CoupleLeaf`,
  `TreeCouple`, `CoupleAtom`, `TreeCouple.IsRegular`, `TreeCouple.IsIrregular`.
* Definition `\label{decoration}` & lines 1306–1350: `SignedTernaryTree.IsDecoration`,
  `TreeCouple.IsDecoration`, `WaveKinetic.resonanceModulus`, `WaveKinetic.treeTimeDomain`,
  `WaveKinetic.coupleTimeDomain`, `WaveKinetic.treeOscIntegral`, `WaveKinetic.coupleOscIntegral`.
* Definition `\label{Molecule}`: `Graph.IsMolecule`, `Molecule`, `Molecule.IsBase`,
  `Molecule.HasNoTripleBond`, `Molecule.eulerChar`, `Molecule.IsTypeIChain`,
  `Molecule.IsTypeIIChain`.
* Definition `\label{molecule2}`: `CoupleBond`, `TreeCouple.moleculeGraph`,
  `TreeCouple.moleculeOrient`, `TreeCouple.molecule`.
* Definition 2.5: `Molecule.signedIncidence`, `AdmissibleBounds`, `Molecule.admissibleDecorations`,
  `Molecule.admissibleDecorationsExt`.
* Section 3.1–3.2 & Table `\label{long_table}`: `StepKind`, `StepKind.deltaGamma`,
  `StepKind.deltaKappa`, `StepKind.IsNormalStepDelta`, `StepKind.IsGoodStepDelta`,
  `Graph.isolateVerts`, `Graph.addDirectedBond`, `ReductionStep`, `Molecule.removedBonds`,
  `Molecule.addedBonds`, `ReductionTrace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23298
open Set MeasureTheory
open scoped BigOperators Graph Sym2

namespace WaveKinetic
/-- The dual lattice `ℤ_L^d = (L⁻¹ ℤ)^d` embedded in `EuclideanSpace ℝ (Fin d)`. -/
def torusDualLattice (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {k | ∀ j : Fin d, ∃ m : ℤ, k.ofLp j = (m : ℝ) / L}
theorem torusDualLattice_def (d : ℕ) (L : ℝ) :
    torusDualLattice d L = {k | ∀ j : Fin d, ∃ m : ℤ, k.ofLp j = (m : ℝ) / L} := (rfl)
@[simp, grind =] theorem mem_torusDualLattice_iff (d : ℕ) (L : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    k ∈ torusDualLattice d L ↔ ∀ j : Fin d, ∃ m : ℤ, k.ofLp j = (m : ℝ) / L := Iff.rfl
/-- The `β`-twisted squared norm `|k|_β² = ∑ j, β j * (k j)²` on `EuclideanSpace ℝ (Fin d)`. -/
def twistedNormSq {d : ℕ} (β : Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, β j * (k.ofLp j) ^ 2
theorem twistedNormSq_def {d : ℕ} (β : Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    twistedNormSq β k = ∑ j : Fin d, β j * (k.ofLp j) ^ 2 := (rfl)
@[simp, grind =] theorem twistedNormSq_zero {d : ℕ} (β : Fin d → ℝ) :
    twistedNormSq β (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [twistedNormSq_def]
@[simp, grind =] theorem twistedNormSq_neg {d : ℕ} (β : Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    twistedNormSq β (-k) = twistedNormSq β k := by simp [twistedNormSq_def]
/-- The 4-wave resonant manifold `Γ(k)` associated with wavevector `k` and dispersion `β`. -/
def resonantManifold {d : ℕ} (β : Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 - p.2.1 + p.2.2 - k = 0 ∧
    twistedNormSq β p.1 - twistedNormSq β p.2.1 + twistedNormSq β p.2.2 - twistedNormSq β k = 0}
theorem resonantManifold_def {d : ℕ} (β : Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    resonantManifold β k = {p | p.1 - p.2.1 + p.2.2 - k = 0 ∧
      twistedNormSq β p.1 - twistedNormSq β p.2.1 +
        twistedNormSq β p.2.2 - twistedNormSq β k = 0} := (rfl)
@[simp, grind =] theorem mem_resonantManifold_iff {d : ℕ} (β : Fin d → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    (k₁, k₂, k₃) ∈ resonantManifold β k ↔ k₁ - k₂ + k₃ - k = 0 ∧
      twistedNormSq β k₁ - twistedNormSq β k₂ + twistedNormSq β k₃ - twistedNormSq β k = 0 :=
  Iff.rfl
/-- The cubic wave-kinetic collision integrand on `(k, k₁, k₂, k₃)`. -/
def collisionIntegrand {d : ℕ} (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ₁ k₁ * φ₂ k₂ * φ₃ k₃ - φ₁ k * φ₂ k₂ * φ₃ k₃ + φ₁ k₁ * φ₂ k * φ₃ k₃ - φ₁ k₁ * φ₂ k₂ * φ₃ k
theorem collisionIntegrand_def {d : ℕ} (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ = φ₁ k₁ * φ₂ k₂ * φ₃ k₃ - φ₁ k * φ₂ k₂ * φ₃ k₃ +
      φ₁ k₁ * φ₂ k * φ₃ k₃ - φ₁ k₁ * φ₂ k₂ * φ₃ k := (rfl)
@[simp, grind =] theorem collisionIntegrand_diag {d : ℕ} (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : collisionIntegrand φ₁ φ₂ φ₃ k k k k = 0 := by
  simp [collisionIntegrand_def]
end WaveKinetic

/-! ### Section 2: Ternary Trees, Signed Ternary Trees, and Couples -/

/-- A rooted planar ternary tree whose internal nodes have three ordered children. -/
inductive TernaryTree : Type
  | leaf
  | branch (left mid right : TernaryTree)
  deriving DecidableEq, Repr

namespace TernaryTree
/-- The finite set of all node addresses (`List (Fin 3)` paths from root `[]`) in `T`. -/
def allNodes : TernaryTree → Finset (List (Fin 3))
  | .leaf => {[]}
  | .branch l m r => insert []
      ((l.allNodes.image (0 :: ·)) ∪ (m.allNodes.image (1 :: ·)) ∪ (r.allNodes.image (2 :: ·)))
/-- The finite set `𝒩(𝒯)` of internal (branching) node addresses in `T`. -/
def branchNodes : TernaryTree → Finset (List (Fin 3))
  | .leaf => ∅
  | .branch l m r => insert []
      ((l.branchNodes.image (0 :: ·)) ∪ (m.branchNodes.image (1 :: ·)) ∪
        (r.branchNodes.image (2 :: ·)))
/-- The finite set `ℒ(𝒯)` of leaf addresses in `T`. -/
def leafNodes : TernaryTree → Finset (List (Fin 3))
  | .leaf => {[]}
  | .branch l m r =>
      (l.leafNodes.image (0 :: ·)) ∪ (m.leafNodes.image (1 :: ·)) ∪ (r.leafNodes.image (2 :: ·))
/-- Select the direct child subtree of `T` corresponding to `i : Fin 3`. -/
def childSubtree : TernaryTree → Fin 3 → TernaryTree
  | .leaf, _ => .leaf
  | .branch l m r, i => match i with | 0 => l | 1 => m | 2 => r

@[simp] theorem allNodes_branch (l m r : TernaryTree) :
    (TernaryTree.branch l m r).allNodes = insert []
      ((l.allNodes.image (0 :: ·)) ∪ (m.allNodes.image (1 :: ·)) ∪
        (r.allNodes.image (2 :: ·))) := (rfl)
@[simp] theorem branchNodes_branch (l m r : TernaryTree) :
    (TernaryTree.branch l m r).branchNodes = insert []
      ((l.branchNodes.image (0 :: ·)) ∪ (m.branchNodes.image (1 :: ·)) ∪
        (r.branchNodes.image (2 :: ·))) := (rfl)
@[simp] theorem leafNodes_branch (l m r : TernaryTree) :
    (TernaryTree.branch l m r).leafNodes =
      (l.leafNodes.image (0 :: ·)) ∪ (m.leafNodes.image (1 :: ·)) ∪
        (r.leafNodes.image (2 :: ·)) := (rfl)
theorem childSubtree_branch (l m r : TernaryTree) (i : Fin 3) :
    (TernaryTree.branch l m r).childSubtree i = match i with | 0 => l | 1 => m | 2 => r := (rfl)

@[simp, grind =] theorem allNodes_leaf : TernaryTree.leaf.allNodes = {[]} := (rfl)
@[simp, grind =] theorem branchNodes_leaf : TernaryTree.leaf.branchNodes = ∅ := (rfl)
@[simp, grind =] theorem leafNodes_leaf : TernaryTree.leaf.leafNodes = {[]} := (rfl)
@[simp] theorem nil_mem_allNodes (T : TernaryTree) : [] ∈ T.allNodes := by
  cases T <;> simp [allNodes]
@[simp, grind =] theorem nil_mem_branchNodes_iff (T : TernaryTree) :
    [] ∈ T.branchNodes ↔ ∃ l m r, T = .branch l m r := by cases T <;> simp [branchNodes]
@[simp, grind =] theorem nil_mem_leafNodes_iff (T : TernaryTree) :
    [] ∈ T.leafNodes ↔ T = .leaf := by cases T <;> simp [leafNodes]
@[simp, grind =] theorem cons_mem_allNodes_iff (T : TernaryTree) (i : Fin 3) (p : List (Fin 3)) :
    i :: p ∈ T.allNodes ↔ ∃ l m r, T = .branch l m r ∧ p ∈ (T.childSubtree i).allNodes := by
  cases T with
  | leaf => simp [allNodes]
  | branch l m r => fin_cases i <;> simp [allNodes, childSubtree]
@[simp, grind =] theorem cons_mem_branchNodes_iff (T : TernaryTree) (i : Fin 3)
    (p : List (Fin 3)) :
    i :: p ∈ T.branchNodes ↔
      ∃ l m r, T = .branch l m r ∧ p ∈ (T.childSubtree i).branchNodes := by
  cases T with
  | leaf => simp [branchNodes]
  | branch l m r => fin_cases i <;> simp [branchNodes, childSubtree]
@[simp, grind =] theorem cons_mem_leafNodes_iff (T : TernaryTree) (i : Fin 3) (p : List (Fin 3)) :
    i :: p ∈ T.leafNodes ↔ ∃ l m r, T = .branch l m r ∧ p ∈ (T.childSubtree i).leafNodes := by
  cases T with
  | leaf => simp [leafNodes]
  | branch l m r => fin_cases i <;> simp [leafNodes, childSubtree]

/-- Branching nodes and leaf nodes of a ternary tree are disjoint. -/
theorem disjoint_branchNodes_leafNodes (T : TernaryTree) : Disjoint T.branchNodes T.leafNodes := by
  induction T with
  | leaf => simp
  | branch l m r ihl ihm ihr =>
    rw [Finset.disjoint_left]; intro p hpB hpL; cases p with
    | nil => simp at hpL
    | cons i q =>
      rw [cons_mem_branchNodes_iff] at hpB; rw [cons_mem_leafNodes_iff] at hpL
      rcases hpB with ⟨_, _, _, _, hqB⟩; rcases hpL with ⟨_, _, _, _, hqL⟩
      fin_cases i
      · exact Finset.disjoint_left.mp ihl hqB hqL
      · exact Finset.disjoint_left.mp ihm hqB hqL
      · exact Finset.disjoint_left.mp ihr hqB hqL

/-- Every node of `T` is either a branching node or a leaf. -/
@[simp, grind =] theorem branchNodes_union_leafNodes (T : TernaryTree) :
    T.branchNodes ∪ T.leafNodes = T.allNodes := by
  induction T with
  | leaf => simp
  | branch l m r ihl ihm ihr =>
    ext p; cases p with
    | nil => simp
    | cons i q =>
      fin_cases i
      · simpa [childSubtree] using Finset.ext_iff.mp ihl q
      · simpa [childSubtree] using Finset.ext_iff.mp ihm q
      · simpa [childSubtree] using Finset.ext_iff.mp ihr q

/-- A child address `p ++ [i]` belongs to `T` if and only if `p` is a branching node of `T`. -/
@[simp, grind =] theorem append_singleton_mem_allNodes_iff (T : TernaryTree) (p : List (Fin 3))
    (i : Fin 3) : p ++ [i] ∈ T.allNodes ↔ p ∈ T.branchNodes := by
  induction T generalizing p with
  | leaf => cases p <;> simp
  | branch l m r ihl ihm ihr =>
    cases p with
    | nil => fin_cases i <;> simp
    | cons j q =>
      fin_cases j
      · simpa [childSubtree] using ihl q
      · simpa [childSubtree] using ihm q
      · simpa [childSubtree] using ihr q
/-- Every non-root node address in `T` has its parent in `T.branchNodes`. -/
theorem dropLast_mem_branchNodes_of_ne_nil {T : TernaryTree} {p : List (Fin 3)}
    (hp : p ∈ T.allNodes) (hne : p ≠ []) : p.dropLast ∈ T.branchNodes := by
  have heq : p.dropLast ++ [p.getLast hne] = p := List.dropLast_append_getLast hne
  rw [← append_singleton_mem_allNodes_iff T p.dropLast (p.getLast hne), heq]; exact hp
private theorem card_image_cons (s : Finset (List (Fin 3))) (i : Fin 3) :
    (s.image (i :: ·)).card = s.card :=
  Finset.card_image_of_injective s fun _ _ h ↦ (List.cons.inj h).2
private theorem disjoint_image_cons_of_ne (s t : Finset (List (Fin 3))) {i j : Fin 3}
    (hij : i ≠ j) : Disjoint (s.image (i :: ·)) (t.image (j :: ·)) := by
  rw [Finset.disjoint_left]; intro p hp hq
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, h⟩ := Finset.mem_image.mp hq
  exact hij ((List.cons.inj h).1).symm
/-- A ternary tree with `n` internal nodes has `2 * n + 1` leaves. -/
theorem card_leafNodes (T : TernaryTree) : T.leafNodes.card = 2 * T.branchNodes.card + 1 := by
  induction T with
  | leaf => simp
  | branch l m r ihl ihm ihr =>
    have hB01 := disjoint_image_cons_of_ne l.branchNodes m.branchNodes
      (show (0 : Fin 3) ≠ 1 by decide)
    have hB02 := disjoint_image_cons_of_ne l.branchNodes r.branchNodes
      (show (0 : Fin 3) ≠ 2 by decide)
    have hB12 := disjoint_image_cons_of_ne m.branchNodes r.branchNodes
      (show (1 : Fin 3) ≠ 2 by decide)
    have hB012 : Disjoint ((l.branchNodes.image (0 :: ·)) ∪ (m.branchNodes.image (1 :: ·)))
        (r.branchNodes.image (2 :: ·)) := Finset.disjoint_union_left.mpr ⟨hB02, hB12⟩
    have hnilB : [] ∉ ((l.branchNodes.image (0 :: ·)) ∪ (m.branchNodes.image (1 :: ·))) ∪
        (r.branchNodes.image (2 :: ·)) := by simp
    have hcardB : (TernaryTree.branch l m r).branchNodes.card =
        l.branchNodes.card + m.branchNodes.card + r.branchNodes.card + 1 := by
      simp only [branchNodes]
      rw [Finset.card_insert_of_notMem hnilB, Finset.card_union_of_disjoint hB012,
        Finset.card_union_of_disjoint hB01, card_image_cons, card_image_cons, card_image_cons]
    have hL01 := disjoint_image_cons_of_ne l.leafNodes m.leafNodes
      (show (0 : Fin 3) ≠ 1 by decide)
    have hL02 := disjoint_image_cons_of_ne l.leafNodes r.leafNodes
      (show (0 : Fin 3) ≠ 2 by decide)
    have hL12 := disjoint_image_cons_of_ne m.leafNodes r.leafNodes
      (show (1 : Fin 3) ≠ 2 by decide)
    have hL012 := Finset.disjoint_union_left.mpr ⟨hL02, hL12⟩
    have hcardL : (TernaryTree.branch l m r).leafNodes.card =
        l.leafNodes.card + m.leafNodes.card + r.leafNodes.card := by
      simp only [leafNodes]
      rw [Finset.card_union_of_disjoint hL012, Finset.card_union_of_disjoint hL01,
        card_image_cons, card_image_cons, card_image_cons]
    omega

/-- Sign factor `(1, -1, 1)` for left, middle, and right children of a signed ternary node. -/
def childSignFactor : Fin 3 → ℤˣ | 0 => 1 | 1 => -1 | 2 => 1
theorem childSignFactor_def (i : Fin 3) :
    childSignFactor i = match i with | 0 => 1 | 1 => -1 | 2 => 1 := (rfl)
@[simp, grind =] theorem childSignFactor_zero : childSignFactor 0 = 1 := (rfl)
@[simp, grind =] theorem childSignFactor_one : childSignFactor 1 = -1 := (rfl)
@[simp, grind =] theorem childSignFactor_two : childSignFactor 2 = 1 := (rfl)
/-- Sign of node at address `p` starting from root sign `σ₀ : ℤˣ`. -/
def nodeSign (σ₀ : ℤˣ) : List (Fin 3) → ℤˣ
  | [] => σ₀ | i :: p => nodeSign (σ₀ * childSignFactor i) p
theorem nodeSign_def (σ₀ : ℤˣ) (p : List (Fin 3)) :
    nodeSign σ₀ p = match p with | [] => σ₀ | i :: q => nodeSign (σ₀ * childSignFactor i) q := by
  cases p <;> rfl
@[simp, grind =] theorem nodeSign_nil (σ₀ : ℤˣ) : nodeSign σ₀ [] = σ₀ := (rfl)
@[simp, grind =] theorem nodeSign_cons (σ₀ : ℤˣ) (i : Fin 3) (p : List (Fin 3)) :
    nodeSign σ₀ (i :: p) = nodeSign (σ₀ * childSignFactor i) p := (rfl)
/-- Appending child index `i` multiplies the node sign by `childSignFactor i` (`+1, -1, +1`). -/
@[simp, grind =] theorem nodeSign_append_singleton (σ₀ : ℤˣ) (p : List (Fin 3)) (i : Fin 3) :
    nodeSign σ₀ (p ++ [i]) = nodeSign σ₀ p * childSignFactor i := by
  induction p generalizing σ₀ with | nil => simp | cons j q ih => simp [ih]

/-- Replace leaf `target` of `T` by a new branching node `.branch .leaf .leaf .leaf`. -/
def expandLeaf (T : TernaryTree) (target : List (Fin 3)) : TernaryTree :=
  match T, target with
  | .leaf, [] => .branch .leaf .leaf .leaf
  | .branch l m r, 0 :: p => .branch (expandLeaf l p) m r
  | .branch l m r, 1 :: p => .branch l (expandLeaf m p) r
  | .branch l m r, 2 :: p => .branch l m (expandLeaf r p)
  | T', _ => T'
theorem expandLeaf_branch_zero (l m r : TernaryTree) (p : List (Fin 3)) :
    expandLeaf (.branch l m r) (0 :: p) = .branch (expandLeaf l p) m r := (rfl)
theorem expandLeaf_branch_one (l m r : TernaryTree) (p : List (Fin 3)) :
    expandLeaf (.branch l m r) (1 :: p) = .branch l (expandLeaf m p) r := (rfl)
theorem expandLeaf_branch_two (l m r : TernaryTree) (p : List (Fin 3)) :
    expandLeaf (.branch l m r) (2 :: p) = .branch l m (expandLeaf r p) := (rfl)
@[simp, grind =] theorem expandLeaf_leaf_nil :
    expandLeaf .leaf [] = .branch .leaf .leaf .leaf := (rfl)
end TernaryTree

/-- A signed ternary tree `(𝒯, σ₀)` with root sign `σ₀ : ℤˣ`. -/
@[ext] structure SignedTernaryTree where
  /-- The underlying planar ternary tree. -/
  tree : TernaryTree
  /-- The sign at the root node. -/
  rootSign : ℤˣ
  deriving DecidableEq, Repr

namespace SignedTernaryTree
/-- The root address `[]` of a signed ternary tree. -/
def rootAddr (_T : SignedTernaryTree) : List (Fin 3) := []
theorem rootAddr_def (T : SignedTernaryTree) : T.rootAddr = [] := (rfl)
@[simp, grind =] theorem rootAddr_eq_nil (T : SignedTernaryTree) : T.rootAddr = [] := (rfl)
/-- The sign of node `p` in `T`. -/
def sign (T : SignedTernaryTree) (p : List (Fin 3)) : ℤˣ := TernaryTree.nodeSign T.rootSign p
theorem sign_def (T : SignedTernaryTree) (p : List (Fin 3)) :
    T.sign p = TernaryTree.nodeSign T.rootSign p := (rfl)
@[simp, grind =] theorem sign_nil (T : SignedTernaryTree) : T.sign [] = T.rootSign := (rfl)
@[simp, grind =] theorem sign_append_singleton (T : SignedTernaryTree) (p : List (Fin 3))
    (i : Fin 3) : T.sign (p ++ [i]) = T.sign p * TernaryTree.childSignFactor i :=
  TernaryTree.nodeSign_append_singleton T.rootSign p i
end SignedTernaryTree

/-- The disjoint union `ℒ(𝒯⁺) ⊔ ℒ(𝒯⁻)` of leaves of a pair of ternary trees. -/
abbrev CoupleLeaf (Tpos Tneg : TernaryTree) : Type := ↥Tpos.leafNodes ⊕ ↥Tneg.leafNodes
/-- Address of a leaf in a couple. -/
def coupleLeafAddr {Tpos Tneg : TernaryTree} : CoupleLeaf Tpos Tneg → List (Fin 3)
  | .inl l => l.1 | .inr l => l.1
theorem coupleLeafAddr_def {Tpos Tneg : TernaryTree} (l : CoupleLeaf Tpos Tneg) :
    coupleLeafAddr l = match l with | .inl x => x.1 | .inr x => x.1 := by cases l <;> rfl
@[simp, grind =] theorem coupleLeafAddr_inl {Tpos Tneg : TernaryTree} (l : ↥Tpos.leafNodes) :
    coupleLeafAddr (.inl l : CoupleLeaf Tpos Tneg) = l.1 := (rfl)
@[simp, grind =] theorem coupleLeafAddr_inr {Tpos Tneg : TernaryTree} (l : ↥Tneg.leafNodes) :
    coupleLeafAddr (.inr l : CoupleLeaf Tpos Tneg) = l.1 := (rfl)

/-- Sign of a leaf in a couple whose positive tree has root `+1` and negative tree has root `-1`. -/
def coupleLeafSign {Tpos Tneg : TernaryTree} : CoupleLeaf Tpos Tneg → ℤˣ
  | .inl l => TernaryTree.nodeSign 1 l.1 | .inr l => TernaryTree.nodeSign (-1) l.1
theorem coupleLeafSign_def {Tpos Tneg : TernaryTree} (l : CoupleLeaf Tpos Tneg) :
    coupleLeafSign l = match l with
      | .inl x => TernaryTree.nodeSign 1 x.1
      | .inr x => TernaryTree.nodeSign (-1) x.1 := by cases l <;> rfl
@[simp, grind =] theorem coupleLeafSign_inl {Tpos Tneg : TernaryTree} (l : ↥Tpos.leafNodes) :
    coupleLeafSign (.inl l : CoupleLeaf Tpos Tneg) = TernaryTree.nodeSign 1 l.1 := (rfl)
@[simp, grind =] theorem coupleLeafSign_inr {Tpos Tneg : TernaryTree} (l : ↥Tneg.leafNodes) :
    coupleLeafSign (.inr l : CoupleLeaf Tpos Tneg) = TernaryTree.nodeSign (-1) l.1 := (rfl)

/-- A tree couple `(𝒯⁺, 𝒯⁻, 𝒫)` pairing opposite-sign leaves of `𝒯⁺` (root `+`) and `𝒯⁻`
(root `-`). -/
@[ext] structure TreeCouple where
  /-- The positive-root ternary tree `𝒯⁺`. -/
  posTree : TernaryTree
  /-- The negative-root ternary tree `𝒯⁻`. -/
  negTree : TernaryTree
  /-- Fixed-point-free opposite-sign leaf involution encoding the pairing `𝒫`. -/
  pair : CoupleLeaf posTree negTree → CoupleLeaf posTree negTree
  /-- The pairing map is an involution. -/
  pair_involutive : Function.Involutive pair
  /-- Paired leaves have opposite signs. -/
  sign_pair : ∀ l, coupleLeafSign (pair l) = -coupleLeafSign l

namespace TreeCouple
/-- The unordered pairing set `𝒫 = {{l, pair l}}` of a tree couple. -/
def pairSet (Q : TreeCouple) : Set (Sym2 (CoupleLeaf Q.posTree Q.negTree)) :=
  {s(l, Q.pair l) | l : CoupleLeaf Q.posTree Q.negTree}
theorem pairSet_def (Q : TreeCouple) :
    Q.pairSet = {s(l, Q.pair l) | l : CoupleLeaf Q.posTree Q.negTree} := (rfl)
@[simp, grind =] theorem mem_pairSet_iff (Q : TreeCouple)
    (p : Sym2 (CoupleLeaf Q.posTree Q.negTree)) :
    p ∈ Q.pairSet ↔ ∃ l, s(l, Q.pair l) = p := Iff.rfl
@[simp, grind =] theorem pair_pair (Q : TreeCouple) (l : CoupleLeaf Q.posTree Q.negTree) :
    Q.pair (Q.pair l) = l := Q.pair_involutive l
/-- Every paired leaf is distinct from its partner because their signs are opposite in `ℤˣ`. -/
theorem pair_ne (Q : TreeCouple) (l : CoupleLeaf Q.posTree Q.negTree) : Q.pair l ≠ l := by
  intro h; have hs := Q.sign_pair l; rw [h] at hs
  rcases Int.units_eq_one_or (coupleLeafSign l) with h1 | h1 <;> rw [h1] at hs <;> simp at hs
end TreeCouple

/-- The type of internal branching nodes (atoms) `𝒩(𝒯⁺) ⊔ 𝒩(𝒯⁻)` of a tree couple `Q`. -/
abbrev CoupleAtom (Q : TreeCouple) : Type := ↥Q.posTree.branchNodes ⊕ ↥Q.negTree.branchNodes
/-- Address of an atom in `𝒯⁺` or `𝒯⁻`. -/
def coupleAtomAddr {Q : TreeCouple} : CoupleAtom Q → List (Fin 3) | .inl a => a.1 | .inr a => a.1
theorem coupleAtomAddr_def {Q : TreeCouple} (a : CoupleAtom Q) :
    coupleAtomAddr a = match a with | .inl x => x.1 | .inr x => x.1 := by cases a <;> rfl
@[simp, grind =] theorem coupleAtomAddr_inl {Q : TreeCouple} (a : ↥Q.posTree.branchNodes) :
    coupleAtomAddr (.inl a : CoupleAtom Q) = a.1 := (rfl)
@[simp, grind =] theorem coupleAtomAddr_inr {Q : TreeCouple} (a : ↥Q.negTree.branchNodes) :
    coupleAtomAddr (.inr a : CoupleAtom Q) = a.1 := (rfl)
/-- Sign of an atom in `Q`. -/
def coupleAtomSign {Q : TreeCouple} : CoupleAtom Q → ℤˣ
  | .inl a => TernaryTree.nodeSign 1 a.1 | .inr a => TernaryTree.nodeSign (-1) a.1
theorem coupleAtomSign_def {Q : TreeCouple} (a : CoupleAtom Q) :
    coupleAtomSign a = match a with
      | .inl x => TernaryTree.nodeSign 1 x.1
      | .inr x => TernaryTree.nodeSign (-1) x.1 := by cases a <;> rfl
@[simp, grind =] theorem coupleAtomSign_inl {Q : TreeCouple} (a : ↥Q.posTree.branchNodes) :
    coupleAtomSign (.inl a : CoupleAtom Q) = TernaryTree.nodeSign 1 a.1 := (rfl)
@[simp, grind =] theorem coupleAtomSign_inr {Q : TreeCouple} (a : ↥Q.negTree.branchNodes) :
    coupleAtomSign (.inr a : CoupleAtom Q) = TernaryTree.nodeSign (-1) a.1 := (rfl)

namespace TreeCouple
/-- A couple is nontrivial if it contains at least one branching node (atom). -/
def IsNontrivial (Q : TreeCouple) : Prop := Nonempty (CoupleAtom Q)
theorem isNontrivial_def (Q : TreeCouple) : Q.IsNontrivial ↔ Nonempty (CoupleAtom Q) := Iff.rfl
/-- Address lift embedding leaves of `T` into leaves of `T.expandLeaf target`. -/
def liftExpandedAddr (target : List (Fin 3)) (k : Fin 3) (q : List (Fin 3)) : List (Fin 3) :=
  if q = target then target ++ [k] else q
theorem liftExpandedAddr_def (target : List (Fin 3)) (k : Fin 3) (q : List (Fin 3)) :
    liftExpandedAddr target k q = if q = target then target ++ [k] else q := (rfl)

/-- `(1, 1)`-mini-tree insertion replacing leaf `l₀` by `.branch .leaf .leaf .leaf`. -/
def IsMiniOneInsert (Q Q' : TreeCouple) : Prop :=
  ∃ (l₀ : CoupleLeaf Q.posTree Q.negTree) (i₀ j₀ k₀ : Fin 3),
    ({i₀, j₀, k₀} : Finset (Fin 3)) = Finset.univ ∧
    TernaryTree.childSignFactor i₀ = -TernaryTree.childSignFactor j₀ ∧
    TernaryTree.childSignFactor k₀ = 1 ∧
    let expPos (u : List (Fin 3)) := match l₀ with
      | .inl x => liftExpandedAddr x.1 k₀ u | .inr _ => u
    let expNeg (u : List (Fin 3)) := match l₀ with
      | .inl _ => u | .inr x => liftExpandedAddr x.1 k₀ u
    Q'.posTree = (match l₀ with
      | .inl x => TernaryTree.expandLeaf Q.posTree x.1 | .inr _ => Q.posTree) ∧
    Q'.negTree = (match l₀ with
      | .inl _ => Q.negTree | .inr x => TernaryTree.expandLeaf Q.negTree x.1) ∧
    (∀ l' : CoupleLeaf Q'.posTree Q'.negTree,
      (match l₀, l' with
       | .inl x, .inl a => a.1 = x.1 ++ [i₀] → ∃ b, Q'.pair l' = .inl b ∧ b.1 = x.1 ++ [j₀]
       | .inr x, .inr a => a.1 = x.1 ++ [i₀] → ∃ b, Q'.pair l' = .inr b ∧ b.1 = x.1 ++ [j₀]
       | _, _ => True) ∧
      (∀ z : CoupleLeaf Q.posTree Q.negTree,
        (z matches .inl _ ↔ l' matches .inl _) →
        coupleLeafAddr l' = (match z with | .inl u => expPos u.1 | .inr u => expNeg u.1) →
        (Q.pair z matches .inl _ ↔ Q'.pair l' matches .inl _) ∧
        coupleLeafAddr (Q'.pair l') =
          (match Q.pair z with | .inl u => expPos u.1 | .inr u => expNeg u.1)))

/-- `(3, 3)`-mini-tree insertion replacing paired leaves `l₀, Q.pair l₀` by two
`.branch .leaf .leaf .leaf` subtrees whose 6 new leaves are paired via `σ : Fin 3 ≃ Fin 3`. -/
def IsMiniThreeInsert (Q Q' : TreeCouple) : Prop :=
  ∃ (l₀ : CoupleLeaf Q.posTree Q.negTree) (σ : Fin 3 ≃ Fin 3),
    (∀ k : Fin 3, coupleLeafSign l₀ * TernaryTree.childSignFactor k =
        -(coupleLeafSign (Q.pair l₀) * TernaryTree.childSignFactor (σ k))) ∧
    let expTree (onPos : Bool) (T : TernaryTree) :=
      let T1 := match l₀ with
        | .inl x => if onPos then TernaryTree.expandLeaf T x.1 else T
        | .inr x => if onPos then T else TernaryTree.expandLeaf T x.1
      match Q.pair l₀ with
      | .inl y => if onPos then TernaryTree.expandLeaf T1 y.1 else T1
      | .inr y => if onPos then T1 else TernaryTree.expandLeaf T1 y.1
    Q'.posTree = expTree true Q.posTree ∧ Q'.negTree = expTree false Q.negTree ∧
    (∀ k : Fin 3, ∀ l' : CoupleLeaf Q'.posTree Q'.negTree,
      (l₀ matches .inl _ ↔ l' matches .inl _) → coupleLeafAddr l' = coupleLeafAddr l₀ ++ [k] →
      (Q.pair l₀ matches .inl _ ↔ Q'.pair l' matches .inl _) ∧
      coupleLeafAddr (Q'.pair l') = coupleLeafAddr (Q.pair l₀) ++ [σ k]) ∧
    (∀ z : CoupleLeaf Q.posTree Q.negTree, z ≠ l₀ → z ≠ Q.pair l₀ →
      ∀ l' : CoupleLeaf Q'.posTree Q'.negTree,
        (z matches .inl _ ↔ l' matches .inl _) → coupleLeafAddr l' = coupleLeafAddr z →
        (Q.pair z matches .inl _ ↔ Q'.pair l' matches .inl _) ∧
        coupleLeafAddr (Q'.pair l') = coupleLeafAddr (Q.pair z))

/-- Regular tree couples (`Definition \ref{def_tree_couple}`): generated inductively from the
trivial couple by `(1, 1)`-mini-tree insertions and `(3, 3)`-mini-tree insertions. -/
inductive IsRegular : TreeCouple → Prop
  | trivial (Q : TreeCouple) : Q.posTree = .leaf → Q.negTree = .leaf → IsRegular Q
  | miniOne {Q Q' : TreeCouple} : IsRegular Q → IsMiniOneInsert Q Q' → IsRegular Q'
  | miniThree {Q Q' : TreeCouple} : IsRegular Q → IsMiniThreeInsert Q Q' → IsRegular Q'

/-- A tree couple is irregular if it is not regular. -/
def IsIrregular (Q : TreeCouple) : Prop := ¬ Q.IsRegular
theorem isIrregular_def (Q : TreeCouple) : Q.IsIrregular ↔ ¬ Q.IsRegular := Iff.rfl
@[simp, grind =] theorem isIrregular_iff (Q : TreeCouple) : Q.IsIrregular ↔ ¬ Q.IsRegular := Iff.rfl
end TreeCouple

/-! ### Section 2: Decorations and Oscillatory Integrals -/

namespace SignedTernaryTree
/-- A decoration of a signed ternary tree `T` at dimension `d` and scale `L`. -/
def IsDecoration {d : ℕ} (L : ℝ) (T : SignedTernaryTree)
    (k : List (Fin 3) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ p ∈ T.tree.allNodes, k p ∈ WaveKinetic.torusDualLattice d L) ∧
  (∀ p ∈ T.tree.branchNodes, (T.sign p : ℤ) • k p =
    (T.sign (p ++ [0]) : ℤ) • k (p ++ [0]) +
    (T.sign (p ++ [1]) : ℤ) • k (p ++ [1]) + (T.sign (p ++ [2]) : ℤ) • k (p ++ [2]))
theorem isDecoration_def {d : ℕ} (L : ℝ) (T : SignedTernaryTree)
    (k : List (Fin 3) → EuclideanSpace ℝ (Fin d)) :
    T.IsDecoration L k ↔ (∀ p ∈ T.tree.allNodes, k p ∈ WaveKinetic.torusDualLattice d L) ∧
      (∀ p ∈ T.tree.branchNodes, (T.sign p : ℤ) • k p =
        (T.sign (p ++ [0]) : ℤ) • k (p ++ [0]) +
        (T.sign (p ++ [1]) : ℤ) • k (p ++ [1]) +
        (T.sign (p ++ [2]) : ℤ) • k (p ++ [2])) := Iff.rfl
end SignedTernaryTree

namespace TreeCouple
/-- A decoration `(kPos, kNeg)` of a tree couple `Q`. -/
def IsDecoration {d : ℕ} (L : ℝ) (Q : TreeCouple)
    (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ({ tree := Q.posTree, rootSign := 1 } : SignedTernaryTree).IsDecoration L kPos ∧
  ({ tree := Q.negTree, rootSign := -1 } : SignedTernaryTree).IsDecoration L kNeg ∧
  ∀ l : CoupleLeaf Q.posTree Q.negTree,
    let val := fun x : CoupleLeaf Q.posTree Q.negTree ↦ match x with
      | .inl a => kPos a.1 | .inr a => kNeg a.1
    val l = val (Q.pair l)
theorem isDecoration_def {d : ℕ} (L : ℝ) (Q : TreeCouple)
    (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) :
    Q.IsDecoration L kPos kNeg ↔
      ({ tree := Q.posTree, rootSign := 1 } : SignedTernaryTree).IsDecoration L kPos ∧
      ({ tree := Q.negTree, rootSign := -1 } : SignedTernaryTree).IsDecoration L kNeg ∧
      ∀ l : CoupleLeaf Q.posTree Q.negTree,
        let val := fun x : CoupleLeaf Q.posTree Q.negTree ↦ match x with
          | .inl a => kPos a.1 | .inr a => kNeg a.1
        val l = val (Q.pair l) := Iff.rfl
end TreeCouple

namespace WaveKinetic
/-- The resonance modulus `Ωₙ = |k_{n₁}|_β² - |k_{n₂}|_β² + |k_{n₃}|_β² - |kₙ|_β²`. -/
def resonanceModulus {d : ℕ} (β : Fin d → ℝ) (k : List (Fin 3) → EuclideanSpace ℝ (Fin d))
    (p : List (Fin 3)) : ℝ :=
  twistedNormSq β (k (p ++ [0])) - twistedNormSq β (k (p ++ [1])) +
    twistedNormSq β (k (p ++ [2])) - twistedNormSq β (k p)
theorem resonanceModulus_def {d : ℕ} (β : Fin d → ℝ)
    (k : List (Fin 3) → EuclideanSpace ℝ (Fin d)) (p : List (Fin 3)) :
    resonanceModulus β k p = twistedNormSq β (k (p ++ [0])) - twistedNormSq β (k (p ++ [1])) +
      twistedNormSq β (k (p ++ [2])) - twistedNormSq β (k p) := (rfl)

/-- The time-simplex integration domain `𝒟(𝒩(𝒯), t)` for a tree `T` up to horizon `t`. -/
def treeTimeDomain (T : TernaryTree) (t : ℝ) : Set (↥T.branchNodes → ℝ) :=
  {τ | (∀ p : ↥T.branchNodes, 0 < τ p ∧ τ p < t) ∧
    ∀ (p q : ↥T.branchNodes) (i : Fin 3), q.1 = p.1 ++ [i] → τ q < τ p}
theorem treeTimeDomain_def (T : TernaryTree) (t : ℝ) :
    treeTimeDomain T t = {τ | (∀ p : ↥T.branchNodes, 0 < τ p ∧ τ p < t) ∧
      ∀ (p q : ↥T.branchNodes) (i : Fin 3), q.1 = p.1 ++ [i] → τ q < τ p} := (rfl)

/-- The time-simplex integration domain `ℰ(𝒩(𝒯⁺) ⊔ 𝒩(𝒯⁻), t⁺, t⁻)` for a couple `Q`. -/
def coupleTimeDomain (Q : TreeCouple) (tPos tNeg : ℝ) : Set (CoupleAtom Q → ℝ) :=
  {τ | (∀ a : CoupleAtom Q, 0 < τ a) ∧ (∀ a : ↥Q.posTree.branchNodes, τ (.inl a) < tPos) ∧
    (∀ a : ↥Q.negTree.branchNodes, τ (.inr a) < tNeg) ∧
    (∀ (p q : ↥Q.posTree.branchNodes) (i : Fin 3), q.1 = p.1 ++ [i] → τ (.inl q) < τ (.inl p)) ∧
    (∀ (p q : ↥Q.negTree.branchNodes) (i : Fin 3), q.1 = p.1 ++ [i] → τ (.inr q) < τ (.inr p))}
theorem coupleTimeDomain_def (Q : TreeCouple) (tPos tNeg : ℝ) :
    coupleTimeDomain Q tPos tNeg =
      {τ | (∀ a : CoupleAtom Q, 0 < τ a) ∧ (∀ a : ↥Q.posTree.branchNodes, τ (.inl a) < tPos) ∧
        (∀ a : ↥Q.negTree.branchNodes, τ (.inr a) < tNeg) ∧
        (∀ (p q : ↥Q.posTree.branchNodes) (i : Fin 3),
          q.1 = p.1 ++ [i] → τ (.inl q) < τ (.inl p)) ∧
        (∀ (p q : ↥Q.negTree.branchNodes) (i : Fin 3),
          q.1 = p.1 ++ [i] → τ (.inr q) < τ (.inr p))} := (rfl)

/-- The tree oscillatory integral `𝒜_𝒯(t, α)` over `treeTimeDomain T.tree t`. -/
noncomputable def treeOscIntegral (T : SignedTernaryTree) (t : ℝ)
    (α : ↥T.tree.branchNodes → ℝ) : ℂ :=
  ∫ τ in treeTimeDomain T.tree t,
    ∏ p : ↥T.tree.branchNodes,
      Complex.exp (Complex.I * Real.pi * (T.sign p.1 : ℤ) * (α p) * (τ p))
theorem treeOscIntegral_def (T : SignedTernaryTree) (t : ℝ) (α : ↥T.tree.branchNodes → ℝ) :
    treeOscIntegral T t α = ∫ τ in treeTimeDomain T.tree t,
      ∏ p : ↥T.tree.branchNodes,
        Complex.exp (Complex.I * Real.pi * (T.sign p.1 : ℤ) * (α p) * (τ p)) := (rfl)

/-- The couple oscillatory integral `ℬ_𝒬(t⁺, t⁻, α)` over `coupleTimeDomain Q tPos tNeg`. -/
noncomputable def coupleOscIntegral (Q : TreeCouple) (tPos tNeg : ℝ)
    (α : CoupleAtom Q → ℝ) : ℂ :=
  ∫ τ in coupleTimeDomain Q tPos tNeg,
    ∏ a : CoupleAtom Q, Complex.exp (Complex.I * Real.pi * (coupleAtomSign a : ℤ) * (α a) * (τ a))
theorem coupleOscIntegral_def (Q : TreeCouple) (tPos tNeg : ℝ) (α : CoupleAtom Q → ℝ) :
    coupleOscIntegral Q tPos tNeg α = ∫ τ in coupleTimeDomain Q tPos tNeg,
      ∏ a : CoupleAtom Q,
        Complex.exp (Complex.I * Real.pi * (coupleAtomSign a : ℤ) * (α a) * (τ a)) := (rfl)
end WaveKinetic

/-! ### Section 2: Molecules, Chains, Couple-to-Molecule, and Admissible Decorations -/

/-- The set of actual edges whose chosen head is `v`. -/
def inEdgeSet {α β : Type*} {G : Graph α β} (o : G.Orientation) (v : α) : Set E(G) :=
  {e : E(G) | (o.head e : α) = v}
/-- The set of actual edges whose chosen tail is `v`. -/
def outEdgeSet {α β : Type*} {G : Graph α β} (o : G.Orientation) (v : α) : Set E(G) :=
  {e : E(G) | (o.tail e : α) = v}
theorem inEdgeSet_def {α β : Type*} {G : Graph α β} (o : G.Orientation) (v : α) :
    inEdgeSet o v = {e : E(G) | (o.head e : α) = v} := (rfl)
theorem outEdgeSet_def {α β : Type*} {G : Graph α β} (o : G.Orientation) (v : α) :
    outEdgeSet o v = {e : E(G) | (o.tail e : α) = v} := (rfl)
@[simp, grind =] theorem mem_inEdgeSet_iff {α β : Type*} {G : Graph α β}
    (o : G.Orientation) (v : α) (e : E(G)) : e ∈ inEdgeSet o v ↔ (o.head e : α) = v := Iff.rfl
@[simp, grind =] theorem mem_outEdgeSet_iff {α β : Type*} {G : Graph α β}
    (o : G.Orientation) (v : α) (e : E(G)) : e ∈ outEdgeSet o v ↔ (o.tail e : α) = v := Iff.rfl

/-- A directed multigraph `(G, o)` is a molecule (`Definition \ref{Molecule}`). -/
def IsMolecule {α β : Type*} (G : Graph α β) (o : G.Orientation) : Prop :=
  V(G).Finite ∧ E(G).Finite ∧ (∀ v ∈ V(G), (inEdgeSet o v).ncard ≤ 2) ∧
  (∀ v ∈ V(G), (outEdgeSet o v).ncard ≤ 2) ∧
  ∀ C : G.ConnectedComponent, ¬ ∀ v ∈ V(C.1), G.degree v = 4
theorem isMolecule_def {α β : Type*} (G : Graph α β) (o : G.Orientation) :
    IsMolecule G o ↔ V(G).Finite ∧ E(G).Finite ∧
      (∀ v ∈ V(G), (inEdgeSet o v).ncard ≤ 2) ∧ (∀ v ∈ V(G), (outEdgeSet o v).ncard ≤ 2) ∧
      ∀ C : G.ConnectedComponent, ¬ ∀ v ∈ V(C.1), G.degree v = 4 := Iff.rfl

/-- A molecule (`Definition \ref{Molecule}`): a finite oriented multigraph `(graph, orient)`. -/
@[ext] structure Molecule (α β : Type*) where
  /-- The underlying multigraph whose vertices are atoms and whose edges are bonds. -/
  graph : Graph α β
  /-- The chosen orientation of every bond. -/
  orient : graph.Orientation
  /-- Proof that `(graph, orient)` satisfies the molecule axioms. -/
  is_molecule : IsMolecule graph orient

namespace Molecule
variable {α β : Type*} (M : Molecule α β)
theorem vertexSet_finite : V(M.graph).Finite := M.is_molecule.1
theorem edgeSet_finite : E(M.graph).Finite := M.is_molecule.2.1
theorem inEdgeSet_ncard_le (v : α) (hv : v ∈ V(M.graph)) :
    (inEdgeSet M.orient v).ncard ≤ 2 := M.is_molecule.2.2.1 v hv
theorem outEdgeSet_ncard_le (v : α) (hv : v ∈ V(M.graph)) :
    (outEdgeSet M.orient v).ncard ≤ 2 := M.is_molecule.2.2.2.1 v hv
theorem not_all_degree_four (C : M.graph.ConnectedComponent) :
    ¬ ∀ v ∈ V(C.1), M.graph.degree v = 4 := M.is_molecule.2.2.2.2 C

/-- At every atom `v ∈ V(M.graph)`, incoming plus outgoing bond count equals `M.graph.degree v`. -/
theorem ncard_inEdgeSet_add_outEdgeSet_eq_degree {v : α} (hv : v ∈ V(M.graph)) :
    (inEdgeSet M.orient v).ncard + (outEdgeSet M.orient v).ncard = M.graph.degree v := by
  classical
  have hfinE : Finite E(M.graph) := M.edgeSet_finite.to_subtype
  let _ : Fintype E(M.graph) := Fintype.ofFinite E(M.graph)
  have hin : (inEdgeSet M.orient v).ncard = M.orient.indegree ⟨v, hv⟩ := by
    rw [M.orient.indegree_def, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_; ext e; simp [mem_inEdgeSet_iff, Subtype.ext_iff]
  have hout : (outEdgeSet M.orient v).ncard = M.orient.outdegree ⟨v, hv⟩ := by
    rw [M.orient.outdegree_def, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_
    ext e; simp [mem_outEdgeSet_iff, Subtype.ext_iff]
  rw [hin, hout]; exact M.orient.indegree_add_outdegree_eq_degree ⟨v, hv⟩

/-- Every atom of a molecule has degree at most `4`. -/
theorem degree_le_four (v : α) : M.graph.degree v ≤ 4 := by
  by_cases hv : v ∈ V(M.graph)
  · have hsum := M.ncard_inEdgeSet_add_outEdgeSet_eq_degree hv
    have hin := M.inEdgeSet_ncard_le v hv; have hout := M.outEdgeSet_ncard_le v hv; omega
  · rw [M.graph.degree_eq_zero_of_notMem hv]; omega

/-- A molecule is a base molecule if it is nonempty and satisfies `|E| = 2|V| - 1`. -/
def IsBase (M : Molecule α β) : Prop :=
  V(M.graph).Nonempty ∧ E(M.graph).ncard = 2 * V(M.graph).ncard - 1
theorem isBase_def (M : Molecule α β) :
    M.IsBase ↔ V(M.graph).Nonempty ∧ E(M.graph).ncard = 2 * V(M.graph).ncard - 1 := Iff.rfl
/-- A molecule has no triple bonds if every pair of distinct atoms is joined by at most 2 bonds. -/
def HasNoTripleBond (M : Molecule α β) : Prop := ∀ u w, u ≠ w → M.graph.edgeMultiplicity u w ≤ 2
theorem hasNoTripleBond_def (M : Molecule α β) :
    M.HasNoTripleBond ↔ ∀ u w, u ≠ w → M.graph.edgeMultiplicity u w ≤ 2 := Iff.rfl
/-- The Euler characteristic (cyclomatic number / independent cycle count) `χ(M)` of a molecule. -/
noncomputable def eulerChar (M : Molecule α β) : ℕ := M.graph.cyclomaticNumber
theorem eulerChar_def (M : Molecule α β) : M.eulerChar = M.graph.cyclomaticNumber := (rfl)

/-- A Type I molecular chain (`Figure 3`). -/
def IsTypeIChain (M : Molecule α β) (vs : List α) : Prop :=
  2 ≤ vs.length ∧ vs.Nodup ∧ (∀ v ∈ vs, v ∈ V(M.graph)) ∧
  ∀ i : Fin (vs.length - 1), let u := vs[i.1]; let w := vs[i.1 + 1]
    M.graph.edgeMultiplicity u w = 2 ∧
    (∃ e₁ ∈ outEdgeSet M.orient u, e₁ ∈ inEdgeSet M.orient w) ∧
    (∃ e₂ ∈ outEdgeSet M.orient w, e₂ ∈ inEdgeSet M.orient u)
theorem isTypeIChain_def (M : Molecule α β) (vs : List α) :
    M.IsTypeIChain vs ↔ 2 ≤ vs.length ∧ vs.Nodup ∧ (∀ v ∈ vs, v ∈ V(M.graph)) ∧
      ∀ i : Fin (vs.length - 1), let u := vs[i.1]; let w := vs[i.1 + 1]
        M.graph.edgeMultiplicity u w = 2 ∧
        (∃ e₁ ∈ outEdgeSet M.orient u, e₁ ∈ inEdgeSet M.orient w) ∧
        (∃ e₂ ∈ outEdgeSet M.orient w, e₂ ∈ inEdgeSet M.orient u) := Iff.rfl

/-- A Type II molecular chain (`Figure 4`). -/
def IsTypeIIChain (M : Molecule α β) (ps : List (α × α)) : Prop :=
  2 ≤ ps.length ∧ (ps.flatMap fun p ↦ [p.1, p.2]).Nodup ∧
  (∀ p ∈ ps, p.1 ∈ V(M.graph) ∧ p.2 ∈ V(M.graph) ∧ M.graph.edgeMultiplicity p.1 p.2 = 2) ∧
  ∀ i : Fin (ps.length - 1),
    let t₁ := ps[i.1].1; let b₁ := ps[i.1].2; let t₂ := ps[i.1 + 1].1; let b₂ := ps[i.1 + 1].2
    M.graph.edgeMultiplicity t₁ t₂ = 1 ∧ M.graph.edgeMultiplicity b₁ b₂ = 1 ∧
    ((∃ e₁ ∈ outEdgeSet M.orient t₁, e₁ ∈ inEdgeSet M.orient t₂) ∧
      (∃ e₂ ∈ outEdgeSet M.orient b₂, e₂ ∈ inEdgeSet M.orient b₁) ∨
     (∃ e₁ ∈ outEdgeSet M.orient t₂, e₁ ∈ inEdgeSet M.orient t₁) ∧
      (∃ e₂ ∈ outEdgeSet M.orient b₁, e₂ ∈ inEdgeSet M.orient b₂))
theorem isTypeIIChain_def (M : Molecule α β) (ps : List (α × α)) :
    M.IsTypeIIChain ps ↔ 2 ≤ ps.length ∧ (ps.flatMap fun p ↦ [p.1, p.2]).Nodup ∧
      (∀ p ∈ ps, p.1 ∈ V(M.graph) ∧ p.2 ∈ V(M.graph) ∧ M.graph.edgeMultiplicity p.1 p.2 = 2) ∧
      ∀ i : Fin (ps.length - 1),
        let t₁ := ps[i.1].1; let b₁ := ps[i.1].2; let t₂ := ps[i.1 + 1].1; let b₂ := ps[i.1 + 1].2
        M.graph.edgeMultiplicity t₁ t₂ = 1 ∧ M.graph.edgeMultiplicity b₁ b₂ = 1 ∧
        ((∃ e₁ ∈ outEdgeSet M.orient t₁, e₁ ∈ inEdgeSet M.orient t₂) ∧
          (∃ e₂ ∈ outEdgeSet M.orient b₂, e₂ ∈ inEdgeSet M.orient b₁) ∨
         (∃ e₁ ∈ outEdgeSet M.orient t₂, e₁ ∈ inEdgeSet M.orient t₁) ∧
          (∃ e₂ ∈ outEdgeSet M.orient b₁, e₂ ∈ inEdgeSet M.orient b₂)) := Iff.rfl
end Molecule

/-- Parent atom of a non-root atom `a : CoupleAtom Q` in its ternary tree. -/
def coupleAtomParent {Q : TreeCouple} (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []) :
    CoupleAtom Q := match a with
  | .inl x => .inl ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
      (Q.posTree.branchNodes_union_leafNodes ▸ Finset.mem_union_left _ x.2) ha⟩
  | .inr x => .inr ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
      (Q.negTree.branchNodes_union_leafNodes ▸ Finset.mem_union_left _ x.2) ha⟩

/-- Parent atom of a non-root leaf `l : CoupleLeaf Q.posTree Q.negTree`. -/
def coupleLeafParentAtom {Q : TreeCouple} (l : CoupleLeaf Q.posTree Q.negTree)
    (hl : coupleLeafAddr l ≠ []) : CoupleAtom Q := match l with
  | .inl x => .inl ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
      (Q.posTree.branchNodes_union_leafNodes ▸ Finset.mem_union_right _ x.2) hl⟩
  | .inr x => .inr ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
      (Q.negTree.branchNodes_union_leafNodes ▸ Finset.mem_union_right _ x.2) hl⟩

/-- The bond type of the molecule associated with `Q` (`Definition \ref{molecule2}`). -/
abbrev CoupleBond (Q : TreeCouple) : Type :=
  {a : CoupleAtom Q // coupleAtomAddr a ≠ []} ⊕
  {l : CoupleLeaf Q.posTree Q.negTree //
    coupleLeafSign l = -1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []}

namespace TreeCouple
/-- Tail atom of a bond in the molecule associated with `Q` (`Definition \ref{molecule2}`). -/
def bondTail (Q : TreeCouple) : CoupleBond Q → CoupleAtom Q
  | .inl ⟨a, ha⟩ => if coupleAtomSign a = 1 then a else coupleAtomParent a ha
  | .inr ⟨l, h⟩ => coupleLeafParentAtom l h.2.1
/-- Head atom of a bond in the molecule associated with `Q` (`Definition \ref{molecule2}`). -/
def bondHead (Q : TreeCouple) : CoupleBond Q → CoupleAtom Q
  | .inl ⟨a, ha⟩ => if coupleAtomSign a = 1 then coupleAtomParent a ha else a
  | .inr ⟨l, h⟩ => coupleLeafParentAtom (Q.pair l) h.2.2
theorem bondTail_def (Q : TreeCouple) (b : CoupleBond Q) :
    Q.bondTail b = match b with
      | .inl ⟨a, ha⟩ => if coupleAtomSign a = 1 then a else coupleAtomParent a ha
      | .inr ⟨l, h⟩ => coupleLeafParentAtom l h.2.1 := by cases b <;> rfl
theorem bondHead_def (Q : TreeCouple) (b : CoupleBond Q) :
    Q.bondHead b = match b with
      | .inl ⟨a, ha⟩ => if coupleAtomSign a = 1 then coupleAtomParent a ha else a
      | .inr ⟨l, h⟩ => coupleLeafParentAtom (Q.pair l) h.2.2 := by cases b <;> rfl

/-- The multigraph underlying the molecule associated with a tree couple `Q`. -/
def moleculeGraph (Q : TreeCouple) : Graph (CoupleAtom Q) (CoupleBond Q) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink b u v :=
    (u = Q.bondTail b ∧ v = Q.bondHead b) ∨ (u = Q.bondHead b ∧ v = Q.bondTail b)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink b :=
    ⟨fun _ ↦ ⟨Q.bondTail b, Q.bondHead b, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp, grind =]
theorem vertexSet_moleculeGraph (Q : TreeCouple) : V(Q.moleculeGraph) = Set.univ := (rfl)
@[simp, grind =]
theorem edgeSet_moleculeGraph (Q : TreeCouple) : E(Q.moleculeGraph) = Set.univ := (rfl)
@[simp, grind =] theorem isLink_moleculeGraph_iff (Q : TreeCouple) (b : CoupleBond Q)
    (u v : CoupleAtom Q) : Q.moleculeGraph.IsLink b u v ↔
      (u = Q.bondTail b ∧ v = Q.bondHead b) ∨ (u = Q.bondHead b ∧ v = Q.bondTail b) := Iff.rfl

/-- Canonical orientation of `Q.moleculeGraph` following the `(PC)` and `(LP)` rules. -/
def moleculeOrient (Q : TreeCouple) : Q.moleculeGraph.Orientation where
  tail e := ⟨Q.bondTail e.1, mem_univ _⟩
  head e := ⟨Q.bondHead e.1, mem_univ _⟩
  isLink _ := Or.inl ⟨rfl, rfl⟩
@[simp, grind =] theorem moleculeOrient_tail (Q : TreeCouple) (e : E(Q.moleculeGraph)) :
    (Q.moleculeOrient.tail e : CoupleAtom Q) = Q.bondTail e.1 := (rfl)
@[simp, grind =] theorem moleculeOrient_head (Q : TreeCouple) (e : E(Q.moleculeGraph)) :
    (Q.moleculeOrient.head e : CoupleAtom Q) = Q.bondHead e.1 := (rfl)

private theorem coupleAtomParent_addr {Q : TreeCouple} {a : CoupleAtom Q}
    (ha : coupleAtomAddr a ≠ []) :
    coupleAtomAddr (coupleAtomParent a ha) = (coupleAtomAddr a).dropLast := by cases a <;> rfl

private theorem dropLast_nodeSign_eq (σ₀ : ℤˣ) {p : List (Fin 3)} (hp : p ≠ []) :
    p = p.dropLast ++ [p.getLast hp] ∧
      TernaryTree.nodeSign σ₀ p =
        TernaryTree.nodeSign σ₀ p.dropLast * TernaryTree.childSignFactor (p.getLast hp) := by
  refine ⟨(List.dropLast_append_getLast hp).symm, ?_⟩
  conv_lhs => rw [← List.dropLast_append_getLast hp]
  exact TernaryTree.nodeSign_append_singleton σ₀ p.dropLast (p.getLast hp)

private theorem coupleAtomParent_child {Q : TreeCouple} {a : CoupleAtom Q}
    (ha : coupleAtomAddr a ≠ []) {v : CoupleAtom Q} (hv : coupleAtomParent a ha = v) :
    coupleAtomAddr a = coupleAtomAddr v ++ [(coupleAtomAddr a).getLast ha] ∧ v.isLeft = a.isLeft ∧
      coupleAtomSign a =
        coupleAtomSign v * TernaryTree.childSignFactor ((coupleAtomAddr a).getLast ha) := by
  cases a with
  | inl x =>
    have hv' : Sum.inl ⟨x.1.dropLast, _⟩ = v := hv; subst hv'
    exact ⟨(dropLast_nodeSign_eq 1 ha).1, rfl, (dropLast_nodeSign_eq 1 ha).2⟩
  | inr x =>
    have hv' : Sum.inr ⟨x.1.dropLast, _⟩ = v := hv; subst hv'
    exact ⟨(dropLast_nodeSign_eq (-1) ha).1, rfl, (dropLast_nodeSign_eq (-1) ha).2⟩

private theorem coupleLeafParentAtom_child {Q : TreeCouple}
    {l : CoupleLeaf Q.posTree Q.negTree} (hl : coupleLeafAddr l ≠ [])
    {v : CoupleAtom Q} (hv : coupleLeafParentAtom l hl = v) :
    coupleLeafAddr l = coupleAtomAddr v ++ [(coupleLeafAddr l).getLast hl] ∧ v.isLeft = l.isLeft ∧
      coupleLeafSign l =
        coupleAtomSign v * TernaryTree.childSignFactor ((coupleLeafAddr l).getLast hl) := by
  cases l with
  | inl x =>
    have hv' : Sum.inl ⟨x.1.dropLast, _⟩ = v := hv; subst hv'
    exact ⟨(dropLast_nodeSign_eq 1 hl).1, rfl, (dropLast_nodeSign_eq 1 hl).2⟩
  | inr x =>
    have hv' : Sum.inr ⟨x.1.dropLast, _⟩ = v := hv; subst hv'
    exact ⟨(dropLast_nodeSign_eq (-1) hl).1, rfl, (dropLast_nodeSign_eq (-1) hl).2⟩

private theorem coupleAtom_or_leaf_disjoint {Q : TreeCouple} {a : CoupleAtom Q}
    {l : CoupleLeaf Q.posTree Q.negTree} (hside : a.isLeft = l.isLeft) :
    coupleAtomAddr a ≠ coupleLeafAddr l := by
  intro heq
  cases a with
  | inl x =>
    cases l with
    | inl y =>
      have heq' : (x : List (Fin 3)) = (y : List (Fin 3)) := heq
      exact Finset.disjoint_left.mp Q.posTree.disjoint_branchNodes_leafNodes x.2 (heq' ▸ y.2)
    | inr _ => simp at hside
  | inr x =>
    cases l with
    | inl _ => simp at hside
    | inr y =>
      have heq' : (x : List (Fin 3)) = (y : List (Fin 3)) := heq
      exact Finset.disjoint_left.mp Q.negTree.disjoint_branchNodes_leafNodes x.2 (heq' ▸ y.2)

private theorem coupleAtom_eq_of_side_addr {Q : TreeCouple} {a b : CoupleAtom Q}
    (hside : a.isLeft = b.isLeft) (haddr : coupleAtomAddr a = coupleAtomAddr b) : a = b := by
  cases a with
  | inl x =>
    cases b with | inl y => exact congrArg Sum.inl (Subtype.ext haddr) | inr _ => simp at hside
  | inr x =>
    cases b with | inl _ => simp at hside | inr y => exact congrArg Sum.inr (Subtype.ext haddr)

private theorem coupleLeaf_eq_of_side_addr {Q : TreeCouple}
    {l₁ l₂ : CoupleLeaf Q.posTree Q.negTree} (hside : l₁.isLeft = l₂.isLeft)
    (haddr : coupleLeafAddr l₁ = coupleLeafAddr l₂) : l₁ = l₂ := by
  cases l₁ with
  | inl x =>
    cases l₂ with | inl y => exact congrArg Sum.inl (Subtype.ext haddr) | inr _ => simp at hside
  | inr x =>
    cases l₂ with | inl _ => simp at hside | inr y => exact congrArg Sum.inr (Subtype.ext haddr)

private def slotOfBondIn (Q : TreeCouple) (v : CoupleAtom Q) (b : CoupleBond Q) : Option (Fin 3) :=
  match b with
  | .inl ⟨a, ha⟩ => if a = v then none else some ((coupleAtomAddr a).getLast ha)
  | .inr ⟨l, h⟩ => some ((coupleLeafAddr (Q.pair l)).getLast h.2.2)

private def slotOfBondOut (Q : TreeCouple) (v : CoupleAtom Q) (b : CoupleBond Q) : Option (Fin 3) :=
  match b with
  | .inl ⟨a, ha⟩ => if a = v then none else some ((coupleAtomAddr a).getLast ha)
  | .inr ⟨l, h⟩ => some ((coupleLeafAddr l).getLast h.2.1)

private theorem units_mul_eq_iff {u v w : ℤˣ} (h : u = v * w) (hu : u = 1) : w = v := by
  rw [hu] at h
  rcases Int.units_eq_one_or v with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;> simp at h ⊢

private theorem units_mul_eq_neg_iff {u v w : ℤˣ} (h : u = v * w) (hu : u = -1) : w = -v := by
  rw [hu] at h
  rcases Int.units_eq_one_or v with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;> simp at h ⊢

private theorem bondHead_slot_info (Q : TreeCouple) (v : CoupleAtom Q) (b : CoupleBond Q)
    (hb : Q.bondHead b = v) :
    (∃ (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []),
      b = .inl ⟨a, ha⟩ ∧ a = v ∧ coupleAtomSign v = -1 ∧ slotOfBondIn Q v b = none) ∨
    (∃ i : Fin 3, slotOfBondIn Q v b = some i ∧ TernaryTree.childSignFactor i = coupleAtomSign v ∧
      ((∃ (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []), b = .inl ⟨a, ha⟩ ∧
          coupleAtomAddr a = coupleAtomAddr v ++ [i] ∧ v.isLeft = a.isLeft) ∨
       (∃ (l : CoupleLeaf Q.posTree Q.negTree) (h : _), b = .inr ⟨l, h⟩ ∧
          coupleLeafAddr (Q.pair l) = coupleAtomAddr v ++ [i] ∧
          v.isLeft = (Q.pair l).isLeft))) := by
  rcases b with ⟨a, ha⟩ | ⟨l, hl⟩
  · simp only [bondHead_def] at hb; split_ifs at hb with hs
    · have hne : a ≠ v := by
        rintro rfl; have := congrArg (fun u ↦ (coupleAtomAddr u).length) hb
        have hpos := List.length_pos_of_ne_nil ha
        rw [coupleAtomParent_addr, List.length_dropLast] at this; omega
      right; obtain ⟨haddr, hside, hsign⟩ := coupleAtomParent_child ha hb
      exact ⟨_, by simp [slotOfBondIn, hne], units_mul_eq_iff hsign hs,
        .inl ⟨a, ha, rfl, haddr, hside⟩⟩
    · left; have hneg : coupleAtomSign v = -1 := by
        subst hb; exact (Int.units_eq_one_or (coupleAtomSign a)).resolve_left hs
      exact ⟨a, ha, rfl, hb, hneg, by simp [slotOfBondIn, hb]⟩
  · right; simp only [bondHead_def] at hb
    obtain ⟨haddr, hside, hsign⟩ := coupleLeafParentAtom_child hl.2.2 hb
    have hps : coupleLeafSign (Q.pair l) = 1 := by rw [Q.sign_pair, hl.1]; rfl
    exact ⟨_, by simp [slotOfBondIn], units_mul_eq_iff hsign hps, .inr ⟨l, hl, rfl, haddr, hside⟩⟩

private theorem bondTail_slot_info (Q : TreeCouple) (v : CoupleAtom Q) (b : CoupleBond Q)
    (hb : Q.bondTail b = v) :
    (∃ (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []),
      b = .inl ⟨a, ha⟩ ∧ a = v ∧ coupleAtomSign v = 1 ∧ slotOfBondOut Q v b = none) ∨
    (∃ i : Fin 3, slotOfBondOut Q v b = some i ∧
      TernaryTree.childSignFactor i = -coupleAtomSign v ∧
      ((∃ (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []), b = .inl ⟨a, ha⟩ ∧
          coupleAtomAddr a = coupleAtomAddr v ++ [i] ∧ v.isLeft = a.isLeft) ∨
       (∃ (l : CoupleLeaf Q.posTree Q.negTree) (h : _), b = .inr ⟨l, h⟩ ∧
          coupleLeafAddr l = coupleAtomAddr v ++ [i] ∧ v.isLeft = l.isLeft))) := by
  rcases b with ⟨a, ha⟩ | ⟨l, hl⟩
  · simp only [bondTail_def] at hb; split_ifs at hb with hs
    · left; exact ⟨a, ha, rfl, hb, hb ▸ hs, by simp [slotOfBondOut, hb]⟩
    · have hne : a ≠ v := by
        rintro rfl; have := congrArg (fun u ↦ (coupleAtomAddr u).length) hb
        have hpos := List.length_pos_of_ne_nil ha
        rw [coupleAtomParent_addr, List.length_dropLast] at this; omega
      right; obtain ⟨haddr, hside, hsign⟩ := coupleAtomParent_child ha hb
      have haneg : coupleAtomSign a = -1 := (Int.units_eq_one_or (coupleAtomSign a)).resolve_left hs
      exact ⟨_, by simp [slotOfBondOut, hne], units_mul_eq_neg_iff hsign haneg,
        .inl ⟨a, ha, rfl, haddr, hside⟩⟩
  · right; simp only [bondTail_def] at hb
    obtain ⟨haddr, hside, hsign⟩ := coupleLeafParentAtom_child hl.2.1 hb
    exact ⟨_, by simp [slotOfBondOut], units_mul_eq_neg_iff hsign hl.1,
      .inr ⟨l, hl, rfl, haddr, hside⟩⟩

private theorem slotOfBondIn_injOn (Q : TreeCouple) (v : CoupleAtom Q) :
    Set.InjOn (fun e : E(Q.moleculeGraph) ↦ slotOfBondIn Q v e.1)
      (inEdgeSet Q.moleculeOrient v) := by
  classical
  rintro ⟨b₁, _⟩ hb₁ ⟨b₂, _⟩ hb₂ heq
  rw [mem_inEdgeSet_iff, moleculeOrient_head] at hb₁ hb₂; dsimp only at heq
  rcases bondHead_slot_info Q v b₁ hb₁ with ⟨a₁, ha₁, rfl, ha₁v, _, hs₁⟩ | ⟨i₁, hs₁, _, c₁⟩ <;>
  rcases bondHead_slot_info Q v b₂ hb₂ with ⟨a₂, ha₂, rfl, ha₂v, _, hs₂⟩ | ⟨i₂, hs₂, _, c₂⟩
  · subst ha₁v; subst ha₂v; rfl
  · rw [hs₁, hs₂] at heq; cases heq
  · rw [hs₁, hs₂] at heq; cases heq
  · rw [hs₁, hs₂] at heq; cases Option.some.inj heq; congr 1
    rcases c₁ with ⟨a₁, ha₁, rfl, ha₁a, ha₁s⟩ | ⟨l₁, hl₁, rfl, hl₁a, hl₁s⟩ <;>
    rcases c₂ with ⟨a₂, ha₂, rfl, ha₂a, ha₂s⟩ | ⟨l₂, hl₂, rfl, hl₂a, hl₂s⟩
    · have ha := coupleAtom_eq_of_side_addr (ha₁s.symm.trans ha₂s) (ha₁a.trans ha₂a.symm)
      subst ha; rfl
    · exact False.elim (coupleAtom_or_leaf_disjoint (ha₁s.symm.trans hl₂s) (ha₁a.trans hl₂a.symm))
    · exact False.elim (coupleAtom_or_leaf_disjoint (ha₂s.symm.trans hl₁s) (ha₂a.trans hl₁a.symm))
    · have hl := Q.pair_involutive.injective
        (coupleLeaf_eq_of_side_addr (hl₁s.symm.trans hl₂s) (hl₁a.trans hl₂a.symm))
      subst hl; rfl

private theorem slotOfBondOut_injOn (Q : TreeCouple) (v : CoupleAtom Q) :
    Set.InjOn (fun e : E(Q.moleculeGraph) ↦ slotOfBondOut Q v e.1)
      (outEdgeSet Q.moleculeOrient v) := by
  classical
  rintro ⟨b₁, _⟩ hb₁ ⟨b₂, _⟩ hb₂ heq
  rw [mem_outEdgeSet_iff, moleculeOrient_tail] at hb₁ hb₂; dsimp only at heq
  rcases bondTail_slot_info Q v b₁ hb₁ with ⟨a₁, ha₁, rfl, ha₁v, _, hs₁⟩ | ⟨i₁, hs₁, _, c₁⟩ <;>
  rcases bondTail_slot_info Q v b₂ hb₂ with ⟨a₂, ha₂, rfl, ha₂v, _, hs₂⟩ | ⟨i₂, hs₂, _, c₂⟩
  · subst ha₁v; subst ha₂v; rfl
  · rw [hs₁, hs₂] at heq; cases heq
  · rw [hs₁, hs₂] at heq; cases heq
  · rw [hs₁, hs₂] at heq; cases Option.some.inj heq; congr 1
    rcases c₁ with ⟨a₁, ha₁, rfl, ha₁a, ha₁s⟩ | ⟨l₁, hl₁, rfl, hl₁a, hl₁s⟩ <;>
    rcases c₂ with ⟨a₂, ha₂, rfl, ha₂a, ha₂s⟩ | ⟨l₂, hl₂, rfl, hl₂a, hl₂s⟩
    · have ha := coupleAtom_eq_of_side_addr (ha₁s.symm.trans ha₂s) (ha₁a.trans ha₂a.symm)
      subst ha; rfl
    · exact False.elim (coupleAtom_or_leaf_disjoint (ha₁s.symm.trans hl₂s) (ha₁a.trans hl₂a.symm))
    · exact False.elim (coupleAtom_or_leaf_disjoint (ha₂s.symm.trans hl₁s) (ha₂a.trans hl₁a.symm))
    · have hl := coupleLeaf_eq_of_side_addr (hl₁s.symm.trans hl₂s) (hl₁a.trans hl₂a.symm)
      subst hl; rfl

private theorem card_slots_le_two (σ : ℤˣ) :
    ({s : Option (Fin 3) | match s with
      | none => σ = -1
      | some i => TernaryTree.childSignFactor i = σ} : Set (Option (Fin 3))).ncard ≤ 2 := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have h1 : ({s : Option (Fin 3) | match s with
        | none => (1 : ℤˣ) = -1 | some i => TernaryTree.childSignFactor i = 1} : Set _) =
        {some 0, some 2} := by ext s; rcases s with _ | i <;> [simp; (fin_cases i <;> simp)]
    rw [h1]; exact (Set.ncard_pair (by decide)).le
  · have hm1 : ({s : Option (Fin 3) | match s with
        | none => (-1 : ℤˣ) = -1 | some i => TernaryTree.childSignFactor i = -1} : Set _) =
        {none, some 1} := by ext s; rcases s with _ | i <;> [simp; (fin_cases i <;> simp)]
    rw [hm1]; exact (Set.ncard_pair (by decide)).le

private theorem coupleBond_in_out_bound (Q : TreeCouple) (v : CoupleAtom Q) :
    (inEdgeSet Q.moleculeOrient v).ncard ≤ 2 ∧ (outEdgeSet Q.moleculeOrient v).ncard ≤ 2 := by
  classical
  have hinSub : (fun e : E(Q.moleculeGraph) ↦ slotOfBondIn Q v e.1) ''
      inEdgeSet Q.moleculeOrient v ⊆
      {s : Option (Fin 3) | match s with
        | none => coupleAtomSign v = -1
        | some i => TernaryTree.childSignFactor i = coupleAtomSign v} := by
    rintro s ⟨⟨b, _⟩, hb, rfl⟩; rw [mem_inEdgeSet_iff, moleculeOrient_head] at hb
    rcases bondHead_slot_info Q v b hb with ⟨_, _, rfl, rfl, hneg, hs⟩ | ⟨_, hs, hcs, _⟩
    · simp [hs, hneg]
    · simp [hs, hcs]
  have houtSub : (fun e : E(Q.moleculeGraph) ↦ slotOfBondOut Q v e.1) ''
      outEdgeSet Q.moleculeOrient v ⊆
      {s : Option (Fin 3) | match s with
        | none => -coupleAtomSign v = -1
        | some i => TernaryTree.childSignFactor i = -coupleAtomSign v} := by
    rintro s ⟨⟨b, _⟩, hb, rfl⟩; rw [mem_outEdgeSet_iff, moleculeOrient_tail] at hb
    rcases bondTail_slot_info Q v b hb with ⟨_, _, rfl, rfl, hpos, hs⟩ | ⟨_, hs, hcs, _⟩
    · simp [hs, hpos]
    · simp [hs, hcs]
  refine ⟨?_, ?_⟩
  · calc (inEdgeSet Q.moleculeOrient v).ncard
      = ((fun e : E(Q.moleculeGraph) ↦ slotOfBondIn Q v e.1) ''
          inEdgeSet Q.moleculeOrient v).ncard := ((slotOfBondIn_injOn Q v).ncard_image).symm
    _ ≤ ({s : Option (Fin 3) | match s with
          | none => coupleAtomSign v = -1
          | some i => TernaryTree.childSignFactor i = coupleAtomSign v}).ncard :=
          Set.ncard_le_ncard hinSub (Set.toFinite _)
    _ ≤ 2 := card_slots_le_two (coupleAtomSign v)
  · calc (outEdgeSet Q.moleculeOrient v).ncard
      = ((fun e : E(Q.moleculeGraph) ↦ slotOfBondOut Q v e.1) ''
          outEdgeSet Q.moleculeOrient v).ncard := ((slotOfBondOut_injOn Q v).ncard_image).symm
    _ ≤ ({s : Option (Fin 3) | match s with
          | none => -coupleAtomSign v = -1
          | some i => TernaryTree.childSignFactor i = -coupleAtomSign v}).ncard :=
          Set.ncard_le_ncard houtSub (Set.toFinite _)
    _ ≤ 2 := card_slots_le_two (-coupleAtomSign v)

private theorem exists_couple_atom_deg_lt_four (Q : TreeCouple)
    (C : Q.moleculeGraph.ConnectedComponent) : ∃ v ∈ V(C.1), Q.moleculeGraph.degree v ≠ 4 := by
  classical
  obtain ⟨v₀, hv₀⟩ := C.property.nonempty
  obtain ⟨v, hvMem, hvMin⟩ :=
    (Finset.univ.filter fun v : CoupleAtom Q ↦ v ∈ V(C.1)).exists_min_image
      (fun a ↦ (coupleAtomAddr a).length) ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  have hvC : v ∈ V(C.1) := (Finset.mem_filter.mp hvMem).2
  refine ⟨v, hvC, fun hdeg ↦ ?_⟩
  have hva_empty : coupleAtomAddr v = [] := by
    by_contra hne_addr
    have hlink : Q.moleculeGraph.IsLink (.inl ⟨v, hne_addr⟩) v (coupleAtomParent v hne_addr) := by
      rw [isLink_moleculeGraph_iff]; simp only [bondTail_def, bondHead_def]; split_ifs <;> simp
    have hpC : coupleAtomParent v hne_addr ∈ V(C.1) :=
      (C.property.isClosedSubgraph.mem_iff_of_isLink hlink).mp hvC
    have hle := hvMin (coupleAtomParent v hne_addr) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpC⟩)
    have hlen : (coupleAtomAddr (coupleAtomParent v hne_addr)).length <
        (coupleAtomAddr v).length := by
      rw [coupleAtomParent_addr, List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil hne_addr) Nat.one_pos
    omega
  have hfinE : Finite E(Q.moleculeGraph) := inferInstance
  let _ : Fintype E(Q.moleculeGraph) := Fintype.ofFinite E(Q.moleculeGraph)
  have hcard_in : (inEdgeSet Q.moleculeOrient v).ncard =
      Q.moleculeOrient.indegree ⟨v, mem_univ _⟩ := by
    rw [Q.moleculeOrient.indegree_def, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_; ext e; simp [mem_inEdgeSet_iff, Subtype.ext_iff]
  have hcard_out : (outEdgeSet Q.moleculeOrient v).ncard =
      Q.moleculeOrient.outdegree ⟨v, mem_univ _⟩ := by
    rw [Q.moleculeOrient.outdegree_def, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_
    ext e; simp [mem_outEdgeSet_iff, Subtype.ext_iff]
  have hsum := Q.moleculeOrient.indegree_add_outdegree_eq_degree ⟨v, mem_univ _⟩
  rw [← hcard_in, ← hcard_out, hdeg] at hsum
  have hin_le := (coupleBond_in_out_bound Q v).1; have hout_le := (coupleBond_in_out_bound Q v).2
  rcases Int.units_eq_one_or (coupleAtomSign v) with hvpos | hvneg
  · have hout1 : (outEdgeSet Q.moleculeOrient v).ncard ≤ 1 := by
      have hsub : (fun e : E(Q.moleculeGraph) ↦ slotOfBondOut Q v e.1) ''
          outEdgeSet Q.moleculeOrient v ⊆ {some (1 : Fin 3)} := by
        rintro s ⟨e, he, rfl⟩; have hb : Q.bondTail e.1 = v := by simpa using he
        rcases bondTail_slot_info Q v e.1 hb with ⟨_, ha, _, rfl, _, _⟩ | ⟨i, hs, hcs, _⟩
        · exact absurd hva_empty ha
        · rw [hvpos] at hcs; fin_cases i <;> [simp at hcs; exact hs ▸ rfl; simp at hcs]
      calc (outEdgeSet Q.moleculeOrient v).ncard
          = ((fun e : E(Q.moleculeGraph) ↦ slotOfBondOut Q v e.1) ''
              outEdgeSet Q.moleculeOrient v).ncard := ((slotOfBondOut_injOn Q v).ncard_image).symm
        _ ≤ ({some (1 : Fin 3)} : Set (Option (Fin 3))).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega
  · have hin1 : (inEdgeSet Q.moleculeOrient v).ncard ≤ 1 := by
      have hsub : (fun e : E(Q.moleculeGraph) ↦ slotOfBondIn Q v e.1) ''
          inEdgeSet Q.moleculeOrient v ⊆ {some (1 : Fin 3)} := by
        rintro s ⟨e, he, rfl⟩; have hb : Q.bondHead e.1 = v := by simpa using he
        rcases bondHead_slot_info Q v e.1 hb with ⟨_, ha, _, rfl, _, _⟩ | ⟨i, hs, hcs, _⟩
        · exact absurd hva_empty ha
        · rw [hvneg] at hcs; fin_cases i <;> [simp at hcs; exact hs ▸ rfl; simp at hcs]
      calc (inEdgeSet Q.moleculeOrient v).ncard
          = ((fun e : E(Q.moleculeGraph) ↦ slotOfBondIn Q v e.1) ''
              inEdgeSet Q.moleculeOrient v).ncard := ((slotOfBondIn_injOn Q v).ncard_image).symm
        _ ≤ ({some (1 : Fin 3)} : Set (Option (Fin 3))).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega

/-- For any nontrivial tree couple `Q`, its associated `(moleculeGraph, moleculeOrient)` is a
valid molecule (`Definition \ref{molecule2}`). -/
theorem isMolecule_moleculeGraph (Q : TreeCouple) (_hQ : Q.IsNontrivial) :
    IsMolecule Q.moleculeGraph Q.moleculeOrient := by
  refine ⟨Set.finite_univ, Set.finite_univ, fun v _ ↦ (coupleBond_in_out_bound Q v).1,
    fun v _ ↦ (coupleBond_in_out_bound Q v).2, fun C hall ↦ ?_⟩
  obtain ⟨v, hvC, hne⟩ := exists_couple_atom_deg_lt_four Q C; exact hne (hall v hvC)

/-- The molecule associated with a nontrivial tree couple `Q` (`Definition \ref{molecule2}`). -/
def molecule (Q : TreeCouple) (hQ : Q.IsNontrivial) : Molecule (CoupleAtom Q) (CoupleBond Q) :=
  ⟨Q.moleculeGraph, Q.moleculeOrient, Q.isMolecule_moleculeGraph hQ⟩
@[simp, grind =] theorem molecule_graph (Q : TreeCouple) (hQ : Q.IsNontrivial) :
    (Q.molecule hQ).graph = Q.moleculeGraph := (rfl)
@[simp, grind =] theorem molecule_orient_tail (Q : TreeCouple) (hQ : Q.IsNontrivial)
    (e : E((Q.molecule hQ).graph)) :
    ((Q.molecule hQ).orient.tail e : CoupleAtom Q) = Q.bondTail e.1 := (rfl)
@[simp, grind =] theorem molecule_orient_head (Q : TreeCouple) (hQ : Q.IsNontrivial)
    (e : E((Q.molecule hQ).graph)) :
    ((Q.molecule hQ).orient.head e : CoupleAtom Q) = Q.bondHead e.1 := (rfl)
end TreeCouple

namespace Molecule
/-- Signed incidence `σ(v, l) ∈ {1, -1, 0}`: `+1` if `l` leaves `v`, `-1` if `l` enters `v`,
`0` otherwise. -/
def signedIncidence {α β : Type*} (M : Molecule α β) [DecidableEq α] (v : α) (e : E(M.graph)) : ℤ :=
  (if (M.orient.tail e : α) = v then 1 else 0) - (if (M.orient.head e : α) = v then 1 else 0)
theorem signedIncidence_def {α β : Type*} (M : Molecule α β) [DecidableEq α]
    (v : α) (e : E(M.graph)) : M.signedIncidence v e =
      (if (M.orient.tail e : α) = v then 1 else 0) -
        (if (M.orient.head e : α) = v then 1 else 0) := (rfl)
end Molecule
/-- Parameters `(S, a, c, Γ, f, δ, L, β)` specifying `𝔇(M)` (`Definition 2.5`). -/
structure AdmissibleBounds {α β : Type*} (M : Molecule α β) (d : ℕ) where
  /-- Set `S` of degenerated atoms. -/
  degenSet : Set α
  /-- Scale parameter `L`. -/
  scaleL : ℝ
  /-- Dispersion parameter `δ`. -/
  delta : ℝ
  /-- Dispersion twist vector `β ∈ ℝ^d`. -/
  beta : Fin d → ℝ
  /-- Center dual-lattice vectors `a_l ∈ ℤ_L^d` for each bond `l`. -/
  center : E(M.graph) → EuclideanSpace ℝ (Fin d)
  /-- Center vectors lie in `ℤ_L^d`. -/
  center_mem : ∀ e, center e ∈ WaveKinetic.torusDualLattice d scaleL
  /-- Target momentum vectors `c_v ∈ ℤ_L^d` at atoms `v`. -/
  kirchhoffTarget : α → EuclideanSpace ℝ (Fin d)
  /-- Target dispersion scalars `Γ_v ∈ ℝ`. -/
  dispersionTarget : α → ℝ
  /-- Fixed degenerate vectors `f_v ∈ ℤ_L^d` for `v ∈ S` with `degree v ≤ 3`. -/
  fixedVal : α → EuclideanSpace ℝ (Fin d)
namespace Molecule
/-- The set `𝔇(M, S, a, c, Γ, f)` of admissible decorations of `M` (`Definition 2.5`). -/
noncomputable def admissibleDecorations {α β : Type*} {d : ℕ} (M : Molecule α β)
    (B : AdmissibleBounds M d) : Set (E(M.graph) → EuclideanSpace ℝ (Fin d)) :=
  {k | (∀ e : E(M.graph), k e ∈ WaveKinetic.torusDualLattice d B.scaleL ∧ ‖k e - B.center e‖ ≤ 1) ∧
    (∀ v ∈ V(M.graph), M.graph.degree v ≠ 0 →
      (∑ᶠ e : E(M.graph), @signedIncidence α β M (Classical.decEq α) v e • k e =
        B.kirchhoffTarget v) ∧
      |∑ᶠ e : E(M.graph), (@signedIncidence α β M (Classical.decEq α) v e : ℝ) *
          WaveKinetic.twistedNormSq B.beta (k e) - B.dispersionTarget v| ≤
        1 / (B.delta * B.scaleL ^ 2)) ∧
    (∀ v ∈ B.degenSet, v ∈ V(M.graph) → M.graph.degree v ≠ 0 →
      (∀ e₁ e₂ : E(M.graph), M.graph.Inc e₁.1 v → M.graph.Inc e₂.1 v → k e₁ = k e₂) ∧
      (M.graph.degree v < 4 → ∀ e : E(M.graph), M.graph.Inc e.1 v → k e = B.fixedVal v)) ∧
    (∀ v ∉ B.degenSet, v ∈ V(M.graph) → M.graph.degree v ≠ 0 →
      ∀ e₁ e₂ : E(M.graph),
        ((M.orient.tail e₁ : α) = v ∧ (M.orient.head e₂ : α) = v) ∨
        ((M.orient.head e₁ : α) = v ∧ (M.orient.tail e₂ : α) = v) → k e₁ ≠ k e₂)}
theorem mem_admissibleDecorations_iff {α β : Type*} [DecidableEq α] {d : ℕ} (M : Molecule α β)
    (B : AdmissibleBounds M d) (k : E(M.graph) → EuclideanSpace ℝ (Fin d)) :
    k ∈ M.admissibleDecorations B ↔
      (∀ e : E(M.graph), k e ∈ WaveKinetic.torusDualLattice d B.scaleL ∧ ‖k e - B.center e‖ ≤ 1) ∧
      (∀ v ∈ V(M.graph), M.graph.degree v ≠ 0 →
        (∑ᶠ e : E(M.graph), M.signedIncidence v e • k e = B.kirchhoffTarget v) ∧
        |∑ᶠ e : E(M.graph), (M.signedIncidence v e : ℝ) * WaveKinetic.twistedNormSq B.beta (k e) -
            B.dispersionTarget v| ≤ 1 / (B.delta * B.scaleL ^ 2)) ∧
      (∀ v ∈ B.degenSet, v ∈ V(M.graph) → M.graph.degree v ≠ 0 →
        (∀ e₁ e₂ : E(M.graph), M.graph.Inc e₁.1 v → M.graph.Inc e₂.1 v → k e₁ = k e₂) ∧
        (M.graph.degree v < 4 → ∀ e : E(M.graph), M.graph.Inc e.1 v → k e = B.fixedVal v)) ∧
      (∀ v ∉ B.degenSet, v ∈ V(M.graph) → M.graph.degree v ≠ 0 →
        ∀ e₁ e₂ : E(M.graph),
          ((M.orient.tail e₁ : α) = v ∧ (M.orient.head e₂ : α) = v) ∨
          ((M.orient.head e₁ : α) = v ∧ (M.orient.tail e₂ : α) = v) → k e₁ ≠ k e₂) := by
  simp only [admissibleDecorations, Set.mem_ofPred]; convert Iff.rfl
/-- Admissible decorations `𝔇(M, Ext)` restricted by `k_{l₁} - k_{l₂} ∈ E` (`Definition 2.5`). -/
def admissibleDecorationsExt {α β : Type*} {d : ℕ} (M : Molecule α β) (B : AdmissibleBounds M d)
    (extConds : Set (E(M.graph) × E(M.graph) × Set (EuclideanSpace ℝ (Fin d)))) :
    Set (E(M.graph) → EuclideanSpace ℝ (Fin d)) :=
  {k ∈ M.admissibleDecorations B | ∀ c ∈ extConds, k c.1 - k c.2.1 ∈ c.2.2}
theorem admissibleDecorationsExt_def {α β : Type*} {d : ℕ} (M : Molecule α β)
    (B : AdmissibleBounds M d)
    (extConds : Set (E(M.graph) × E(M.graph) × Set (EuclideanSpace ℝ (Fin d)))) :
    M.admissibleDecorationsExt B extConds =
      {k ∈ M.admissibleDecorations B | ∀ c ∈ extConds, k c.1 - k c.2.1 ∈ c.2.2} := (rfl)
@[simp, grind =] theorem mem_admissibleDecorationsExt_iff {α β : Type*} {d : ℕ} (M : Molecule α β)
    (B : AdmissibleBounds M d)
    (extConds : Set (E(M.graph) × E(M.graph) × Set (EuclideanSpace ℝ (Fin d))))
    (k : E(M.graph) → EuclideanSpace ℝ (Fin d)) :
    k ∈ M.admissibleDecorationsExt B extConds ↔
      k ∈ M.admissibleDecorations B ∧ ∀ c ∈ extConds, k c.1 - k c.2.1 ∈ c.2.2 := Iff.rfl
end Molecule

/-- Enumeration of all Deng–Hani molecule reduction step kinds (`Section 3.1` & `Table 1`). -/
inductive StepKind : Type
  | daZero | daDegFour | tbOne | tbTwo | br
  | threeSThreeOne | threeSThreeTwoG | threeSThreeThreeG | threeSThreeFourG | threeSThreeFiveG
  | threeDThreeOne | threeDThreeTwoG | threeDThreeThreeG | threeDThreeFourG | threeDThreeFiveG
  | threeDThreeSixG | threeDFourG | threeSTwoG | threeROne | threeRTwoG
  | twoROne | twoRTwoG | twoRThree | twoRFour | twoRFive
  deriving DecidableEq, Repr

namespace StepKind
/-- Variation `Δγ` of the analytical exponent `γ` at step `k` (`Table 1`, lines 1999–2091). -/
noncomputable def deltaGamma (k : StepKind) (d : ℕ) (χ : ℤ) : ℝ := match k with
  | .daZero => 0 | .daDegFour => -2 + (1 : ℝ) / 4 | .tbOne | .tbTwo | .br => (χ : ℝ)
  | .threeSThreeOne | .threeDThreeOne | .threeROne => -2
  | .threeSThreeTwoG => -2 + 1 / (6 * ((d : ℝ) - 1))
  | .threeSThreeThreeG => -1 + 1 / (6 * ((d : ℝ) - 1))
  | .threeSThreeFourG | .threeSThreeFiveG | .threeDThreeSixG => (χ : ℝ) + 1 / (6 * ((d : ℝ) - 1))
  | .threeDThreeTwoG | .threeDThreeFourG | .threeDThreeFiveG | .threeSTwoG =>
      -2 + 1 / (4 * ((d : ℝ) - 1))
  | .threeDThreeThreeG => -1 + 1 / (4 * ((d : ℝ) - 1))
  | .threeDFourG => -3 + 1 / (4 * ((d : ℝ) - 1))
  | .threeRTwoG => (χ : ℝ) + 1 / (4 * ((d : ℝ) - 1))
  | .twoROne | .twoRThree | .twoRFour | .twoRFive => -1
  | .twoRTwoG => -1 + 1 / (3 * ((d : ℝ) - 1))
theorem deltaGamma_def (k : StepKind) (d : ℕ) (χ : ℤ) : deltaGamma k d χ = match k with
  | .daZero => 0 | .daDegFour => -2 + (1 : ℝ) / 4 | .tbOne | .tbTwo | .br => (χ : ℝ)
  | .threeSThreeOne | .threeDThreeOne | .threeROne => -2
  | .threeSThreeTwoG => -2 + 1 / (6 * ((d : ℝ) - 1))
  | .threeSThreeThreeG => -1 + 1 / (6 * ((d : ℝ) - 1))
  | .threeSThreeFourG | .threeSThreeFiveG | .threeDThreeSixG => (χ : ℝ) + 1 / (6 * ((d : ℝ) - 1))
  | .threeDThreeTwoG | .threeDThreeFourG | .threeDThreeFiveG | .threeSTwoG =>
      -2 + 1 / (4 * ((d : ℝ) - 1))
  | .threeDThreeThreeG => -1 + 1 / (4 * ((d : ℝ) - 1))
  | .threeDFourG => -3 + 1 / (4 * ((d : ℝ) - 1))
  | .threeRTwoG => (χ : ℝ) + 1 / (4 * ((d : ℝ) - 1))
  | .twoROne | .twoRThree | .twoRFour | .twoRFive => -1
  | .twoRTwoG => -1 + 1 / (3 * ((d : ℝ) - 1)) := (rfl)
/-- Variation `Δκ` of the `δ`-exponent `κ` at step `k` (`Table 1`, lines 1999–2091). -/
def deltaKappa : StepKind → ℤ
  | .daZero | .daDegFour | .br => 0
  | .tbOne | .tbTwo | .threeSThreeOne | .threeSThreeThreeG | .threeDThreeOne | .threeDThreeThreeG
  | .threeROne | .twoROne | .twoRTwoG | .twoRThree | .twoRFour | .twoRFive => -1
  | .threeSThreeTwoG | .threeSThreeFourG | .threeSThreeFiveG | .threeDThreeTwoG
  | .threeDThreeFourG | .threeDThreeFiveG | .threeDFourG | .threeSTwoG => -2
  | .threeDThreeSixG | .threeRTwoG => -4
theorem deltaKappa_def (k : StepKind) : deltaKappa k = match k with
  | .daZero | .daDegFour | .br => 0
  | .tbOne | .tbTwo | .threeSThreeOne | .threeSThreeThreeG | .threeDThreeOne | .threeDThreeThreeG
  | .threeROne | .twoROne | .twoRTwoG | .twoRThree | .twoRFour | .twoRFive => -1
  | .threeSThreeTwoG | .threeSThreeFourG | .threeSThreeFiveG | .threeDThreeTwoG
  | .threeDThreeFourG | .threeDThreeFiveG | .threeDFourG | .threeSTwoG => -2
  | .threeDThreeSixG | .threeRTwoG => -4 := (rfl)
/-- A step delta pair `(Δγ, Δχ)` is normal when `Δγ = Δχ`. -/
def IsNormalStepDelta (deltaGamma : ℝ) (deltaChi : ℤ) : Prop := deltaGamma = (deltaChi : ℝ)
theorem isNormalStepDelta_def (deltaGamma : ℝ) (deltaChi : ℤ) :
    IsNormalStepDelta deltaGamma deltaChi ↔ deltaGamma = (deltaChi : ℝ) := Iff.rfl
/-- A step delta pair `(Δγ, Δχ)` is good when `Δγ ≥ Δχ + 1 / (6 * (d - 1))`. -/
def IsGoodStepDelta (d : ℕ) (deltaGamma : ℝ) (deltaChi : ℤ) : Prop :=
  (deltaChi : ℝ) + 1 / (6 * ((d : ℝ) - 1)) ≤ deltaGamma
theorem isGoodStepDelta_def (d : ℕ) (deltaGamma : ℝ) (deltaChi : ℤ) :
    IsGoodStepDelta d deltaGamma deltaChi ↔
      (deltaChi : ℝ) + 1 / (6 * ((d : ℝ) - 1)) ≤ deltaGamma := Iff.rfl
end StepKind

/-- Isolate the vertex subset `U` in `G` by deleting all edges incident to `U`. -/
def isolateVerts {α β : Type*} (G : Graph α β) (U : Set α) : Graph α β :=
  G.deleteEdges (⋃ v ∈ U, G.incidenceSet v)
theorem isolateVerts_def {α β : Type*} (G : Graph α β) (U : Set α) :
    isolateVerts G U = G.deleteEdges (⋃ v ∈ U, G.incidenceSet v) := (rfl)
@[simp, grind =] theorem vertexSet_isolateVerts {α β : Type*} (G : Graph α β) (U : Set α) :
    V(isolateVerts G U) = V(G) := by simp [isolateVerts]
@[simp, grind =] theorem edgeSet_isolateVerts {α β : Type*} (G : Graph α β) (U : Set α) :
    E(isolateVerts G U) = E(G) \ ⋃ v ∈ U, G.incidenceSet v := by simp [isolateVerts]
/-- Subgraph inclusion `isolateVerts G U ≤ G`. -/
theorem isolateVerts_le {α β : Type*} (G : Graph α β) (U : Set α) : isolateVerts G U ≤ G :=
  Graph.deleteEdges_le
/-- Add a single new edge `eNew ∉ E(G)` joining `u ∈ V(G)` and `w ∈ V(G)` (`u ≠ w`) to `G`.
If `eNew ∈ E(G)`, `addDirectedBond G u w eNew` agrees with `G` on `E(G)`. -/
def addDirectedBond {α β : Type*} (G : Graph α β) (u w : α) (eNew : β) : Graph α β where
  vertexSet := V(G) ∪ {u, w}
  edgeSet := insert eNew E(G)
  IsLink e x y := G.IsLink e x y ∨ (e = eNew ∧ eNew ∉ E(G) ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)))
  isLink_symm e _ := ⟨fun x y h ↦ match h with
    | .inl hx => .inl hx.symm
    | .inr ⟨rfl, hn, .inl ⟨hx, hy⟩⟩ => .inr ⟨rfl, hn, .inr ⟨hy, hx⟩⟩
    | .inr ⟨rfl, hn, .inr ⟨hx, hy⟩⟩ => .inr ⟨rfl, hn, .inl ⟨hy, hx⟩⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y v w' h₁ h₂ := by
    rcases h₁ with h₁ | ⟨rfl, hn, hxy⟩ <;> rcases h₂ with h₂ | ⟨he, hn', hvw⟩
    · exact h₁.left_eq_or_eq h₂
    · exact absurd h₁.edge_mem (he ▸ hn')
    · exact absurd h₂.edge_mem hn
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro (rfl | he)
      · by_cases hn : e ∈ E(G)
        · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet hn; exact ⟨x, y, .inl hxy⟩
        · exact ⟨u, w, .inr ⟨rfl, hn, .inl ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he; exact ⟨x, y, .inl hxy⟩
    · rintro ⟨x, y, hxy | ⟨rfl, _, _⟩⟩
      · exact .inr hxy.edge_mem
      · exact .inl rfl
  left_mem_of_isLink e x y := by
    rintro (hxy | ⟨rfl, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact .inl hxy.left_mem
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
@[simp, grind =] theorem vertexSet_addDirectedBond {α β : Type*} (G : Graph α β) {u w : α}
    {eNew : β} (hu : u ∈ V(G)) (hw : w ∈ V(G)) : V(addDirectedBond G u w eNew) = V(G) :=
  Set.union_eq_left.mpr (Set.pair_subset hu hw)
@[simp, grind =] theorem edgeSet_addDirectedBond {α β : Type*} (G : Graph α β) (u w : α)
    (eNew : β) : E(addDirectedBond G u w eNew) = insert eNew E(G) := (rfl)
@[simp, grind =] theorem addDirectedBond_isLink {α β : Type*} (G : Graph α β) (u w : α)
    (eNew e : β) (x y : α) : (addDirectedBond G u w eNew).IsLink e x y ↔
      G.IsLink e x y ∨ (e = eNew ∧ eNew ∉ E(G) ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) := Iff.rfl
/-- Symmetry of `addDirectedBond` in its endpoint order. -/
theorem addDirectedBond_comm {α β : Type*} (G : Graph α β) (u w : α) (eNew : β) :
    addDirectedBond G u w eNew = addDirectedBond G w u eNew := by
  refine Graph.ext ?_ ?_
  · change V(G) ∪ {u, w} = V(G) ∪ {w, u}; rw [Set.pair_comm]
  · intro e x y; rw [addDirectedBond_isLink, addDirectedBond_isLink]; tauto
/-- Orient `addDirectedBond G u w eNew` inheriting `o` on `E(G)` and orienting `eNew` `u ↦ w`. -/
noncomputable def addDirectedBondOrient {α β : Type*} {G : Graph α β} (o : G.Orientation)
    (u w : α) (eNew : β) (he : eNew ∉ E(G)) : (addDirectedBond G u w eNew).Orientation := by
  classical
  refine Graph.Orientation.ofHead
    (fun e ↦ if heG : e.1 ∈ E(G) then
      ⟨(o.head ⟨e.1, heG⟩).1, Set.mem_union_left _ (o.head ⟨e.1, heG⟩).2⟩
      else ⟨w, Set.mem_union_right _ (by simp)⟩)
    (fun e ↦ ?_)
  split_ifs with heG
  · refine ⟨(o.tail ⟨e.1, heG⟩).1, .inl ?_⟩
    exact (o.isLink ⟨e.1, heG⟩).symm
  · have heNew : e.1 = eNew := (Set.mem_insert_iff.mp e.2).resolve_right heG
    exact ⟨u, .inr ⟨heNew, he, .inr ⟨rfl, rfl⟩⟩⟩

/-- Helper packaging the graph/orientation deletion invariant for `isolateVerts`. -/
def Molecule.IsolatedTransition {α β : Type*} (M M' : Molecule α β) (U : Set α) : Prop :=
  ∃ hEq : M'.graph = isolateVerts M.graph U,
    M'.orient = hEq ▸ M.orient.restrict (isolateVerts_le M.graph U)
theorem Molecule.isolatedTransition_def {α β : Type*} (M M' : Molecule α β) (U : Set α) :
    M.IsolatedTransition M' U ↔ ∃ hEq : M'.graph = isolateVerts M.graph U,
      M'.orient = hEq ▸ M.orient.restrict (isolateVerts_le M.graph U) := Iff.rfl

/-- A single Deng–Hani reduction step `ReductionStep S k M M'` on `Molecule α β` with degenerate
atom set `S : Set α` (`Section 3.1`). -/
inductive ReductionStep {α β : Type*} (S : Set α) :
    StepKind → Molecule α β → Molecule α β → Prop
  | daZero {M M' : Molecule α β} (v : α) :
      v ∈ S → v ∈ V(M.graph) → M.graph.degree v ≠ 0 →
      M.IsolatedTransition M' {v} → ReductionStep S .daZero M M'
  | daDegFour {M M' : Molecule α β} (v : α) :
      v ∈ S → v ∈ V(M.graph) → M.graph.degree v = 4 →
      M.IsolatedTransition M' {v} → ReductionStep S .daDegFour M M'
  | tbOne {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → v₁ ∈ V(M.graph) → v₂ ∈ V(M.graph) → M.graph.edgeMultiplicity v₁ v₂ = 3 →
      M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.IsolatedTransition M' {v₁, v₂} → ReductionStep S .tbOne M M'
  | tbTwo {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → v₁ ∈ V(M.graph) → v₂ ∈ V(M.graph) → M.graph.edgeMultiplicity v₁ v₂ = 3 →
      M.graph.degree v₁ = 3 → M.graph.degree v₂ = 4 →
      M.IsolatedTransition M' {v₁, v₂} → ReductionStep S .tbTwo M M'
  | br {M M' : Molecule α β} (v₁ v₂ : α) (e : β) :
      M.HasNoTripleBond → M.graph.IsLink e v₁ v₂ → M.graph.IsBridge e →
      ∀ hEq : M'.graph = M.graph.deleteEdges {e},
        M'.orient = hEq ▸ M.orient.restrict Graph.deleteEdges_le → ReductionStep S .br M M'
  | threeSThreeOne {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 1 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeSThreeOne M M'
  | threeSThreeTwoG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 1 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeSThreeTwoG M M'
  | threeSThreeThreeG {M M' : Molecule α β} (v₁ v₂ v₃ v₅ : α) (e₂ e₄ eNew : β) :
      v₁ ≠ v₂ → v₃ ≠ v₅ → v₃ ≠ v₁ → v₃ ≠ v₂ → v₅ ≠ v₁ → v₅ ≠ v₂ →
      v₃ ∈ V(M.graph) → v₅ ∈ V(M.graph) →
      M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 → M.graph.edgeMultiplicity v₁ v₂ = 1 →
      ¬ (M.graph.degree v₃ = 4 ∧ M.graph.degree v₅ = 4) →
      M.graph.IsLink e₂ v₃ v₁ → M.graph.IsLink e₄ v₂ v₅ → eNew ∉ E(M.graph) →
      ∀ hEq : M'.graph = addDirectedBond (isolateVerts M.graph {v₁, v₂}) v₃ v₅ eNew,
        ∀ heNew : eNew ∉ E(isolateVerts M.graph {v₁, v₂}),
          (M'.orient = hEq ▸ addDirectedBondOrient (M.orient.restrict
              (isolateVerts_le M.graph {v₁, v₂})) v₃ v₅ eNew heNew ∨
           M'.orient = (hEq.trans (addDirectedBond_comm _ v₃ v₅ eNew)) ▸
            (addDirectedBondOrient (M.orient.restrict (isolateVerts_le M.graph {v₁, v₂}))
              v₅ v₃ eNew heNew)) → ReductionStep S .threeSThreeThreeG M M'
  | threeSThreeFourG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 1 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeSThreeFourG M M'
  | threeSThreeFiveG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 1 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeSThreeFiveG M M'
  | threeDThreeOne {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 2 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeDThreeOne M M'
  | threeDThreeTwoG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 2 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeDThreeTwoG M M'
  | threeDThreeThreeG {M M' : Molecule α β} (v₁ v₂ v₃ v₄ : α) (e₃ e₄ eNew : β) :
      v₁ ≠ v₂ → v₃ ≠ v₄ → v₃ ≠ v₁ → v₃ ≠ v₂ → v₄ ≠ v₁ → v₄ ≠ v₂ →
      v₃ ∈ V(M.graph) → v₄ ∈ V(M.graph) →
      M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 → M.graph.edgeMultiplicity v₁ v₂ = 2 →
      ¬ (M.graph.degree v₃ = 4 ∧ M.graph.degree v₄ = 4) →
      M.graph.IsLink e₃ v₁ v₃ → M.graph.IsLink e₄ v₄ v₂ → eNew ∉ E(M.graph) →
      ∀ hEq : M'.graph = addDirectedBond (isolateVerts M.graph {v₁, v₂}) v₄ v₃ eNew,
        ∀ heNew : eNew ∉ E(isolateVerts M.graph {v₁, v₂}),
          (M'.orient = hEq ▸ addDirectedBondOrient (M.orient.restrict
              (isolateVerts_le M.graph {v₁, v₂})) v₄ v₃ eNew heNew ∨
           M'.orient = (hEq.trans (addDirectedBond_comm _ v₄ v₃ eNew)) ▸
            (addDirectedBondOrient (M.orient.restrict (isolateVerts_le M.graph {v₁, v₂}))
              v₃ v₄ eNew heNew)) → ReductionStep S .threeDThreeThreeG M M'
  | threeDThreeFourG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 2 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeDThreeFourG M M'
  | threeDThreeFiveG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 2 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeDThreeFiveG M M'
  | threeDThreeSixG {M M' : Molecule α β} (v₁ v₂ v₃ v₄ : α) :
      ({v₁, v₂, v₃, v₄} : Set α).ncard = 4 → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 3 →
      M.graph.edgeMultiplicity v₁ v₂ = 2 → M.graph.edgeMultiplicity v₁ v₃ = 1 →
      M.graph.edgeMultiplicity v₂ v₄ = 1 → M.graph.edgeMultiplicity v₃ v₄ = 1 →
      M.IsolatedTransition M' {v₁, v₂, v₃, v₄} → ReductionStep S .threeDThreeSixG M M'
  | threeDFourG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 4 →
      M.graph.edgeMultiplicity v₁ v₂ = 2 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeDFourG M M'
  | threeSTwoG {M M' : Molecule α β} (v₁ v₂ : α) :
      v₁ ≠ v₂ → M.graph.degree v₁ = 3 → M.graph.degree v₂ = 2 →
      M.graph.edgeMultiplicity v₁ v₂ = 1 → M.IsolatedTransition M' {v₁, v₂} →
      ReductionStep S .threeSTwoG M M'
  | threeROne {M M' : Molecule α β} (v v₁ v₂ v₃ : α) :
      v ∈ V(M.graph) → M.graph.degree v = 3 → M.graph.degree v₁ = 4 → M.graph.degree v₂ = 4 →
      M.graph.degree v₃ = 4 → M.graph.Adj v v₁ → M.graph.Adj v v₂ → M.graph.Adj v v₃ →
      M.IsolatedTransition M' {v} → ReductionStep S .threeROne M M'
  | threeRTwoG {M M' : Molecule α β} (v v₁' v₂' : α) :
      v ∈ V(M.graph) → M.graph.degree v = 3 → v₁' ∈ V(M.graph) → v₂' ∈ V(M.graph) →
      M.IsolatedTransition M' {v, v₁', v₂'} → ReductionStep S .threeRTwoG M M'
  | twoROne {M M' : Molecule α β} (v v' : α) (e₁ e₂ : E(M.graph)) :
      v ≠ v' → M.graph.degree v = 2 → M.graph.degree v' = 4 → M.graph.edgeMultiplicity v v' = 2 →
      e₁ ∈ outEdgeSet M.orient v → e₁ ∈ inEdgeSet M.orient v' →
      e₂ ∈ outEdgeSet M.orient v' → e₂ ∈ inEdgeSet M.orient v →
      M.IsolatedTransition M' {v} → ReductionStep S .twoROne M M'
  | twoRTwoG {M M' : Molecule α β} (v v' : α) (e₁ e₂ : E(M.graph)) :
      v ≠ v' → M.graph.degree v = 2 → M.graph.degree v' = 4 →
      M.graph.edgeMultiplicity v v' = 2 → e₁ ≠ e₂ →
      ((e₁ ∈ outEdgeSet M.orient v ∧ e₁ ∈ inEdgeSet M.orient v' ∧
        e₂ ∈ outEdgeSet M.orient v ∧ e₂ ∈ inEdgeSet M.orient v') ∨
       (e₁ ∈ outEdgeSet M.orient v' ∧ e₁ ∈ inEdgeSet M.orient v ∧
        e₂ ∈ outEdgeSet M.orient v' ∧ e₂ ∈ inEdgeSet M.orient v)) →
      M.IsolatedTransition M' {v} → ReductionStep S .twoRTwoG M M'
  | twoRThree {M M' : Molecule α β} (v v' v'' : α) :
      v ≠ v' → v ≠ v'' → v' ≠ v'' → M.graph.degree v = 2 → M.graph.degree v' = 4 →
      (M.graph.degree v'' = 2 ∨ M.graph.degree v'' = 4) → M.graph.edgeMultiplicity v v' = 1 →
      M.graph.edgeMultiplicity v v'' = 1 → M.IsolatedTransition M' {v} →
      ReductionStep S .twoRThree M M'
  | twoRFour {M M' : Molecule α β} (v v' v'' : α) :
      v ≠ v' → v ≠ v'' → v' ≠ v'' →
      M.graph.degree v = 2 → M.graph.degree v' = 2 → M.graph.degree v'' = 2 →
      M.graph.edgeMultiplicity v v' = 1 → M.graph.edgeMultiplicity v v'' = 1 →
      (∀ u, M.graph.Adj v' u → M.graph.degree u ≠ 3) →
      (∀ u, M.graph.Adj v'' u → M.graph.degree u ≠ 3) →
      M.IsolatedTransition M' {v, v', v''} → ReductionStep S .twoRFour M M'
  | twoRFive {M M' : Molecule α β} (v v' : α) :
      v ≠ v' → M.graph.degree v = 2 → M.graph.degree v' = 2 →
      M.graph.edgeMultiplicity v v' = 2 → M.IsolatedTransition M' {v, v'} →
      ReductionStep S .twoRFive M M'

namespace Molecule
/-- Bonds removed from `M` in a reduction transition `M ↦ M'`. -/
def removedBonds {α β : Type*} (M M' : Molecule α β) : Set β := E(M.graph) \ E(M'.graph)
theorem removedBonds_def {α β : Type*} (M M' : Molecule α β) :
    M.removedBonds M' = E(M.graph) \ E(M'.graph) := (rfl)
@[simp, grind =] theorem mem_removedBonds_iff {α β : Type*} (M M' : Molecule α β) (e : β) :
    e ∈ M.removedBonds M' ↔ e ∈ E(M.graph) ∧ e ∉ E(M'.graph) := Iff.rfl
/-- Synthetic bonds added to `M` in a reduction transition `M ↦ M'`. -/
def addedBonds {α β : Type*} (M M' : Molecule α β) : Set β := E(M'.graph) \ E(M.graph)
theorem addedBonds_def {α β : Type*} (M M' : Molecule α β) :
    M.addedBonds M' = E(M'.graph) \ E(M.graph) := (rfl)
@[simp, grind =] theorem mem_addedBonds_iff {α β : Type*} (M M' : Molecule α β) (e : β) :
    e ∈ M.addedBonds M' ↔ e ∈ E(M'.graph) ∧ e ∉ E(M.graph) := Iff.rfl
end Molecule

/-- Multi-step reduction trace recording a sequence of Deng–Hani steps `M₀ ↦ M₁ ↦ ... ↦ Mₖ`. -/
inductive ReductionTrace {α β : Type*} (S : Set α) : Molecule α β → Molecule α β → Type _
  | nil (M : Molecule α β) : ReductionTrace S M M
  | cons {k : StepKind} {M₁ M₂ M₃ : Molecule α β} :
      ReductionStep S k M₁ M₂ → ReductionTrace S M₂ M₃ → ReductionTrace S M₁ M₃
end arxiv_2603_23298
end Papers
