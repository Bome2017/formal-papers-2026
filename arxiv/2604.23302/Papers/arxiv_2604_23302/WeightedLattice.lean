module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuofeng Huang, Chengjie Yu, "Weighted
   discrete tori and weighted trigonometric sums", arXiv:2604.23302v1,
   https://arxiv.org/abs/2604.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2604_23302.LatticeTorusAlgebra
public import Papers.arxiv_2604_23302.WeightedGraph

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Weighted Integer Lattice Graph and Explicit Heat Kernel Formula

This module formalizes the weighted $d$-dimensional integer lattice $(\mathbb{Z}^d, m, w)$ on
`SimpleGraph.intLatticeGraph`, its translation and coordinate-reflection symmetries, and the
explicit closed-form expressions for its $n$-step transition probabilities
$p_n^{\mathbb{Z}^d}(x, y)$ and discrete-time heat kernel $q_n^{\mathbb{Z}^d}(x, y)$ from Section 3
of Huang and Yu, *Weighted discrete tori and weighted trigonometric sums* (`arXiv:2604.23302v1`),
all formalized in Lean with standard axioms.

## Main declarations

- **Weighted integer lattice $(\mathbb{Z}^d, m, w)$**: `sum_neighborFinset_intLatticeGraph`,
  `sigmaWeight`, `sigmaWeight_pos`, `weightedLatticeGraph`,
  `weightedLatticeGraph_weight_add_single`, `weightedLatticeGraph_weight_sub_single`,
  `weightedDeg_weightedLatticeGraph`, `isNormalized_weightedLatticeGraph`.
- **Translation and reflection invariance**: `weightedLatticeGraph_weight_translate`,
  `transitionProb_weightedLatticeGraph_translate`, `heatKernel_weightedLatticeGraph_translate`,
  `transitionProb_weightedLatticeGraph_zero_sub`, `transitionProb_weightedLatticeGraph_zero_abs`,
  `transitionProb_weightedLatticeGraph_symm`, `heatKernel_weightedLatticeGraph_symm`,
  `transitionProb_weightedLatticeGraph_comm`.
- **Explicit formulas for $p_n^{\mathbb{Z}^d}$ and $q_n^{\mathbb{Z}^d}$**:
  `transitionProb_weightedLatticeGraph_eq_nat`, `transitionProb_weightedLatticeGraph_eq`,
  `heatKernel_weightedLatticeGraph_eq_nat`, `heatKernel_weightedLatticeGraph_eq`.

## Source correspondence

Corresponds to the first half of Section 3 of `weighted-discrete-tori-2026-0425.tex`
(`arXiv:2604.23302v1`, lines 519–570):
- Weighted integer lattice $(\mathbb{Z}^d, m, w)$ and normalization (lines 519–525):
  `sigmaWeight`, `weightedLatticeGraph`, `weightedDeg_weightedLatticeGraph`,
  `isNormalized_weightedLatticeGraph`.
- Translation and coordinate-reflection invariance (`\label{eq-p-Zd-sym}`, lines 526–533):
  `transitionProb_weightedLatticeGraph_translate`, `heatKernel_weightedLatticeGraph_translate`,
  `transitionProb_weightedLatticeGraph_symm`.
- Explicit transition probability and heat kernel formulas (Theorem 3.1, lines 535–570):
  `transitionProb_weightedLatticeGraph_eq_nat`, `transitionProb_weightedLatticeGraph_eq`,
  `heatKernel_weightedLatticeGraph_eq_nat`, `heatKernel_weightedLatticeGraph_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Nat

namespace Papers.arxiv_2604_23302

/-! ### Weighted Integer Lattice $(\mathbb{Z}^d, m, w)$ -/

section LatticeGraph

private lemma add_single_injective {d : ℕ} (x : Fin d → ℤ) :
    Function.Injective (fun i : Fin d ↦ x + Pi.single i 1) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
  omega

private lemma sub_single_injective {d : ℕ} (x : Fin d → ℤ) :
    Function.Injective (fun i : Fin d ↦ x - Pi.single i 1) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
  omega

private lemma disjoint_image_add_sub_single {d : ℕ} (x : Fin d → ℤ) :
    Disjoint (Finset.univ.image fun i : Fin d ↦ x + Pi.single i 1)
      (Finset.univ.image fun i : Fin d ↦ x - Pi.single i 1) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rcases Finset.mem_image.mp hy1 with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨j, _, hj⟩
  have hi := congrFun hj i
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hi
    omega
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
    omega

/-- Summing a function over the neighbors of $x$ in `SimpleGraph.intLatticeGraph d` splits into
sums over $x + e_i$ and $x - e_i$. -/
theorem sum_neighborFinset_intLatticeGraph {d : ℕ} {M : Type*} [AddCommMonoid M]
    (x : Fin d → ℤ) (f : (Fin d → ℤ) → M) :
    ∑ y ∈ (SimpleGraph.intLatticeGraph d).neighborFinset x, f y =
      (∑ i : Fin d, f (x + Pi.single i 1)) + ∑ i : Fin d, f (x - Pi.single i 1) := by
  rw [SimpleGraph.intLatticeGraph_neighborFinset, SimpleGraph.intLatticeNeighbors_def]
  simp_rw [Combinatorics.Grid.intAxisPoint_def]
  rw [Finset.sum_union (disjoint_image_add_sub_single x),
    Finset.sum_image (fun i _ j _ hij ↦ add_single_injective x hij),
    Finset.sum_image (fun i _ j _ hij ↦ sub_single_injective x hij)]

/-- Total vertex measure $\sigma = 2 \sum_{i=1}^d w_i$ on the weighted integer lattice. -/
def sigmaWeight {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  2 * ∑ i : Fin d, w i

/-- Unfolding equation for `sigmaWeight`. -/
theorem sigmaWeight_def {d : ℕ} (w : Fin d → ℝ) :
    sigmaWeight w = 2 * ∑ i : Fin d, w i :=
  rfl

/-- Strict positivity of `sigmaWeight w` when $d > 0$ and all coordinate weights $w_i$ are
strictly positive. -/
theorem sigmaWeight_pos {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ i : Fin d, 0 < w i) :
    0 < sigmaWeight w := by
  rw [sigmaWeight_def]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact mul_pos two_pos (Finset.sum_pos (fun i _ ↦ hw i) hne)

/-- Non-vanishing of `sigmaWeight w` when $d > 0$ and all coordinate weights $w_i$ are
strictly positive. -/
theorem sigmaWeight_ne_zero {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ i : Fin d, 0 < w i) :
    sigmaWeight w ≠ 0 :=
  (sigmaWeight_pos hd hw).ne'

private lemma sum_ite_eq_add_single {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℤ) (i : Fin d) :
    (∑ j : Fin d, if x j = (x + (Pi.single i 1 : Fin d → ℤ)) j then (0 : ℝ) else w j) = w i := by
  rw [Finset.sum_eq_single i]
  · have hne : x i ≠ (x + (Pi.single i 1 : Fin d → ℤ)) i := by
      rw [Pi.add_apply, Pi.single_eq_same]
      omega
    rw [ite_eq_right hne]
  · intro j _ hij
    have heq : x j = (x + (Pi.single i 1 : Fin d → ℤ)) j := by
      rw [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
    rw [ite_eq_left heq]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma sum_ite_eq_sub_single {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℤ) (i : Fin d) :
    (∑ j : Fin d, if x j = (x - (Pi.single i 1 : Fin d → ℤ)) j then (0 : ℝ) else w j) = w i := by
  rw [Finset.sum_eq_single i]
  · have hne : x i ≠ (x - (Pi.single i 1 : Fin d → ℤ)) i := by
      rw [Pi.sub_apply, Pi.single_eq_same]
      omega
    rw [ite_eq_right hne]
  · intro j _ hij
    have heq : x j = (x - (Pi.single i 1 : Fin d → ℤ)) j := by
      rw [Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]
    rw [ite_eq_left heq]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The weighted integer lattice graph $(\mathbb{Z}^d, m, w)$ for $d > 0$ and coordinate weights
$w \in \mathbb{R}_{>0}^d$, with underlying graph `SimpleGraph.intLatticeGraph d`, constant vertex
measure $m_x = \sigma = 2 \sum_{i=1}^d w_i$, and edge weight $w_{\{x, x \pm e_i\}} = w_i$. -/
def weightedLatticeGraph (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) : WeightedSimpleGraph (Fin d → ℤ) where
  graph := SimpleGraph.intLatticeGraph d
  vertexMeasure _ := sigmaWeight w
  vertexMeasure_pos _ := sigmaWeight_pos hd hw
  edgeWeight e :=
    Sym2.lift (β := ℝ) ⟨fun x y ↦ ∑ i : Fin d, if x i = y i then 0 else w i,
      fun x y ↦ Finset.sum_congr rfl fun i _ ↦ by simp only [eq_comm]⟩ e.1
  edgeWeight_pos e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (SimpleGraph.intLatticeGraph d).Adj x y := he
      change 0 < ∑ i : Fin d, if x i = y i then (0 : ℝ) else w i
      have hmem := SimpleGraph.mem_intLatticeNeighbors.mpr hadj
      rw [SimpleGraph.intLatticeNeighbors_def, Finset.mem_union, Finset.mem_image,
        Finset.mem_image] at hmem
      simp_rw [Combinatorics.Grid.intAxisPoint_def] at hmem
      rcases hmem with ⟨i, _, h⟩ | ⟨i, _, h⟩ <;> rw [← h]
      · rw [sum_ite_eq_add_single]
        exact hw i
      · rw [sum_ite_eq_sub_single]
        exact hw i

/-- Decidability of adjacency in `(weightedLatticeGraph d hd w hw).graph`. -/
instance instDecidableRelWeightedLatticeGraphAdj (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    DecidableRel (weightedLatticeGraph d hd w hw).graph.Adj :=
  SimpleGraph.instDecidableRelIntLatticeGraphAdj d

/-- Local finiteness of `(weightedLatticeGraph d hd w hw).graph`. -/
instance instLocallyFiniteWeightedLatticeGraph (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    (weightedLatticeGraph d hd w hw).graph.LocallyFinite :=
  fun x ↦ SimpleGraph.instFintypeIntLatticeGraphNeighborSet d x

/-- The underlying simple graph of `weightedLatticeGraph` is `SimpleGraph.intLatticeGraph d`. -/
@[simp, grind =]
theorem weightedLatticeGraph_graph (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    (weightedLatticeGraph d hd w hw).graph = SimpleGraph.intLatticeGraph d :=
  rfl

/-- The vertex measure of `weightedLatticeGraph` is constantly `sigmaWeight w`. -/
@[simp, grind =]
theorem weightedLatticeGraph_vertexMeasure (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (x : Fin d → ℤ) :
    (weightedLatticeGraph d hd w hw).vertexMeasure x = sigmaWeight w :=
  rfl

private lemma weightedLatticeGraph_weight_of_adj {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) {x y : Fin d → ℤ}
    (h : (SimpleGraph.intLatticeGraph d).Adj x y) :
    (weightedLatticeGraph d hd w hw).weight x y =
      ∑ i : Fin d, if x i = y i then (0 : ℝ) else w i := by
  rw [(weightedLatticeGraph d hd w hw).weight_of_adj h]
  rfl

private lemma weightedLatticeGraph_adj_add_single (d : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (SimpleGraph.intLatticeGraph d).Adj x (x + Pi.single i 1) := by
  rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
  exact Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
      congrArg (x + ·) (Combinatorics.Grid.intAxisPoint_def d i 1)⟩)

private lemma weightedLatticeGraph_adj_sub_single (d : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (SimpleGraph.intLatticeGraph d).Adj x (x - Pi.single i 1) := by
  rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
      congrArg (x - ·) (Combinatorics.Grid.intAxisPoint_def d i 1)⟩)

/-- Edge weight of $\{x, x + e_i\}$ in `weightedLatticeGraph` equals $w_i$. -/
@[simp, grind =]
theorem weightedLatticeGraph_weight_add_single (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (x : Fin d → ℤ) (i : Fin d) :
    (weightedLatticeGraph d hd w hw).weight x (x + Pi.single i 1) = w i := by
  rw [weightedLatticeGraph_weight_of_adj hd w hw (weightedLatticeGraph_adj_add_single d x i)]
  exact sum_ite_eq_add_single w x i

/-- Edge weight of $\{x, x - e_i\}$ in `weightedLatticeGraph` equals $w_i$. -/
@[simp, grind =]
theorem weightedLatticeGraph_weight_sub_single (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (x : Fin d → ℤ) (i : Fin d) :
    (weightedLatticeGraph d hd w hw).weight x (x - Pi.single i 1) = w i := by
  rw [weightedLatticeGraph_weight_of_adj hd w hw (weightedLatticeGraph_adj_sub_single d x i)]
  exact sum_ite_eq_sub_single w x i

/-- Every vertex of `weightedLatticeGraph` has weighted degree equal to $1$. -/
@[simp, grind =]
theorem weightedDeg_weightedLatticeGraph (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (x : Fin d → ℤ) :
    weightedDeg (weightedLatticeGraph d hd w hw) x = 1 := by
  rw [weightedDeg_def, weightedLatticeGraph_vertexMeasure]
  change (1 / sigmaWeight w) *
    ∑ y ∈ (SimpleGraph.intLatticeGraph d).neighborFinset x,
      (weightedLatticeGraph d hd w hw).weight x y = 1
  rw [sum_neighborFinset_intLatticeGraph]
  simp_rw [weightedLatticeGraph_weight_add_single, weightedLatticeGraph_weight_sub_single]
  have hsig : sigmaWeight w ≠ 0 := sigmaWeight_ne_zero hd hw
  rw [sigmaWeight_def] at hsig ⊢
  have hsum : ∑ i : Fin d, w i ≠ 0 := fun h0 ↦ hsig (by rw [h0, mul_zero])
  field_simp
  ring

/-- The weighted integer lattice $(\mathbb{Z}^d, m, w)$ is a normalized weighted graph. -/
theorem isNormalized_weightedLatticeGraph (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    IsNormalized (weightedLatticeGraph d hd w hw) :=
  weightedDeg_weightedLatticeGraph d hd w hw

end LatticeGraph

/-! ### Translation and Reflection Invariance -/

section Invariance

private lemma transitionProb_weightedLatticeGraph_equiv_eq {d : ℕ} {hd : 0 < d} {w : Fin d → ℝ}
    {hw : ∀ i : Fin d, 0 < w i} (e : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (he : ∀ x y,
      (weightedLatticeGraph d hd w hw).weight (e x) (e y) =
        (weightedLatticeGraph d hd w hw).weight x y)
    (n : ℕ) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n (e x) (e y) =
      transitionProb (weightedLatticeGraph d hd w hw) n x y := by
  let G := weightedLatticeGraph d hd w hw
  have hnorm : IsNormalized G := isNormalized_weightedLatticeGraph d hd w hw
  have hone : ∀ u v, transitionProbOne G (e u) (e v) = transitionProbOne G u v := by
    intro u v
    rw [transitionProbOne_of_isNormalized G hnorm, transitionProbOne_of_isNormalized G hnorm,
      weightedLatticeGraph_vertexMeasure, weightedLatticeGraph_vertexMeasure, he u v]
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy
      rw [transitionProb_zero_self, transitionProb_zero_self]
    · have hexy : e x ≠ e y := fun h ↦ hxy (e.injective h)
      rw [transitionProb_zero_of_ne G hexy, transitionProb_zero_of_ne G hxy]
  | succ n ih =>
    rw [transitionProb_succ, transitionProb_succ, ← e.tsum_eq]
    refine tsum_congr fun z ↦ ?_
    rw [ih x z, hone z y]

/-- Translation invariance of edge weights on `weightedLatticeGraph`:
$w_{\{x+z, y+z\}} = w_{\{x, y\}}$. -/
theorem weightedLatticeGraph_weight_translate {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (z x y : Fin d → ℤ) :
    (weightedLatticeGraph d hd w hw).weight (x + z) (y + z) =
      (weightedLatticeGraph d hd w hw).weight x y := by
  let G := weightedLatticeGraph d hd w hw
  have hadj : (SimpleGraph.intLatticeGraph d).Adj (x + z) (y + z) ↔
      (SimpleGraph.intLatticeGraph d).Adj x y :=
    (SimpleGraph.intLatticeTranslateIso z).map_rel_iff
  by_cases h : (SimpleGraph.intLatticeGraph d).Adj x y
  · have h' : (SimpleGraph.intLatticeGraph d).Adj (x + z) (y + z) := hadj.mpr h
    rw [weightedLatticeGraph_weight_of_adj hd w hw h',
      weightedLatticeGraph_weight_of_adj hd w hw h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxy : x i = y i <;> simp [hxy]
  · have h' : ¬(SimpleGraph.intLatticeGraph d).Adj (x + z) (y + z) := fun hxz ↦ h (hadj.mp hxz)
    rw [G.weight_of_not_adj h', G.weight_of_not_adj h]

/-- Translation invariance of $n$-step transition probabilities on $(\mathbb{Z}^d, m, w)$:
$p_n^{\mathbb{Z}^d}(x + z, y + z) = p_n^{\mathbb{Z}^d}(x, y)$. -/
theorem transitionProb_weightedLatticeGraph_translate (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y z : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n (x + z) (y + z) =
      transitionProb (weightedLatticeGraph d hd w hw) n x y :=
  transitionProb_weightedLatticeGraph_equiv_eq (SimpleGraph.intLatticeTranslateIso z).toEquiv
    (fun u v ↦ weightedLatticeGraph_weight_translate hd w hw z u v) n x y

/-- Translation invariance of the discrete-time heat kernel on $(\mathbb{Z}^d, m, w)$:
$q_n^{\mathbb{Z}^d}(x + z, y + z) = q_n^{\mathbb{Z}^d}(x, y)$. -/
theorem heatKernel_weightedLatticeGraph_translate (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y z : Fin d → ℤ) :
    heatKernel (weightedLatticeGraph d hd w hw) n (x + z) (y + z) =
      heatKernel (weightedLatticeGraph d hd w hw) n x y := by
  rw [heatKernel_eq_transitionProb_div, heatKernel_eq_transitionProb_div,
    weightedLatticeGraph_vertexMeasure, weightedLatticeGraph_vertexMeasure,
    transitionProb_weightedLatticeGraph_translate]

private lemma weight_weightedLatticeGraph_flipCoord {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (k : Fin d) (x y : Fin d → ℤ) :
    (weightedLatticeGraph d hd w hw).weight
        (SimpleGraph.intLatticeFlipCoordIso k x) (SimpleGraph.intLatticeFlipCoordIso k y) =
      (weightedLatticeGraph d hd w hw).weight x y := by
  let G := weightedLatticeGraph d hd w hw
  have hadj : (SimpleGraph.intLatticeGraph d).Adj (SimpleGraph.intLatticeFlipCoordIso k x)
      (SimpleGraph.intLatticeFlipCoordIso k y) ↔ (SimpleGraph.intLatticeGraph d).Adj x y :=
    (SimpleGraph.intLatticeFlipCoordIso k).map_rel_iff
  by_cases h : (SimpleGraph.intLatticeGraph d).Adj x y
  · have h' := hadj.mpr h
    rw [weightedLatticeGraph_weight_of_adj hd w hw h',
      weightedLatticeGraph_weight_of_adj hd w hw h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SimpleGraph.intLatticeFlipCoordIso_apply, SimpleGraph.intLatticeFlipCoordIso_apply]
    by_cases hj : j = k
    · have hneg : -x k = -y k ↔ x k = y k := neg_inj
      simp [hj, hneg]
    · simp [hj]
  · have h' : ¬(SimpleGraph.intLatticeGraph d).Adj (SimpleGraph.intLatticeFlipCoordIso k x)
        (SimpleGraph.intLatticeFlipCoordIso k y) := fun hxy ↦ h (hadj.mp hxy)
    rw [G.weight_of_not_adj h', G.weight_of_not_adj h]

private lemma transitionProb_weightedLatticeGraph_flipCoord {d : ℕ} (hd : 0 < d)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (k : Fin d) (n : ℕ) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n
        (SimpleGraph.intLatticeFlipCoordIso k x) (SimpleGraph.intLatticeFlipCoordIso k y) =
      transitionProb (weightedLatticeGraph d hd w hw) n x y :=
  transitionProb_weightedLatticeGraph_equiv_eq (SimpleGraph.intLatticeFlipCoordIso k).toEquiv
    (weight_weightedLatticeGraph_flipCoord hd w hw k) n x y

private lemma transitionProb_weightedLatticeGraph_abs_finset {d : ℕ} (hd : 0 < d)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (s : Finset (Fin d)) (n : ℕ)
    (x : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n 0 x =
      transitionProb (weightedLatticeGraph d hd w hw) n 0
        (fun i ↦ if i ∈ s then ((x i).natAbs : ℤ) else x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [ih]
    let u : Fin d → ℤ := fun i ↦ if i ∈ s then ((x i).natAbs : ℤ) else x i
    let v : Fin d → ℤ := fun i ↦ if i ∈ insert k s then ((x i).natAbs : ℤ) else x i
    change transitionProb (weightedLatticeGraph d hd w hw) n 0 u =
      transitionProb (weightedLatticeGraph d hd w hw) n 0 v
    by_cases hkx : 0 ≤ x k
    · have huv : u = v := by
        ext i
        by_cases hi : i = k
        · subst hi
          dsimp only [u, v]
          rw [ite_eq_right hk, ite_eq_left (Finset.mem_insert_self _ _)]
          exact (Int.natAbs_of_nonneg hkx).symm
        · simp only [u, v, Finset.mem_insert, hi, false_or]
      exact congrArg (transitionProb (weightedLatticeGraph d hd w hw) n 0) huv
    · have h0 : SimpleGraph.intLatticeFlipCoordIso k 0 = 0 := by
        ext i
        simp only [SimpleGraph.intLatticeFlipCoordIso_apply, Pi.zero_apply, neg_zero, ite_self]
      have hv : SimpleGraph.intLatticeFlipCoordIso k u = v := by
        ext i
        by_cases hi : i = k
        · subst hi
          dsimp only [u, v]
          rw [SimpleGraph.intLatticeFlipCoordIso_apply, ite_eq_left rfl, ite_eq_right hk,
            ite_eq_left (Finset.mem_insert_self _ _)]
          exact (Int.ofNat_natAbs_of_nonpos (Int.lt_of_not_ge hkx).le).symm
        · rw [SimpleGraph.intLatticeFlipCoordIso_apply, ite_eq_right hi]
          simp only [u, v, Finset.mem_insert, hi, false_or]
      have hflip := transitionProb_weightedLatticeGraph_flipCoord hd w hw k n 0 u
      rw [h0, hv] at hflip
      exact hflip.symm

/-- Translation reduction of $n$-step transition probabilities on $(\mathbb{Z}^d, m, w)$ to the
origin: $p_n^{\mathbb{Z}^d}(x, y) = p_n^{\mathbb{Z}^d}(0, y - x)$. -/
theorem transitionProb_weightedLatticeGraph_zero_sub (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n x y =
      transitionProb (weightedLatticeGraph d hd w hw) n 0 (y - x) := by
  have h := transitionProb_weightedLatticeGraph_translate d hd w hw n x y (-x)
  simpa [add_neg_cancel, ← sub_eq_add_neg] using h.symm

/-- Coordinate-reflection reduction of $n$-step transition probabilities on
$(\mathbb{Z}^d, m, w)$ to the nonnegative orthant:
$p_n^{\mathbb{Z}^d}(0, x) = p_n^{\mathbb{Z}^d}(0, \mathrm{abs}(x))$. -/
theorem transitionProb_weightedLatticeGraph_zero_abs (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n 0 x =
      transitionProb (weightedLatticeGraph d hd w hw) n 0 (fun i ↦ ((x i).natAbs : ℤ)) := by
  simpa using transitionProb_weightedLatticeGraph_abs_finset hd w hw Finset.univ n x

/-- Translation and coordinate-reflection invariance of $n$-step transition probabilities on
$(\mathbb{Z}^d, m, w)$:
$p_n^{\mathbb{Z}^d}(x, y) = p_n^{\mathbb{Z}^d}(0, y - x)
  = p_n^{\mathbb{Z}^d}(0, \mathrm{abs}(y - x))$. -/
theorem transitionProb_weightedLatticeGraph_symm (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n x y =
      transitionProb (weightedLatticeGraph d hd w hw) n 0 (y - x) ∧
    transitionProb (weightedLatticeGraph d hd w hw) n 0 (y - x) =
      transitionProb (weightedLatticeGraph d hd w hw) n 0
        (fun i ↦ ((y i - x i).natAbs : ℤ)) :=
  ⟨transitionProb_weightedLatticeGraph_zero_sub d hd w hw n x y,
    transitionProb_weightedLatticeGraph_zero_abs d hd w hw n (y - x)⟩

/-- Translation and coordinate-reflection invariance of the discrete-time heat kernel on
$(\mathbb{Z}^d, m, w)$:
$q_n^{\mathbb{Z}^d}(x, y) = q_n^{\mathbb{Z}^d}(0, y - x)
  = q_n^{\mathbb{Z}^d}(0, \mathrm{abs}(y - x))$. -/
theorem heatKernel_weightedLatticeGraph_symm (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    heatKernel (weightedLatticeGraph d hd w hw) n x y =
      heatKernel (weightedLatticeGraph d hd w hw) n 0 (y - x) ∧
    heatKernel (weightedLatticeGraph d hd w hw) n 0 (y - x) =
      heatKernel (weightedLatticeGraph d hd w hw) n 0
        (fun i ↦ ((y i - x i).natAbs : ℤ)) := by
  have h := transitionProb_weightedLatticeGraph_symm d hd w hw n x y
  rw [heatKernel_eq_transitionProb_div, heatKernel_eq_transitionProb_div,
    heatKernel_eq_transitionProb_div, weightedLatticeGraph_vertexMeasure,
    weightedLatticeGraph_vertexMeasure, weightedLatticeGraph_vertexMeasure]
  exact ⟨congrArg (· / sigmaWeight w) h.1, congrArg (· / sigmaWeight w) h.2⟩

/-- Symmetry of $n$-step transition probabilities on $(\mathbb{Z}^d, m, w)$:
$p_n^{\mathbb{Z}^d}(x, y) = p_n^{\mathbb{Z}^d}(y, x)$. -/
theorem transitionProb_weightedLatticeGraph_comm (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n x y =
      transitionProb (weightedLatticeGraph d hd w hw) n y x := by
  have hxy := transitionProb_weightedLatticeGraph_symm d hd w hw n x y
  have hyx := transitionProb_weightedLatticeGraph_symm d hd w hw n y x
  rw [hxy.1, hxy.2, hyx.1, hyx.2]
  congr 1
  ext i
  exact congrArg Nat.cast (by omega)

end Invariance

/-! ### Explicit Formulas for Transition Probabilities and Heat Kernel on $\mathbb{Z}^d$ -/

section ExplicitFormulas

private def latticeStepVec {d : ℕ} : Fin d ⊕ Fin d → (Fin d → ℤ)
  | Sum.inl i => Pi.single i 1
  | Sum.inr i => -Pi.single i 1

private def latticeStepWeight {d : ℕ} (w : Fin d → ℝ) : Fin d ⊕ Fin d → ℝ
  | Sum.inl i => w i
  | Sum.inr i => w i

private noncomputable def latticeStepAlg {d : ℕ} (w : Fin d → ℝ) :
    AddMonoidAlgebra ℝ (Fin d → ℤ) :=
  ∑ a : Fin d ⊕ Fin d, AddMonoidAlgebra.single (latticeStepVec a) (latticeStepWeight w a)

private lemma coeff_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℝ (Fin d → ℤ)) (v : Fin d → ℤ) :
    (∑ i ∈ s, f i).coeff v = ∑ i ∈ s, (f i).coeff v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [ha]

private lemma transitionProb_weightedLatticeGraph_eq_coeff_pow (d : ℕ) (hd : 0 < d)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n x y =
      (1 / sigmaWeight w ^ n) * ((latticeStepAlg w ^ n).coeff (y - x)) := by
  let G := weightedLatticeGraph d hd w hw
  have hnorm : IsNormalized G := isNormalized_weightedLatticeGraph d hd w hw
  have hsig : sigmaWeight w ≠ 0 := sigmaWeight_ne_zero hd hw
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero, one_div, inv_one, one_mul, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single]
    by_cases hxy : x = y
    · subst hxy
      rw [transitionProb_zero_self, sub_self, Finsupp.single_eq_same]
    · have hne : (0 : Fin d → ℤ) ≠ y - x := fun h0 ↦ hxy (sub_eq_zero.mp h0.symm).symm
      rw [transitionProb_zero_of_ne G hxy]
      exact (Finsupp.single_eq_of_ne (b := (1 : ℝ)) hne.symm).symm
  | succ n ih =>
    rw [transitionProb_succ]
    have hsupp : ∀ z ∉ (SimpleGraph.intLatticeGraph d).neighborFinset y,
        transitionProb G n x z * transitionProbOne G z y = 0 := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] at hz
      rw [transitionProbOne_of_isNormalized G hnorm, G.weight_of_not_adj hz, zero_div, mul_zero]
    rw [tsum_eq_sum hsupp, sum_neighborFinset_intLatticeGraph y]
    have hpos : ∀ i : Fin d,
        transitionProb G n x (y + Pi.single i 1) *
          transitionProbOne G (y + Pi.single i 1) y =
          (1 / sigmaWeight w ^ (n + 1)) *
            ((latticeStepAlg w ^ n).coeff ((y - x) - latticeStepVec (Sum.inr i)) *
              latticeStepWeight w (Sum.inr i)) := by
      intro i
      rw [transitionProbOne_of_isNormalized G hnorm, weightedLatticeGraph_vertexMeasure,
        G.weight_symm (y + Pi.single i 1) y, weightedLatticeGraph_weight_add_single,
        ih x (y + Pi.single i 1)]
      have hvec : (y + Pi.single i 1) - x = (y - x) - latticeStepVec (Sum.inr i) := by
        rw [latticeStepVec]
        abel
      rw [hvec, latticeStepWeight, pow_succ]
      field_simp
    have hneg : ∀ i : Fin d,
        transitionProb G n x (y - Pi.single i 1) *
          transitionProbOne G (y - Pi.single i 1) y =
          (1 / sigmaWeight w ^ (n + 1)) *
            ((latticeStepAlg w ^ n).coeff ((y - x) - latticeStepVec (Sum.inl i)) *
              latticeStepWeight w (Sum.inl i)) := by
      intro i
      rw [transitionProbOne_of_isNormalized G hnorm, weightedLatticeGraph_vertexMeasure,
        G.weight_symm (y - Pi.single i 1) y, weightedLatticeGraph_weight_sub_single,
        ih x (y - Pi.single i 1)]
      have hvec : (y - Pi.single i 1) - x = (y - x) - latticeStepVec (Sum.inl i) := by
        rw [latticeStepVec]
        abel
      rw [hvec, latticeStepWeight, pow_succ]
      field_simp
    simp_rw [hpos, hneg, ← Finset.mul_sum]
    have hcoeff : ((latticeStepAlg w ^ (n + 1)).coeff (y - x)) =
        (∑ i : Fin d,
          (latticeStepAlg w ^ n).coeff ((y - x) - latticeStepVec (Sum.inl i)) *
            latticeStepWeight w (Sum.inl i)) +
        (∑ i : Fin d,
          (latticeStepAlg w ^ n).coeff ((y - x) - latticeStepVec (Sum.inr i)) *
            latticeStepWeight w (Sum.inr i)) := by
      rw [pow_succ, latticeStepAlg, Finset.mul_sum, coeff_finset_sum, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · exact AddMonoidAlgebra.coeff_mul_single_apply _ _ _ _
      · exact AddMonoidAlgebra.coeff_mul_single_apply _ _ _ _
    rw [hcoeff, add_comm, ← mul_add]

private lemma sum_smul_latticeStepVec_apply {d : ℕ} (k : Fin d ⊕ Fin d → ℕ) (i : Fin d) :
    (∑ a : Fin d ⊕ Fin d, k a • latticeStepVec a) i =
      (k (Sum.inl i) : ℤ) - (k (Sum.inr i) : ℤ) := by
  rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  have h1 : (∑ j : Fin d, (k (Sum.inl j) • latticeStepVec (Sum.inl j)) i) =
      (k (Sum.inl i) : ℤ) := by
    rw [Finset.sum_eq_single i]
    · simp [latticeStepVec]
    · intro j _ hij
      simp [latticeStepVec, hij]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have h2 : (∑ j : Fin d, (k (Sum.inr j) • latticeStepVec (Sum.inr j)) i) =
      -(k (Sum.inr i) : ℤ) := by
    rw [Finset.sum_eq_single i]
    · simp [latticeStepVec]
    · intro j _ hij
      simp [latticeStepVec, hij]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [h1, h2, ← sub_eq_add_neg]

private lemma coeff_latticeStepAlg_pow_eq_sum {d : ℕ} (w : Fin d → ℝ) (n : ℕ)
    (v : Fin d → ℤ) :
    (latticeStepAlg w ^ n).coeff v =
      ∑ k ∈ (Finset.piAntidiag Finset.univ n).filter
          (fun k ↦ ∑ a : Fin d ⊕ Fin d, k a • latticeStepVec a = v),
        (Nat.multinomial Finset.univ k : ℝ) *
          ∏ a : Fin d ⊕ Fin d, latticeStepWeight w a ^ k a := by
  classical
  rw [latticeStepAlg, Finset.sum_pow_eq_sum_piAntidiag]
  have hterm : ∀ k : Fin d ⊕ Fin d → ℕ,
      (Nat.multinomial Finset.univ k : AddMonoidAlgebra ℝ (Fin d → ℤ)) *
        (∏ a ∈ Finset.univ,
          AddMonoidAlgebra.single (latticeStepVec a) (latticeStepWeight w a) ^ k a) =
      AddMonoidAlgebra.single (∑ a : Fin d ⊕ Fin d, k a • latticeStepVec a)
        ((Nat.multinomial Finset.univ k : ℝ) *
          ∏ a : Fin d ⊕ Fin d, latticeStepWeight w a ^ k a) := by
    intro k
    have hpow : ∀ a : Fin d ⊕ Fin d,
        AddMonoidAlgebra.single (latticeStepVec a) (latticeStepWeight w a) ^ k a =
          AddMonoidAlgebra.single (k a • latticeStepVec a) (latticeStepWeight w a ^ k a) :=
      fun a ↦ AddMonoidAlgebra.single_pow (latticeStepVec a) (latticeStepWeight w a) (k a)
    simp_rw [hpow, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.natCast_def,
      AddMonoidAlgebra.single_mul_single, zero_add]
  simp_rw [hterm]
  rw [coeff_finset_sum]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_filter]

private lemma transitionProb_weightedLatticeGraph_zero_nonneg_eq {d : ℕ} (hd : 0 < d)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (c : Fin d → ℕ) :
    transitionProb (weightedLatticeGraph d hd w hw) n 0 (fun i ↦ (c i : ℤ)) =
      (1 / sigmaWeight w ^ n) *
        ∑ z ∈ simplexTuple d
            (((n : ℚ) - (Combinatorics.Grid.intL1Norm (fun i ↦ (c i : ℤ)) : ℚ)) / 2),
          ((n ! : ℝ) / ((tupleFactorial (c + z) * tupleFactorial z : ℕ) : ℝ)) *
            tuplePow w (c + 2 • z) := by
  let v : Fin d → ℤ := fun i ↦ (c i : ℤ)
  rw [transitionProb_weightedLatticeGraph_eq_coeff_pow d hd w hw n 0 v, sub_zero,
    coeff_latticeStepAlg_pow_eq_sum]
  congr 1
  let S : Finset (Fin d ⊕ Fin d → ℕ) :=
    (Finset.piAntidiag Finset.univ n).filter
      (fun k ↦ ∑ a : Fin d ⊕ Fin d, k a • latticeStepVec a = v)
  let T : Finset (Fin d → ℕ) :=
    simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm v : ℚ)) / 2)
  let φ : (Fin d ⊕ Fin d → ℕ) → (Fin d → ℕ) := fun k i ↦ k (Sum.inr i)
  let ψ : (Fin d → ℕ) → (Fin d ⊕ Fin d → ℕ) := fun z ↦ Sum.elim (fun i ↦ c i + z i) z
  have hinl_eq : ∀ k ∈ S, ∀ i : Fin d, k (Sum.inl i) = c i + k (Sum.inr i) := by
    intro k hk i
    rw [Finset.mem_filter] at hk
    have hi := congrFun hk.2 i
    rw [sum_smul_latticeStepVec_apply] at hi
    change (k (Sum.inl i) : ℤ) - (k (Sum.inr i) : ℤ) = (c i : ℤ) at hi
    omega
  have hl1 : Combinatorics.Grid.intL1Norm v = ∑ i : Fin d, c i := by
    rw [Combinatorics.Grid.intL1Norm_def]
    simp [v]
  have hphi_mem : ∀ k ∈ S, φ k ∈ T := by
    intro k hk
    have hk_mem := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_piAntidiag] at hk_mem
    have hsum_n : ∑ a : Fin d ⊕ Fin d, k a = n := hk_mem.1
    rw [Fintype.sum_sum_type] at hsum_n
    have hsum_inl : ∑ i : Fin d, k (Sum.inl i) = ∑ i : Fin d, (c i + k (Sum.inr i)) :=
      Finset.sum_congr rfl fun i _ ↦ hinl_eq k hk i
    rw [hsum_inl, Finset.sum_add_distrib, ← hl1] at hsum_n
    have hmem : Combinatorics.Grid.intL1Norm v + 2 * (∑ i : Fin d, φ k i) = n := by
      change Combinatorics.Grid.intL1Norm v + 2 * (∑ i : Fin d, k (Sum.inr i)) = n
      omega
    exact (mem_simplexTuple_half_sub_iff (d := d) (n := n) (x := v) (y := φ k)).mpr hmem
  refine Finset.sum_nbij' φ ψ hphi_mem ?_ ?_ ?_ ?_
  · intro z hz
    have hmem := (mem_simplexTuple_half_sub_iff (d := d) (n := n) (x := v) (y := z)).mp hz
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    refine ⟨?_, ?_⟩
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ← hl1]
      omega
    · ext i
      rw [sum_smul_latticeStepVec_apply]
      simp [ψ, v]
  · intro k hk
    ext a
    cases a with
    | inl i => exact (hinl_eq k hk i).symm
    | inr i => rfl
  · intro _ _
    rfl
  · intro k hk
    have h_eq : k = ψ (φ k) := by
      ext a
      cases a with
      | inl i => exact hinl_eq k hk i
      | inr i => rfl
    have hz : φ k ∈ T := hphi_mem k hk
    have hmem := (mem_simplexTuple_half_sub_iff (d := d) (n := n) (x := v) (y := φ k)).mp hz
    have hsum_psi : ∑ a : Fin d ⊕ Fin d, ψ (φ k) a = n := by
      rw [Fintype.sum_sum_type]
      simp only [ψ, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ← hl1]
      omega
    have hprod_fac : (∏ a : Fin d ⊕ Fin d, (ψ (φ k) a)!) =
        tupleFactorial (c + φ k) * tupleFactorial (φ k) := by
      rw [Fintype.prod_sum_type, tupleFactorial_def, tupleFactorial_def]
      simp [ψ]
    have hmult_spec := Nat.multinomial_spec Finset.univ (ψ (φ k))
    rw [hsum_psi, hprod_fac] at hmult_spec
    have hfac_ne : ((tupleFactorial (c + φ k) * tupleFactorial (φ k) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (tupleFactorial_ne_zero _) (tupleFactorial_ne_zero _))
    have hmult_real : (Nat.multinomial Finset.univ (ψ (φ k)) : ℝ) =
        (n ! : ℝ) / ((tupleFactorial (c + φ k) * tupleFactorial (φ k) : ℕ) : ℝ) := by
      refine (eq_div_iff_mul_eq hfac_ne).mpr ?_
      rw [mul_comm]
      exact_mod_cast hmult_spec
    have hprod_w : (∏ a : Fin d ⊕ Fin d, latticeStepWeight w a ^ ψ (φ k) a) =
        tuplePow w (c + 2 • φ k) := by
      rw [Fintype.prod_sum_type, tuplePow_def]
      simp only [ψ, Sum.elim_inl, Sum.elim_inr, latticeStepWeight, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add]
      congr 1
      omega
    conv_lhs => rw [h_eq]
    rw [hmult_real, hprod_w]

/-- Explicit closed-form formula for the $n$-step transition probability on the weighted integer
lattice $(\mathbb{Z}^d, m, w)$ for all $n \ge 0$ and $x, y \in \mathbb{Z}^d$, expressing
$p_n^{\mathbb{Z}^d}(x, y)$ as a weighted multinomial sum over $\mathscr{P}((n - |y - x|) / 2, d)$.
-/
theorem transitionProb_weightedLatticeGraph_eq_nat (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n x y =
      (1 / sigmaWeight w ^ n) *
        ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y - x) : ℚ)) / 2),
          ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y - x) + z) *
            tupleFactorial z : ℕ) : ℝ)) *
            tuplePow w (intAbsTuple (y - x) + 2 • z) := by
  have hsymm := transitionProb_weightedLatticeGraph_symm d hd w hw n x y
  rw [hsymm.1, hsymm.2]
  have hnonneg := transitionProb_weightedLatticeGraph_zero_nonneg_eq hd w hw n
    (intAbsTuple (y - x))
  have habs_eq : (fun i : Fin d ↦ ((intAbsTuple (y - x) i : ℕ) : ℤ)) =
      fun i : Fin d ↦ ((y i - x i).natAbs : ℤ) := rfl
  have hl1_eq : Combinatorics.Grid.intL1Norm (fun i : Fin d ↦ ((y i - x i).natAbs : ℤ)) =
      Combinatorics.Grid.intL1Norm (y - x) := by
    rw [Combinatorics.Grid.intL1Norm_def, Combinatorics.Grid.intL1Norm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.natAbs_natCast, Pi.sub_apply]
  rw [habs_eq, hl1_eq] at hnonneg
  exact hnonneg

/-- Explicit closed-form formula for the $n$-step transition probability on the weighted integer
lattice $(\mathbb{Z}^d, m, w)$ for all $n \ge 1$ and $x, y \in \mathbb{Z}^d$. -/
theorem transitionProb_weightedLatticeGraph_eq (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (hn : 1 ≤ n) (x y : Fin d → ℤ) :
    transitionProb (weightedLatticeGraph d hd w hw) n x y =
      (1 / sigmaWeight w ^ n) *
        ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y - x) : ℚ)) / 2),
          ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y - x) + z) *
            tupleFactorial z : ℕ) : ℝ)) *
            tuplePow w (intAbsTuple (y - x) + 2 • z) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => exact transitionProb_weightedLatticeGraph_eq_nat d hd w hw (m + 1) x y

/-- Explicit closed-form formula for the discrete-time heat kernel on the weighted integer
lattice $(\mathbb{Z}^d, m, w)$ for all $n \ge 0$ and $x, y \in \mathbb{Z}^d$, expressing
$q_n^{\mathbb{Z}^d}(x, y)$ as $\sigma^{-(n+1)}$ times the weighted multinomial sum over
$\mathscr{P}((n - |y - x|) / 2, d)$. -/
theorem heatKernel_weightedLatticeGraph_eq_nat (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    heatKernel (weightedLatticeGraph d hd w hw) n x y =
      (1 / sigmaWeight w ^ (n + 1)) *
        ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y - x) : ℚ)) / 2),
          ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y - x) + z) *
            tupleFactorial z : ℕ) : ℝ)) *
            tuplePow w (intAbsTuple (y - x) + 2 • z) := by
  rw [heatKernel_eq_transitionProb_div, weightedLatticeGraph_vertexMeasure,
    transitionProb_weightedLatticeGraph_eq_nat]
  have hsig : sigmaWeight w ≠ 0 := sigmaWeight_ne_zero hd hw
  rw [pow_succ]
  field_simp

/-- Explicit closed-form formula for the discrete-time heat kernel on the weighted integer
lattice $(\mathbb{Z}^d, m, w)$ for all $n \ge 1$ and $x, y \in \mathbb{Z}^d$. -/
theorem heatKernel_weightedLatticeGraph_eq (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (hn : 1 ≤ n) (x y : Fin d → ℤ) :
    heatKernel (weightedLatticeGraph d hd w hw) n x y =
      (1 / sigmaWeight w ^ (n + 1)) *
        ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y - x) : ℚ)) / 2),
          ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y - x) + z) *
            tupleFactorial z : ℕ) : ℝ)) *
            tuplePow w (intAbsTuple (y - x) + 2 • z) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => exact heatKernel_weightedLatticeGraph_eq_nat d hd w hw (m + 1) x y

end ExplicitFormulas

/-! ### Benchmark Witness on Non-Uniform $\mathbb{Z}^2$ -/

section BenchmarkWitness

private def benchWeights : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

private lemma benchWeights_pos (i : Fin 2) : 0 < benchWeights i := by
  fin_cases i <;> norm_num [benchWeights]

private abbrev benchLattice : WeightedSimpleGraph (Fin 2 → ℤ) :=
  weightedLatticeGraph 2 (by decide) benchWeights benchWeights_pos

private lemma benchLattice_sigma : sigmaWeight benchWeights = 6 := by
  simp [sigmaWeight, Fin.sum_univ_two, benchWeights]
  norm_num

private lemma benchLattice_normalized (x : Fin 2 → ℤ) : weightedDeg benchLattice x = 1 :=
  weightedDeg_weightedLatticeGraph 2 (by decide) benchWeights benchWeights_pos x

end BenchmarkWitness

end Papers.arxiv_2604_23302

end
