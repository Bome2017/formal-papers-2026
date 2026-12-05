module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.LoopHomology

import Mathlib.Tactic.Abel

/-!
# Cut-Face Sign Conventions and Concrete 3D Frame Loop-Decomposition Benchmarks

This module formalizes the cut-face sign convention on non-tree release cuts and two concrete 3D
frame loop-decomposition benchmarks under standard Lean axioms, following Allan McRobie, *A
Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology of loops*
(`arXiv:2603.12093`):

1. **Cut-face sign convention**: the two opposing faces `CutFace` revealed when a non-tree
   structural bar is cut, opposite loop orientations on opposing faces (`cutFaceLoop_opposite`),
   self-equilibration (`cutFaceLoop_add_opposite`), unique basis-loop passage through each non-tree
   cut (`existsUnique_signedFundamentalLoop_mem_support`), and the signed cycle basis
   `signedFundamentalLoopBasis` for any positive-face sign assignment `σ`.
2. **Explicit endpoint multigraph constructor**: `ofEndpoints` and `canonicalOrientation` building
   a frame multigraph `Graph V E` and bar orientation directly from endpoint maps
   `tail, head : E → V` while preserving parallel bars.
3. **6-node, 10-bar multigraph 3D frame benchmark (Fig. 1a–b)**: `fig1Graph`, `fig1Orientation`,
   parallel bars `g, j : p → q` (`fig1Graph_not_simple`), and the 5-bar spanning tree
   `fig1SpanningTree` (`{a, c, f, g, h}`), verifying boundary evaluation, vertex-disjoint bar
   chains, closed-walk cycles `t = a + b + c` and `u = a + 2b + c - d - f`, all five fundamental
   basis loops, basis expansion, and cycle rank `5`.
4. **6-node, 9-bar triangular prism 3D frame loop-decomposition benchmark (Fig. 3)**: `fig3Graph`,
   `fig3Orientation`, and the 5-bar spanning tree `fig3SpanningTree` (`{a, b, f, i, k}`), verifying
   the decomposition of a 6-node, 9-bar 3D frame into `9 - 6 + 1 = 4` independent fundamental basis
   loops indexed by the four non-tree chords `{c, g, h, j}`, together with single-loop chord
   evaluation and multi-loop superposition on all five spanning-tree bars (`{f, a, b, i, k}`).

## Main declarations

* `Papers.arxiv_2603_12093.CutFace`, `Papers.arxiv_2603_12093.cutFaceLoop`,
  `Papers.arxiv_2603_12093.signedFundamentalLoop`,
  `Papers.arxiv_2603_12093.existsUnique_signedFundamentalLoop_mem_support`,
  `Papers.arxiv_2603_12093.signedFundamentalLoopBasis`
* `Papers.arxiv_2603_12093.ofEndpoints`, `Papers.arxiv_2603_12093.canonicalOrientation`
* `Papers.arxiv_2603_12093.Fig1Node`, `Papers.arxiv_2603_12093.Fig1Bar`,
  `Papers.arxiv_2603_12093.fig1Graph`, `Papers.arxiv_2603_12093.fig1Graph_not_simple`,
  `Papers.arxiv_2603_12093.fig1Orientation`, `Papers.arxiv_2603_12093.fig1SpanningTree`,
  `Papers.arxiv_2603_12093.fig1_fundamentalLoop_d`,
  `Papers.arxiv_2603_12093.fig1_fundamentalLoop_i`,
  `Papers.arxiv_2603_12093.fig1_fundamentalLoop_j`,
  `Papers.arxiv_2603_12093.fig1_fundamentalLoop_k`,
  `Papers.arxiv_2603_12093.fig1_cycle_u_basis_expansion`
* `Papers.arxiv_2603_12093.Fig3Bar`, `Papers.arxiv_2603_12093.fig3Graph`,
  `Papers.arxiv_2603_12093.fig3Orientation`, `Papers.arxiv_2603_12093.fig3SpanningTree`,
  `Papers.arxiv_2603_12093.fig3_finrank_integralLoopCycles`,
  `Papers.arxiv_2603_12093.fig3_fundamentalLoop_c`,
  `Papers.arxiv_2603_12093.fig3_fundamentalLoop_g`,
  `Papers.arxiv_2603_12093.fig3_fundamentalLoop_h`,
  `Papers.arxiv_2603_12093.fig3_fundamentalLoop_j`,
  `Papers.arxiv_2603_12093.fig3_cycle_apply_treeBar_f`,
  `Papers.arxiv_2603_12093.fig3_cycle_apply_treeBar_a`

## Source correspondence

Source file: `main.tex`:

* §2.3 (lines 182–194, Fig. 4): `CutFace`, `cutFaceLoop`, `cutFaceLoop_opposite`,
  `cutFaceLoop_add_opposite`, `signedFundamentalLoop`,
  `existsUnique_signedFundamentalLoop_mem_support`, `signedFundamentalLoopBasis`.
* §2 (lines 74–107, Fig. 1a–b): `Fig1Node`, `Fig1Bar`, `fig1Graph`, `fig1Graph_not_simple`,
  `fig1Orientation`, `fig1SpanningTree`, `fig1_frameBoundary_a`, `fig1_a_d_vertex_disjoint`,
  `fig1_cycle_t_mem`, `fig1_cycle_u_mem`, `fig1_walkU_walkChain_eq_u`, `fig1_fundamentalLoop_d`,
  `fig1_fundamentalLoop_b`, `fig1_fundamentalLoop_i`, `fig1_fundamentalLoop_j`,
  `fig1_fundamentalLoop_k`, `fig1_cycle_u_basis_expansion`, `fig1_finrank_integralLoopCycles`.
* §2.1 (lines 120–145, Fig. 3): `Fig3Bar`, `fig3Graph`, `fig3Orientation`, `fig3SpanningTree`,
  `fig3_ncard_vertexSet`, `fig3_ncard_edgeSet`, `fig3_ncard_spanningTree_edgeSet`,
  `fig3_natCard_chords`, `fig3_finrank_integralLoopCycles`, `fig3_fundamentalLoop_c`,
  `fig3_fundamentalLoop_g`, `fig3_fundamentalLoop_h`, `fig3_fundamentalLoop_j`,
  `fig3_cycle_apply_treeBar_f`, `fig3_cycle_apply_treeBar_a`, `fig3_cycle_apply_treeBar_b`,
  `fig3_cycle_apply_treeBar_i`, `fig3_cycle_apply_treeBar_k`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2603_12093

/-! ### 1. Cut-Face Sign Convention on Non-Tree Bars -/

section CutSignConvention

variable {V E : Type*}

/-- The two opposing faces revealed when an imaginary cut is made along a non-tree structural bar:
`pos` denotes the face whose outward circulation aligns with the bar's chosen direction `o`, and
`neg` denotes the opposing face. -/
inductive CutFace : Type
  | pos : CutFace
  | neg : CutFace
  deriving DecidableEq, Repr

instance : Fintype CutFace where
  elems := ⟨([CutFace.pos, CutFace.neg] : List CutFace), by decide⟩
  complete f := by cases f <;> simp

namespace CutFace

/-- The opposing face across a bar cut (`pos ↔ neg`). -/
@[expose] def opposite : CutFace → CutFace
  | .pos => .neg
  | .neg => .pos

@[simp] theorem opposite_pos : opposite .pos = .neg := by rfl
@[simp] theorem opposite_neg : opposite .neg = .pos := by rfl

@[simp]
theorem opposite_opposite (f : CutFace) : f.opposite.opposite = f := by cases f <;> rfl

theorem opposite_ne_self (f : CutFace) : f.opposite ≠ f := by cases f <;> decide

@[simp]
theorem card_cutFace : Fintype.card CutFace = 2 := by decide

/-- Unit sign `±1 ∈ ℤˣ` associated with selecting `f` as the positive cut face. -/
@[expose] def toUnit : CutFace → ℤˣ
  | .pos => 1
  | .neg => -1

@[simp] theorem toUnit_pos : toUnit .pos = 1 := by rfl
@[simp] theorem toUnit_neg : toUnit .neg = -1 := by rfl

@[simp]
theorem toUnit_opposite (f : CutFace) : f.opposite.toUnit = -f.toUnit := by cases f <;> rfl

/-- Canonical equivalence between the two cut faces and integer units `ℤˣ = {1, -1}`. -/
def equivIntUnits : CutFace ≃ ℤˣ where
  toFun := toUnit
  invFun u := if u = 1 then .pos else .neg
  left_inv f := by cases f <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

end CutFace

/-- Oriented fundamental loop determined by selecting face `f` as positive at non-tree bar `e`. -/
noncomputable def cutFaceLoop {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) (f : CutFace) : loopCycleSubmodule o R :=
  (f.toUnit : ℤ) • fundamentalLoop o hT R e

@[simp]
theorem cutFaceLoop_pos {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    cutFaceLoop o hT R e .pos = fundamentalLoop o hT R e := by simp [cutFaceLoop]

@[simp]
theorem cutFaceLoop_neg {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    cutFaceLoop o hT R e .neg = -fundamentalLoop o hT R e := by
  rw [cutFaceLoop, CutFace.toUnit_neg, Units.val_neg, Units.val_one]
  exact neg_one_zsmul (fundamentalLoop o hT R e)

/-- **Opposing cut faces induce opposite loop orientations**: switching to `f.opposite` negates the
fundamental loop passing through the cut. -/
@[simp]
theorem cutFaceLoop_opposite {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) (f : CutFace) :
    cutFaceLoop o hT R e f.opposite = -cutFaceLoop o hT R e f := by
  cases f
  · simp
  · rw [CutFace.opposite_neg, cutFaceLoop_pos, cutFaceLoop_neg]
    exact (neg_neg (fundamentalLoop o hT R e)).symm

/-- **Self-equilibration of opposing cut faces**: their oriented loops sum to zero. -/
theorem cutFaceLoop_add_opposite {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) (f : CutFace) :
    cutFaceLoop o hT R e f + cutFaceLoop o hT R e f.opposite = 0 := by
  rw [cutFaceLoop_opposite]
  exact add_neg_cancel (cutFaceLoop o hT R e f)

/-- Signed fundamental loop for a positive-face sign choice `σ : {e // e.1 ∉ E(T)} → ℤˣ`. -/
noncomputable def signedFundamentalLoop {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ)
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) : loopCycleSubmodule o R :=
  (σ e : ℤ) • fundamentalLoop o hT R e

/-- Unfolding identity for `signedFundamentalLoop`. -/
theorem signedFundamentalLoop_def {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    signedFundamentalLoop o hT R σ e = (σ e : ℤ) • fundamentalLoop o hT R e := by
  rw [signedFundamentalLoop]

/-- At its own cut `e`, `signedFundamentalLoop` has circulation `((σ e : ℤ) : R)`. -/
@[simp, grind =]
theorem signedFundamentalLoop_apply_self {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    (signedFundamentalLoop o hT R σ e).1 e.1 = ((σ e : ℤ) : R) := by simp [signedFundamentalLoop]

/-- At any other non-tree cut `f ≠ e`, `signedFundamentalLoop o hT R σ e` vanishes. -/
@[simp, grind =]
theorem signedFundamentalLoop_apply_chord_of_ne {G : Graph V E} (o : G.Orientation)
    {T : Graph V E} (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ)
    {e f : {e : G.edgeSet // e.1 ∉ E(T)}} (hfe : f ≠ e) :
    (signedFundamentalLoop o hT R σ e).1 f.1 = 0 := by
  simp [signedFundamentalLoop, fundamentalLoop_apply_chord_of_ne o hT R hfe]

/-- **Only one basis loop passes through each non-tree cut**: over any nontrivial ring `R`, `e = f`
is the unique chord index whose signed fundamental loop contains `f.1` in its support. -/
theorem existsUnique_signedFundamentalLoop_mem_support {G : Graph V E} (o : G.Orientation)
    {T : Graph V E} (hT : T.IsSpanningForest G) (R : Type*) [Ring R] [Nontrivial R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) (f : {e : G.edgeSet // e.1 ∉ E(T)}) :
    ∃! e : {e : G.edgeSet // e.1 ∉ E(T)},
      f.1 ∈ (signedFundamentalLoop o hT R σ e).1.support := by
  refine ⟨f, ?_, fun e he ↦ ?_⟩
  · dsimp only; rw [Finsupp.mem_support_iff, signedFundamentalLoop_apply_self]
    rcases Int.units_eq_one_or (σ f) with h | h
    · simp [h]
    · simp [h, neg_ne_zero.mpr (one_ne_zero : (1 : R) ≠ 0)]
  · by_contra hef
    exact (Finsupp.mem_support_iff.mp he)
      (signedFundamentalLoop_apply_chord_of_ne o hT R σ (Ne.symm hef))

private noncomputable def signScaleMap {I : Type*} (R : Type*) [Ring R] (σ : I → ℤˣ) :
    (I →₀ R) →ₗ[R] (I →₀ R) :=
  Finsupp.linearCombination R (fun i ↦ (σ i : ℤ) • Finsupp.single i (1 : R))

private theorem signScaleMap_single {I : Type*} (R : Type*) [Ring R] (σ : I → ℤˣ)
    (i : I) (r : R) :
    signScaleMap R σ (Finsupp.single i r) = (σ i : ℤ) • Finsupp.single i r := by
  rcases Int.units_eq_one_or (σ i) with h | h <;> simp [signScaleMap, h]

private noncomputable def signScaleEquiv {I : Type*} (R : Type*) [Ring R] (σ : I → ℤˣ) :
    (I →₀ R) ≃ₗ[R] (I →₀ R) :=
  LinearEquiv.ofLinearMap (signScaleMap R σ) (signScaleMap R σ)
    (by
      apply Finsupp.lhom_ext; intro i r
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [signScaleMap_single, h])
    (by
      apply Finsupp.lhom_ext; intro i r
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [signScaleMap_single, h])

private theorem signScaleEquiv_apply {I : Type*} (R : Type*) [Ring R] (σ : I → ℤˣ)
    (w : I →₀ R) (e : I) : signScaleEquiv R σ w e = (σ e : ℤ) • w e := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
  | single f r =>
    change signScaleMap R σ (Finsupp.single f r) e = (σ e : ℤ) • Finsupp.single f r e
    rw [signScaleMap_single, Finsupp.smul_apply]
    by_cases hfe : e = f
    · subst hfe; rfl
    · simp [Finsupp.single_eq_of_ne hfe]

/-- For any choice of positive cut faces `σ`, `signedFundamentalLoop o hT R σ` forms an `R`-module
basis of `loopCycleSubmodule o R`. -/
noncomputable def signedFundamentalLoopBasis {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) :
    Module.Basis {e : G.edgeSet // e.1 ∉ E(T)} R (loopCycleSubmodule o R) :=
  Module.Basis.ofRepr ((chordCycleEquiv o hT R).trans (signScaleEquiv R σ))

/-- Evaluating `signedFundamentalLoopBasis` at `e` gives `signedFundamentalLoop o hT R σ e`. -/
@[simp]
theorem signedFundamentalLoopBasis_apply {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    signedFundamentalLoopBasis o hT R σ e = signedFundamentalLoop o hT R σ e := by
  have hsymm_eq : (signScaleEquiv R σ).symm = signScaleEquiv R σ := by
    apply LinearEquiv.toLinearMap_injective; rfl
  apply chordRestrict_injective o hT R; ext f
  have hrepr : (chordCycleEquiv o hT R).trans (signScaleEquiv R σ)
      (signedFundamentalLoopBasis o hT R σ e) = Finsupp.single e 1 :=
    (signedFundamentalLoopBasis o hT R σ).repr_self e
  have hsymm : chordCycleEquiv o hT R (signedFundamentalLoopBasis o hT R σ e) =
      signScaleEquiv R σ (Finsupp.single e 1) := by
    rw [← hsymm_eq]; exact (LinearEquiv.eq_symm_apply (signScaleEquiv R σ)).mpr hrepr
  rw [chordRestrict_apply, ← chordCycleEquiv_apply o hT R, hsymm, signScaleEquiv_apply]
  by_cases hfe : f = e
  · subst hfe; simp
  · simp [Finsupp.single_eq_of_ne hfe, signedFundamentalLoop_apply_chord_of_ne o hT R σ hfe]

/-- Coordinate of any cycle `z` in `signedFundamentalLoopBasis`: `(σ e : ℤ) • z.1 e.1`. -/
@[simp]
theorem signedFundamentalLoopBasis_repr_apply {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ)
    (z : loopCycleSubmodule o R) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    (signedFundamentalLoopBasis o hT R σ).repr z e = (σ e : ℤ) • z.1 e.1 := by
  change signScaleEquiv R σ (chordCycleEquiv o hT R z) e = (σ e : ℤ) • z.1 e.1
  rw [signScaleEquiv_apply, chordCycleEquiv_apply]

end CutSignConvention

/-! ### 2. Explicit Endpoint Frame Multigraph Constructor -/

section EndpointConstructor

/-- Construct a frame multigraph `Graph V E` with vertex set `univ` and bar set `univ` from
explicit bar tail and head endpoint maps `tail, head : E → V`. Parallel bars with distinct indices
in `E` remain distinct bars in `Graph V E`. -/
@[expose] def ofEndpoints {V E : Type*} (tail head : E → V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = tail e ∧ v = head e) ∨ (u = head e ∧ v = tail e)
  isLink_symm := by
    intro _ _; refine ⟨fun u v h ↦ ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]; exact ⟨tail e, head e, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink := by intro _ _ _ _; exact Set.mem_univ _

@[simp]
theorem vertexSet_ofEndpoints {V E : Type*} (tail head : E → V) :
    V(ofEndpoints tail head) = Set.univ := by rfl

@[simp]
theorem edgeSet_ofEndpoints {V E : Type*} (tail head : E → V) :
    E(ofEndpoints tail head) = Set.univ := by rfl

@[simp]
theorem ofEndpoints_isLink {V E : Type*} (tail head : E → V) (e : E) (u v : V) :
    (ofEndpoints tail head).IsLink e u v ↔
      (u = tail e ∧ v = head e) ∨ (u = head e ∧ v = tail e) := Iff.rfl

theorem ofEndpoints_isLink_self {V E : Type*} (tail head : E → V) (e : E) :
    (ofEndpoints tail head).IsLink e (tail e) (head e) := Or.inl ⟨rfl, rfl⟩

/-- The canonical orientation on `ofEndpoints tail head` directing `e` from `tail e` to `head e`. -/
@[expose] def canonicalOrientation {V E : Type*} (tail head : E → V) :
    (ofEndpoints tail head).Orientation where
  tail e := ⟨tail e.1, Set.mem_univ _⟩
  head e := ⟨head e.1, Set.mem_univ _⟩
  isLink := by intro _; exact Or.inl ⟨rfl, rfl⟩

@[simp]
theorem canonicalOrientation_tail {V E : Type*} (tail head : E → V)
    (e : (ofEndpoints tail head).edgeSet) :
    (canonicalOrientation tail head).tail e = ⟨tail e.1, Set.mem_univ _⟩ := by rfl

@[simp]
theorem canonicalOrientation_head {V E : Type*} (tail head : E → V)
    (e : (ofEndpoints tail head).edgeSet) :
    (canonicalOrientation tail head).head e = ⟨head e.1, Set.mem_univ _⟩ := by rfl

end EndpointConstructor

/-! ### 3. The 6-Node, 10-Bar Multigraph 3D Frame Benchmark (Fig. 1) -/

section ConcreteFrameBenchmark

/-- The six nodes of Fig. 1a–b (`main.tex`, §2): `{x, y, z}` labeled explicitly in the figure and
source equations, together with the bottom-middle (`p`), far-right (`q`), and top-right pendant
(`r`) nodes shown in Fig. 1a–b. -/
inductive Fig1Node : Type
  | x | y | z | p | q | r
  deriving DecidableEq, Repr

instance : Fintype Fig1Node where
  elems := ⟨([.x, .y, .z, .p, .q, .r] : List Fig1Node), by decide⟩
  complete u := by cases u <;> simp

/-- The ten directed bars of Fig. 1a–b (`main.tex`, §2):
* labeled bars `{a, b, c, d, f}` matching Fig. 1 and the text equations verbatim,
* remaining bars drawn in Fig. 1a–b: curved lower tree bar `g` (`p → q`), pendant tree bar `h`
  (`z → r`), crossing diagonal chord `i` (`x → p`), straight chord `j` (`p → q`, parallel to
  `g`), and curved top-right chord `k` (`q → z`). -/
inductive Fig1Bar : Type
  | a | b | c | d | f | g | h | i | j | k
  deriving DecidableEq, Repr

instance : Fintype Fig1Bar where
  elems := ⟨([.a, .b, .c, .d, .f, .g, .h, .i, .j, .k] : List Fig1Bar), by decide⟩
  complete e := by cases e <;> simp

/-- Initial (tail) node of each directed bar in Fig. 1a–b. -/
@[expose] def fig1Tail : Fig1Bar → Fig1Node
  | .a => .x | .b => .y | .c => .z | .d => .p | .f => .y
  | .g => .p | .h => .z | .i => .x | .j => .p | .k => .q

/-- Final (head) node of each directed bar in Fig. 1a–b. -/
@[expose] def fig1Head : Fig1Bar → Fig1Node
  | .a => .y | .b => .z | .c => .x | .d => .z | .f => .p
  | .g => .q | .h => .r | .i => .p | .j => .q | .k => .z

/-- The 6-node, 10-bar Fig. 1 multigraph (containing parallel bars `g` and `j` between `p` and `q`,
and pendant bar `h` from `z` to `r`). -/
@[expose] def fig1Graph : Graph Fig1Node Fig1Bar := ofEndpoints fig1Tail fig1Head

/-- The exact bar orientation drawn in Fig. 1a. -/
@[expose] def fig1Orientation : fig1Graph.Orientation := canonicalOrientation fig1Tail fig1Head

@[simp]
theorem fig1Orientation_tail (e : fig1Graph.edgeSet) :
    fig1Orientation.tail e = ⟨fig1Tail e.1, Set.mem_univ _⟩ := by rfl

@[simp]
theorem fig1Orientation_head (e : fig1Graph.edgeSet) :
    fig1Orientation.head e = ⟨fig1Head e.1, Set.mem_univ _⟩ := by rfl

/-- Helper embedding a `Fig1Node` as an integral node-chain generator in `C₀(fig1Graph)`. -/
noncomputable def fig1NodeChain (v : Fig1Node) : integralNodeChains fig1Graph :=
  Finsupp.single ⟨v, Set.mem_univ v⟩ 1

/-- Helper embedding a `Fig1Bar` as an integral bar-chain generator in `C₁(fig1Graph)`. -/
noncomputable def fig1BarChain (e : Fig1Bar) : integralEdgeChains fig1Graph :=
  Finsupp.single ⟨e, Set.mem_univ e⟩ 1

/-- The 5-bar spanning tree edge set `{a, c, f, g, h}` drawn in thick lines in Fig. 1b. -/
@[expose] def fig1TreeBarSet : Set Fig1Bar := {.a, .c, .f, .g, .h}

/-- The spanning tree subgraph of `fig1Graph` with bars `{a, c, f, g, h}`. -/
@[expose] def fig1SpanningTree : Graph Fig1Node Fig1Bar := fig1Graph.restrict fig1TreeBarSet

/-- `fig1Graph` has exactly 6 nodes. -/
theorem fig1_ncard_vertexSet : V(fig1Graph).ncard = 6 := by
  change (Set.univ : Set Fig1Node).ncard = 6; rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `fig1Graph` has exactly 10 bars. -/
theorem fig1_ncard_edgeSet : E(fig1Graph).ncard = 10 := by
  change (Set.univ : Set Fig1Bar).ncard = 10; rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `fig1Graph` contains two distinct parallel bars `g` (curved) and `j` (straight) between
nodes `p` and `q`, so `fig1Graph` is a genuine multigraph rather than a simple graph. -/
theorem fig1Graph_not_simple : ¬ fig1Graph.Simple := by
  intro hsimple
  have hg : fig1Graph.IsLink .g .p .q := Or.inl ⟨rfl, rfl⟩
  have hj : fig1Graph.IsLink .j .p .q := Or.inl ⟨rfl, rfl⟩
  have heq : Fig1Bar.g = .j := hsimple.eq_of_isLink hg hj
  cases heq

/-- `fig1SpanningTree` has exactly 5 bars. -/
theorem fig1_ncard_spanningTree_edgeSet : E(fig1SpanningTree).ncard = 5 := by
  have heq : E(fig1SpanningTree) = (({.a, .c, .f, .g, .h} : Finset Fig1Bar) : Set Fig1Bar) := by
    ext e; simp [fig1SpanningTree, fig1Graph, fig1TreeBarSet]
  rw [heq, Set.ncard_coe_finset]; decide

/-- `fig1SpanningTree` is connected along the 5 tree bars `{a, c, f, g, h}`. -/
theorem fig1SpanningTree_connected : fig1SpanningTree.Connected := by
  have hlink : ∀ e ∈ fig1TreeBarSet, fig1SpanningTree.IsLink e (fig1Tail e) (fig1Head e) :=
    fun e he ↦ ⟨he, ofEndpoints_isLink_self fig1Tail fig1Head e⟩
  have hreach_from_x : ∀ u : Fig1Node, fig1SpanningTree.Reachable .x u := by
    have ha := (hlink .a (by simp [fig1TreeBarSet])).reachable
    have hc := (hlink .c (by simp [fig1TreeBarSet])).symm.reachable
    have hf := (hlink .f (by simp [fig1TreeBarSet])).reachable
    have hg := (hlink .g (by simp [fig1TreeBarSet])).reachable
    have hh := (hlink .h (by simp [fig1TreeBarSet])).reachable
    intro u; cases u with
    | x => exact Graph.Reachable.refl (by simp [fig1SpanningTree, fig1Graph])
    | y => exact ha | z => exact hc | p => exact ha.trans hf
    | q => exact (ha.trans hf).trans hg | r => exact hc.trans hh
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨.x, by simp [fig1SpanningTree, fig1Graph]⟩,
    fun u v _ _ ↦ (hreach_from_x u).symm.trans (hreach_from_x v)⟩

/-- `fig1SpanningTree` is a genuine spanning tree of `fig1Graph`. -/
theorem fig1SpanningTree_isSpanningTree : fig1SpanningTree.IsSpanningTree fig1Graph := by
  have hV : Finite V(fig1SpanningTree) := by
    rw [fig1SpanningTree, Graph.vertexSet_restrict, fig1Graph, vertexSet_ofEndpoints]
    infer_instance
  have hE : Finite E(fig1SpanningTree) := Set.toFinite E(fig1SpanningTree)
  rw [Graph.isSpanningTree_def]; refine ⟨fig1Graph.restrict_isSpanningSubgraph fig1TreeBarSet, ?_⟩
  rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ _ hV hE]
  refine ⟨fig1SpanningTree_connected, ?_⟩
  have hv : V(fig1SpanningTree).ncard = 6 := by simpa [fig1SpanningTree] using fig1_ncard_vertexSet
  rw [hv, fig1_ncard_spanningTree_edgeSet]

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := fig1SpanningTree_isSpanningTree.connected

/-- `fig1Graph` has cyclomatic number `5` (`10 - 6 + 1 = 5`). -/
theorem fig1_cyclomaticNumber : fig1Graph.cyclomaticNumber = 5 := by
  have hV : Finite V(fig1Graph) := by rw [fig1Graph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(fig1Graph) := by rw [fig1Graph, edgeSet_ofEndpoints]; infer_instance
  rw [@cyclomaticNumber_eq_of_connected _ _ _ hV hE fig1Graph_connected,
    fig1_ncard_edgeSet, fig1_ncard_vertexSet]

/-- The integral loop cycle group `ker(∂ : C₁ → C₀)` of `fig1Graph` has rank `5`. -/
theorem fig1_finrank_integralLoopCycles :
    Module.finrank ℤ (integralLoopCycles fig1Orientation) = 5 := by
  have hV : Finite V(fig1Graph) := by rw [fig1Graph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(fig1Graph) := by rw [fig1Graph, edgeSet_ofEndpoints]; infer_instance
  rw [@finrank_loopCycleSubmodule_eq_cyclomaticNumber _ _ _ hV hE fig1Orientation ℤ _,
    fig1_cyclomaticNumber]

/-- Boundary of directed bar `a : x → y` in `fig1Graph`: `∂(a) = y - x`. -/
theorem fig1_frameBoundary_a :
    frameBoundary fig1Orientation ℤ (fig1BarChain .a) = fig1NodeChain .y - fig1NodeChain .x := by
  simp [fig1BarChain, fig1NodeChain, fig1Tail, fig1Head]

/-- Abelian reordering `[a] + [b] - [d] = [a] - [d] + [b]` in `C₁(fig1Graph)`. -/
theorem fig1_bar_add_sub_comm :
    fig1BarChain .a + fig1BarChain .b - fig1BarChain .d =
      fig1BarChain .a - fig1BarChain .d + fig1BarChain .b :=
  edgeChain_add_sub_right_comm _ _ _

/-- Bars `a` (`x — y`) and `d` (`p — z`) in `fig1Graph` share no incident node, yet `a - d` is a
well-formed element of `C₁(fig1Graph)` with boundary `(y - x) - (z - p)`. -/
theorem fig1_a_d_vertex_disjoint :
    (∀ v : Fig1Node, ¬ (fig1Graph.Inc .a v ∧ fig1Graph.Inc .d v)) ∧
      frameBoundary fig1Orientation ℤ (fig1BarChain .a - fig1BarChain .d) =
        (fig1NodeChain .y - fig1NodeChain .x) - (fig1NodeChain .z - fig1NodeChain .p) := by
  refine ⟨fun v ⟨⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩ ↦ ?_, ?_⟩
  · simp only [fig1Graph, ofEndpoints_isLink, fig1Tail, fig1Head] at h₁ h₂
    rcases h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · simp [map_sub, fig1BarChain, fig1NodeChain, fig1Tail, fig1Head]

/-- The 3-bar closed triangle `t = a + b + c` in `fig1Graph`. -/
noncomputable def fig1CycleT : integralEdgeChains fig1Graph :=
  fig1BarChain .a + fig1BarChain .b + fig1BarChain .c

/-- `t = a + b + c` belongs to `ker(∂ : C₁ → C₀)`. -/
theorem fig1_cycle_t_mem : fig1CycleT ∈ integralLoopCycles fig1Orientation := by
  rw [mem_loopCycleSubmodule_iff]
  simp only [fig1CycleT, map_add, fig1BarChain, frameBoundary_single,
    fig1Orientation_head, fig1Orientation_tail, fig1Head, fig1Tail]; abel

/-- The 5-bar loop `u = a + 2b + c - d - f` in `fig1Graph`. -/
noncomputable def fig1CycleU : integralEdgeChains fig1Graph :=
  fig1BarChain .a + 2 • fig1BarChain .b + fig1BarChain .c - fig1BarChain .d - fig1BarChain .f

/-- `u = a + 2b + c - d - f` belongs to `ker(∂ : C₁ → C₀)`. -/
theorem fig1_cycle_u_mem : fig1CycleU ∈ integralLoopCycles fig1Orientation := by
  rw [mem_loopCycleSubmodule_iff]
  simp only [fig1CycleU, two_nsmul, map_sub, map_add, fig1BarChain, frameBoundary_single,
    fig1Orientation_head, fig1Orientation_tail, fig1Head, fig1Tail]; abel

/-- The explicit 6-step closed walk `x -(+a)-> y -(+b)-> z -(-d)-> p -(-f)-> y -(+b)-> z -(+c)-> x`
starting and ending at node `x`. -/
def fig1WalkU : fig1Graph.Walk .x .x :=
  .cons .a (show fig1Graph.IsLink .a .x .y from Or.inl ⟨rfl, rfl⟩) <|
  .cons .b (show fig1Graph.IsLink .b .y .z from Or.inl ⟨rfl, rfl⟩) <|
  .cons .d (show fig1Graph.IsLink .d .z .p from Or.inr ⟨rfl, rfl⟩) <|
  .cons .f (show fig1Graph.IsLink .f .p .y from Or.inr ⟨rfl, rfl⟩) <|
  .cons .b (show fig1Graph.IsLink .b .y .z from Or.inl ⟨rfl, rfl⟩) <|
  .cons .c (show fig1Graph.IsLink .c .z .x from Or.inl ⟨rfl, rfl⟩) .nil

/-- The signed walk chain of `fig1WalkU` equals `fig1CycleU` in `C₁(fig1Graph)`. -/
theorem fig1_walkU_walkChain_eq_u :
    walkChain fig1Orientation ℤ fig1WalkU = fig1CycleU := by
  simp only [fig1WalkU, walkChain_cons, walkChain_nil, add_zero]
  rw [stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl,
    stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl,
    stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide),
    stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide),
    stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl]
  simp only [fig1CycleU, fig1BarChain, two_nsmul]
  abel

/-- Non-tree chord `b` (`y → z`) with respect to `fig1SpanningTree`. -/
@[expose] def fig1ChordB : {e : fig1Graph.edgeSet // e.1 ∉ E(fig1SpanningTree)} :=
  ⟨⟨Fig1Bar.b, Set.mem_univ _⟩, by simp [fig1SpanningTree, fig1Graph, fig1TreeBarSet]⟩

/-- Non-tree chord `d` (`p → z`) with respect to `fig1SpanningTree`. -/
@[expose] def fig1ChordD : {e : fig1Graph.edgeSet // e.1 ∉ E(fig1SpanningTree)} :=
  ⟨⟨Fig1Bar.d, Set.mem_univ _⟩, by simp [fig1SpanningTree, fig1Graph, fig1TreeBarSet]⟩

/-- Non-tree chord `i` (`x → p`) with respect to `fig1SpanningTree`. -/
@[expose] def fig1ChordI : {e : fig1Graph.edgeSet // e.1 ∉ E(fig1SpanningTree)} :=
  ⟨⟨Fig1Bar.i, Set.mem_univ _⟩, by simp [fig1SpanningTree, fig1Graph, fig1TreeBarSet]⟩

/-- Non-tree chord `j` (straight `p → q`) with respect to `fig1SpanningTree`. -/
@[expose] def fig1ChordJ : {e : fig1Graph.edgeSet // e.1 ∉ E(fig1SpanningTree)} :=
  ⟨⟨Fig1Bar.j, Set.mem_univ _⟩, by simp [fig1SpanningTree, fig1Graph, fig1TreeBarSet]⟩

/-- Non-tree chord `k` (curved `q → z`) with respect to `fig1SpanningTree`. -/
@[expose] def fig1ChordK : {e : fig1Graph.edgeSet // e.1 ∉ E(fig1SpanningTree)} :=
  ⟨⟨Fig1Bar.k, Set.mem_univ _⟩, by simp [fig1SpanningTree, fig1Graph, fig1TreeBarSet]⟩

instance : Fintype {e : fig1Graph.edgeSet // e.1 ∉ E(fig1SpanningTree)} where
  elems := ⟨([fig1ChordB, fig1ChordD, fig1ChordI, fig1ChordJ, fig1ChordK] :
    List {e : fig1Graph.edgeSet // e.1 ∉ E(fig1SpanningTree)}), by decide⟩
  complete := by
    rintro ⟨⟨e, _⟩, heT⟩
    have he_not : e ∉ fig1TreeBarSet := by simpa [fig1SpanningTree, fig1Graph] using heT
    cases e <;> simp_all [fig1TreeBarSet, fig1ChordB, fig1ChordD, fig1ChordI, fig1ChordJ,
      fig1ChordK, Subtype.ext_iff]

/-- Non-tree bar `d` defines the fundamental basis loop `a + c + d + f` in `ker(∂ : C₁ → C₀)`. -/
theorem fig1_fundamentalLoop_d :
    (fundamentalLoop fig1Orientation fig1SpanningTree_isSpanningTree.isSpanningForest
      ℤ fig1ChordD).1 =
      fig1BarChain .a + fig1BarChain .c + fig1BarChain .d + fig1BarChain .f := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_add, fig1BarChain, frameBoundary_single,
      fig1Orientation_head, fig1Orientation_tail, fig1Head, fig1Tail]; abel
  · simp [fig1ChordD, fig1BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hed : e ≠ .d := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig1TreeBarSet := by simpa [fig1SpanningTree, fig1Graph] using heT
    cases e <;> simp_all [fig1TreeBarSet, fig1BarChain, Subtype.ext_iff]

/-- Non-tree bar `b` defines the fundamental basis loop `t = a + b + c` in `ker(∂ : C₁ → C₀)`. -/
theorem fig1_fundamentalLoop_b :
    (fundamentalLoop fig1Orientation fig1SpanningTree_isSpanningTree.isSpanningForest
      ℤ fig1ChordB).1 = fig1CycleT := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨fig1_cycle_t_mem, ?_, ?_⟩
  · simp [fig1CycleT, fig1ChordB, fig1BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have heb : e ≠ .b := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig1TreeBarSet := by simpa [fig1SpanningTree, fig1Graph] using heT
    cases e <;> simp_all [fig1TreeBarSet, fig1CycleT, fig1BarChain, Subtype.ext_iff]

/-- Non-tree bar `i` (`x → p`) defines the fundamental basis loop `i - f - a` in
`ker(∂ : C₁ → C₀)`. -/
theorem fig1_fundamentalLoop_i :
    (fundamentalLoop fig1Orientation fig1SpanningTree_isSpanningTree.isSpanningForest
      ℤ fig1ChordI).1 = fig1BarChain .i - fig1BarChain .f - fig1BarChain .a := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, fig1BarChain, frameBoundary_single,
      fig1Orientation_head, fig1Orientation_tail, fig1Head, fig1Tail]; abel
  · simp [fig1ChordI, fig1BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hei : e ≠ .i := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig1TreeBarSet := by simpa [fig1SpanningTree, fig1Graph] using heT
    cases e <;> simp_all [fig1TreeBarSet, fig1BarChain, Subtype.ext_iff]

/-- Non-tree parallel bar `j` (`p → q`) defines the 2-bar cycle `j - g` with tree bar `g`. -/
theorem fig1_fundamentalLoop_j :
    (fundamentalLoop fig1Orientation fig1SpanningTree_isSpanningTree.isSpanningForest
      ℤ fig1ChordJ).1 = fig1BarChain .j - fig1BarChain .g := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, fig1BarChain, frameBoundary_single,
      fig1Orientation_head, fig1Orientation_tail, fig1Head, fig1Tail]; abel
  · simp [fig1ChordJ, fig1BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hej : e ≠ .j := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig1TreeBarSet := by simpa [fig1SpanningTree, fig1Graph] using heT
    cases e <;> simp_all [fig1TreeBarSet, fig1BarChain, Subtype.ext_iff]

/-- Non-tree curved bar `k` (`q → z`) defines the 5-bar loop `k + c + a + f + g`. -/
theorem fig1_fundamentalLoop_k :
    (fundamentalLoop fig1Orientation fig1SpanningTree_isSpanningTree.isSpanningForest
      ℤ fig1ChordK).1 =
      fig1BarChain .k + fig1BarChain .c + fig1BarChain .a +
        fig1BarChain .f + fig1BarChain .g := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_add, fig1BarChain, frameBoundary_single,
      fig1Orientation_head, fig1Orientation_tail, fig1Head, fig1Tail]; abel
  · simp [fig1ChordK, fig1BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hek : e ≠ .k := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig1TreeBarSet := by simpa [fig1SpanningTree, fig1Graph] using heT
    cases e <;> simp_all [fig1TreeBarSet, fig1BarChain, Subtype.ext_iff]

/-- Explicit decomposition of `u = a + 2b + c - d - f` in the fundamental cycle basis of
`fig1SpanningTree`: `u = 2 • fundamentalLoop(b) - fundamentalLoop(d)`. -/
theorem fig1_cycle_u_basis_expansion :
    (⟨fig1CycleU, fig1_cycle_u_mem⟩ : integralLoopCycles fig1Orientation) =
      2 • fundamentalLoop fig1Orientation fig1SpanningTree_isSpanningTree.isSpanningForest
            ℤ fig1ChordB -
        fundamentalLoop fig1Orientation fig1SpanningTree_isSpanningTree.isSpanningForest
            ℤ fig1ChordD := by
  apply Subtype.ext
  simp only [two_nsmul, Submodule.coe_sub, Submodule.coe_add, fig1_fundamentalLoop_b,
    fig1_fundamentalLoop_d, fig1CycleU, fig1CycleT]; abel

end ConcreteFrameBenchmark

/-! ### 4. The 6-Node, 9-Bar Triangular Prism 3D Frame Loop-Decomposition Benchmark (Fig. 3) -/

section NineBarPrismBenchmark

/-- The nine bars `{a, b, c, f, g, h, i, j, k}` of the 6-node, 9-bar triangular prism 3D frame
in Fig. 3 (`LoopDecomposition.pdf`):
* left end triangle `{a, b, c}` on `{x, y, z}`,
* right end triangle `{i, j, k}` on `{p, q, r}`,
* longitudinal bars `{f (y → p), g (x → q), h (z → r)}`. -/
inductive Fig3Bar : Type
  | a | b | c | f | g | h | i | j | k
  deriving DecidableEq, Repr

instance : Fintype Fig3Bar where
  elems := ⟨([.a, .b, .c, .f, .g, .h, .i, .j, .k] : List Fig3Bar), by decide⟩
  complete e := by cases e <;> simp

/-- Initial (tail) node of each bar in the 6-node, 9-bar triangular prism 3D frame. -/
@[expose] def fig3Tail : Fig3Bar → Fig1Node
  | .a => .x | .b => .y | .c => .z | .f => .y | .g => .x
  | .h => .z | .i => .p | .j => .q | .k => .r

/-- Final (head) node of each bar in the 6-node, 9-bar triangular prism 3D frame. -/
@[expose] def fig3Head : Fig3Bar → Fig1Node
  | .a => .y | .b => .z | .c => .x | .f => .p | .g => .q
  | .h => .r | .i => .q | .j => .r | .k => .p

/-- The 6-node, 9-bar 3D frame multigraph. -/
@[expose] def fig3Graph : Graph Fig1Node Fig3Bar := ofEndpoints fig3Tail fig3Head

/-- The canonical bar orientation on `fig3Graph`. -/
@[expose] def fig3Orientation : fig3Graph.Orientation := canonicalOrientation fig3Tail fig3Head

@[simp]
theorem fig3Orientation_tail (e : fig3Graph.edgeSet) :
    fig3Orientation.tail e = ⟨fig3Tail e.1, Set.mem_univ _⟩ := by rfl

@[simp]
theorem fig3Orientation_head (e : fig3Graph.edgeSet) :
    fig3Orientation.head e = ⟨fig3Head e.1, Set.mem_univ _⟩ := by rfl

/-- Helper embedding a `Fig3Bar` as a bar-chain generator over `R` in `C₁(fig3Graph; R)`. -/
noncomputable def fig3BarChain (R : Type*) [Ring R] (e : Fig3Bar) : edgeChainGroup fig3Graph R :=
  Finsupp.single ⟨e, Set.mem_univ e⟩ 1

@[simp]
theorem fig3BarChain_apply (R : Type*) [Ring R] (e : Fig3Bar) (f : fig3Graph.edgeSet) :
    fig3BarChain R e f = if f.1 = e then 1 else 0 := by
  rw [fig3BarChain, Finsupp.single_apply]
  by_cases h : f.1 = e
  · have : (⟨e, Set.mem_univ e⟩ : fig3Graph.edgeSet) = f := Subtype.ext h.symm
    simp [this, h]
  · have : (⟨e, Set.mem_univ e⟩ : fig3Graph.edgeSet) ≠ f :=
      fun hf ↦ h (congrArg Subtype.val hf).symm
    simp [this, h]

/-- The 5-bar spanning tree edge set `{a, b, f, i, k}` drawn on the FORM side of Fig. 3
(`LoopDecomposition.pdf`): central longitudinal bridge `f` (`y — p`), left arms `a, b`, and right
arms `i, k`. -/
@[expose] def fig3TreeBarSet : Set Fig3Bar := {.a, .b, .f, .i, .k}

/-- The 5-bar spanning tree subgraph of `fig3Graph`. -/
@[expose] def fig3SpanningTree : Graph Fig1Node Fig3Bar := fig3Graph.restrict fig3TreeBarSet

/-- `fig3Graph` has exactly 6 nodes. -/
theorem fig3_ncard_vertexSet : V(fig3Graph).ncard = 6 := by
  change (Set.univ : Set Fig1Node).ncard = 6; rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `fig3Graph` has exactly 9 bars. -/
theorem fig3_ncard_edgeSet : E(fig3Graph).ncard = 9 := by
  change (Set.univ : Set Fig3Bar).ncard = 9; rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `fig3SpanningTree` has exactly 5 bars (`6 - 1 = 5`). -/
theorem fig3_ncard_spanningTree_edgeSet : E(fig3SpanningTree).ncard = 5 := by
  have heq : E(fig3SpanningTree) = (({.a, .b, .f, .i, .k} : Finset Fig3Bar) : Set Fig3Bar) := by
    ext e; simp [fig3SpanningTree, fig3Graph, fig3TreeBarSet]
  rw [heq, Set.ncard_coe_finset]; decide

/-- `fig3SpanningTree` is connected across all 6 nodes along `{a, b, f, i, k}`. -/
theorem fig3SpanningTree_connected : fig3SpanningTree.Connected := by
  have hlink : ∀ e ∈ fig3TreeBarSet, fig3SpanningTree.IsLink e (fig3Tail e) (fig3Head e) :=
    fun e he ↦ ⟨he, ofEndpoints_isLink_self fig3Tail fig3Head e⟩
  have hreach_from_y : ∀ u : Fig1Node, fig3SpanningTree.Reachable .y u := by
    have ha := (hlink .a (by simp [fig3TreeBarSet])).symm.reachable
    have hb := (hlink .b (by simp [fig3TreeBarSet])).reachable
    have hf := (hlink .f (by simp [fig3TreeBarSet])).reachable
    have hi := (hlink .i (by simp [fig3TreeBarSet])).reachable
    have hk := (hlink .k (by simp [fig3TreeBarSet])).symm.reachable
    intro u; cases u with
    | x => exact ha
    | y => exact Graph.Reachable.refl (by simp [fig3SpanningTree, fig3Graph])
    | z => exact hb
    | p => exact hf
    | q => exact hf.trans hi
    | r => exact hf.trans hk
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨.y, by simp [fig3SpanningTree, fig3Graph]⟩,
    fun u v _ _ ↦ (hreach_from_y u).symm.trans (hreach_from_y v)⟩

/-- `fig3SpanningTree` is a genuine spanning tree of `fig3Graph`. -/
theorem fig3SpanningTree_isSpanningTree : fig3SpanningTree.IsSpanningTree fig3Graph := by
  have hV : Finite V(fig3SpanningTree) := by
    rw [fig3SpanningTree, Graph.vertexSet_restrict, fig3Graph, vertexSet_ofEndpoints]
    infer_instance
  have hE : Finite E(fig3SpanningTree) := Set.toFinite E(fig3SpanningTree)
  rw [Graph.isSpanningTree_def]; refine ⟨fig3Graph.restrict_isSpanningSubgraph fig3TreeBarSet, ?_⟩
  rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ _ hV hE]
  refine ⟨fig3SpanningTree_connected, ?_⟩
  have hv : V(fig3SpanningTree).ncard = 6 := by simpa [fig3SpanningTree] using fig3_ncard_vertexSet
  rw [hv, fig3_ncard_spanningTree_edgeSet]

/-- `fig3Graph` is connected. -/
theorem fig3Graph_connected : fig3Graph.Connected := fig3SpanningTree_isSpanningTree.connected

/-- `fig3Graph` has cyclomatic number `4` (`9 - 6 + 1 = 4`). -/
theorem fig3_cyclomaticNumber : fig3Graph.cyclomaticNumber = 4 := by
  have hV : Finite V(fig3Graph) := by rw [fig3Graph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(fig3Graph) := by rw [fig3Graph, edgeSet_ofEndpoints]; infer_instance
  rw [@cyclomaticNumber_eq_of_connected _ _ _ hV hE fig3Graph_connected,
    fig3_ncard_edgeSet, fig3_ncard_vertexSet]

/-- There are exactly 4 non-tree bars outside `fig3SpanningTree`. -/
theorem fig3_natCard_chords :
    Nat.card {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} = 4 := by
  have hV : Finite V(fig3Graph) := by rw [fig3Graph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(fig3Graph) := by rw [fig3Graph, edgeSet_ofEndpoints]; infer_instance
  rw [@natCard_chordEdge_eq_of_isSpanningTree _ _ _ _ hV hE fig3SpanningTree_isSpanningTree,
    fig3_ncard_edgeSet, fig3_ncard_vertexSet]

/-- The cycle module `loopCycleSubmodule fig3Orientation R` over any `[StrongRankCondition R]` has
rank `4` (four independent basis loops). -/
theorem fig3_finrank_loopCycleSubmodule (R : Type*) [Ring R] [StrongRankCondition R] :
    Module.finrank R (loopCycleSubmodule fig3Orientation R) = 4 := by
  have hV : Finite V(fig3Graph) := by rw [fig3Graph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(fig3Graph) := by rw [fig3Graph, edgeSet_ofEndpoints]; infer_instance
  rw [@finrank_loopCycleSubmodule_eq_cyclomaticNumber _ _ _ hV hE fig3Orientation R _,
    fig3_cyclomaticNumber]

/-- The integral loop cycle group `ker(∂ : C₁ → C₀)` of `fig3Graph` has rank `4`. -/
theorem fig3_finrank_integralLoopCycles :
    Module.finrank ℤ (integralLoopCycles fig3Orientation) = 4 :=
  fig3_finrank_loopCycleSubmodule ℤ

/-- Non-tree chord `c` (`z → x`, outer left) with respect to `fig3SpanningTree`. -/
@[expose] def fig3ChordC : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} :=
  ⟨⟨Fig3Bar.c, Set.mem_univ _⟩, by simp [fig3SpanningTree, fig3Graph, fig3TreeBarSet]⟩

/-- Non-tree chord `g` (`x → q`, outer top) with respect to `fig3SpanningTree`. -/
@[expose] def fig3ChordG : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} :=
  ⟨⟨Fig3Bar.g, Set.mem_univ _⟩, by simp [fig3SpanningTree, fig3Graph, fig3TreeBarSet]⟩

/-- Non-tree chord `h` (`z → r`, outer bottom) with respect to `fig3SpanningTree`. -/
@[expose] def fig3ChordH : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} :=
  ⟨⟨Fig3Bar.h, Set.mem_univ _⟩, by simp [fig3SpanningTree, fig3Graph, fig3TreeBarSet]⟩

/-- Non-tree chord `j` (`q → r`, outer right) with respect to `fig3SpanningTree`. -/
@[expose] def fig3ChordJ : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} :=
  ⟨⟨Fig3Bar.j, Set.mem_univ _⟩, by simp [fig3SpanningTree, fig3Graph, fig3TreeBarSet]⟩

instance : Fintype {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} where
  elems := ⟨([fig3ChordC, fig3ChordG, fig3ChordH, fig3ChordJ] :
    List {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)}), by decide⟩
  complete := by
    rintro ⟨⟨e, _⟩, heT⟩
    have he_not : e ∉ fig3TreeBarSet := by simpa [fig3SpanningTree, fig3Graph] using heT
    cases e <;> simp_all [fig3TreeBarSet, fig3ChordC, fig3ChordG, fig3ChordH, fig3ChordJ,
      Subtype.ext_iff]

/-- First basis loop (left triangle chord `c`): `c + a + b`. -/
theorem fig3_fundamentalLoop_c (R : Type*) [Ring R] :
    (fundamentalLoop fig3Orientation fig3SpanningTree_isSpanningTree.isSpanningForest
      R fig3ChordC).1 = fig3BarChain R .c + fig3BarChain R .a + fig3BarChain R .b := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_add, fig3BarChain, frameBoundary_single,
      fig3Orientation_head, fig3Orientation_tail, fig3Head, fig3Tail]; abel
  · simp [fig3ChordC, fig3BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hec : e ≠ .c := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig3TreeBarSet := by simpa [fig3SpanningTree, fig3Graph] using heT
    cases e <;> simp_all [fig3TreeBarSet, fig3BarChain, Subtype.ext_iff]

/-- Second basis loop (top quadrilateral chord `g`): `g - i - f - a`. -/
theorem fig3_fundamentalLoop_g (R : Type*) [Ring R] :
    (fundamentalLoop fig3Orientation fig3SpanningTree_isSpanningTree.isSpanningForest
      R fig3ChordG).1 =
      fig3BarChain R .g - fig3BarChain R .i - fig3BarChain R .f - fig3BarChain R .a := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, fig3BarChain, frameBoundary_single,
      fig3Orientation_head, fig3Orientation_tail, fig3Head, fig3Tail]; abel
  · simp [fig3ChordG, fig3BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have heg : e ≠ .g := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig3TreeBarSet := by simpa [fig3SpanningTree, fig3Graph] using heT
    cases e <;> simp_all [fig3TreeBarSet, fig3BarChain, Subtype.ext_iff]

/-- Third basis loop (bottom quadrilateral chord `h`): `h + k - f + b`. -/
theorem fig3_fundamentalLoop_h (R : Type*) [Ring R] :
    (fundamentalLoop fig3Orientation fig3SpanningTree_isSpanningTree.isSpanningForest
      R fig3ChordH).1 =
      fig3BarChain R .h + fig3BarChain R .k - fig3BarChain R .f + fig3BarChain R .b := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, fig3BarChain, frameBoundary_single,
      fig3Orientation_head, fig3Orientation_tail, fig3Head, fig3Tail]; abel
  · simp [fig3ChordH, fig3BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have heh : e ≠ .h := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig3TreeBarSet := by simpa [fig3SpanningTree, fig3Graph] using heT
    cases e <;> simp_all [fig3TreeBarSet, fig3BarChain, Subtype.ext_iff]

/-- Fourth basis loop (right triangle chord `j`): `j + k + i`. -/
theorem fig3_fundamentalLoop_j (R : Type*) [Ring R] :
    (fundamentalLoop fig3Orientation fig3SpanningTree_isSpanningTree.isSpanningForest
      R fig3ChordJ).1 = fig3BarChain R .j + fig3BarChain R .k + fig3BarChain R .i := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_add, fig3BarChain, frameBoundary_single,
      fig3Orientation_head, fig3Orientation_tail, fig3Head, fig3Tail]; abel
  · simp [fig3ChordJ, fig3BarChain, Subtype.ext_iff]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hej : e ≠ .j := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ fig3TreeBarSet := by simpa [fig3SpanningTree, fig3Graph] using heT
    cases e <;> simp_all [fig3TreeBarSet, fig3BarChain, Subtype.ext_iff]

private theorem fig3_cycle_apply_eq {R : Type*} [Ring R]
    (z : loopCycleSubmodule fig3Orientation R) (e : fig3Graph.edgeSet) :
    z.1 e =
      z.1 ⟨.c, Set.mem_univ _⟩ *
          (fig3BarChain R .c + fig3BarChain R .a + fig3BarChain R .b) e +
        z.1 ⟨.g, Set.mem_univ _⟩ *
          (fig3BarChain R .g - fig3BarChain R .i - fig3BarChain R .f - fig3BarChain R .a) e +
        z.1 ⟨.h, Set.mem_univ _⟩ *
          (fig3BarChain R .h + fig3BarChain R .k - fig3BarChain R .f + fig3BarChain R .b) e +
        z.1 ⟨.j, Set.mem_univ _⟩ *
          (fig3BarChain R .j + fig3BarChain R .k + fig3BarChain R .i) e := by
  have huniv : (Finset.univ : Finset {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)}) =
      {fig3ChordC, fig3ChordG, fig3ChordH, fig3ChordJ} := by decide
  rw [cycle_apply_eq_sum_chords fig3Orientation
    fig3SpanningTree_isSpanningTree.isSpanningForest R z e, huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    fig3_fundamentalLoop_c, fig3_fundamentalLoop_g, fig3_fundamentalLoop_h,
    fig3_fundamentalLoop_j]
  simp only [fig3ChordC, fig3ChordG, fig3ChordH, fig3ChordJ, add_assoc]

/-- **Tree-bar superposition on central bridge `f` of Fig. 3**: for any cycle `z`, the bar value
on `f` equals `-z(g) - z(h)` from the two quadrilateral basis loops sharing bridge `f`. -/
theorem fig3_cycle_apply_treeBar_f {R : Type*} [Ring R]
    (z : loopCycleSubmodule fig3Orientation R) :
    z.1 ⟨.f, Set.mem_univ _⟩ = -z.1 ⟨.g, Set.mem_univ _⟩ - z.1 ⟨.h, Set.mem_univ _⟩ := by
  rw [fig3_cycle_apply_eq]
  simp [fig3BarChain_apply, mul_neg, mul_one, mul_zero]; abel

/-- **Tree-bar superposition on arm `a` of Fig. 3**: `z(a) = z(c) - z(g)` from the left triangle
loop (`c`) and top quad loop (`g`). -/
theorem fig3_cycle_apply_treeBar_a {R : Type*} [Ring R]
    (z : loopCycleSubmodule fig3Orientation R) :
    z.1 ⟨.a, Set.mem_univ _⟩ = z.1 ⟨.c, Set.mem_univ _⟩ - z.1 ⟨.g, Set.mem_univ _⟩ := by
  rw [fig3_cycle_apply_eq]
  simp [fig3BarChain_apply, mul_neg, mul_one, mul_zero]; abel

/-- **Tree-bar superposition on arm `b` of Fig. 3**: `z(b) = z(c) + z(h)` from the left triangle
loop (`c`) and bottom quad loop (`h`). -/
theorem fig3_cycle_apply_treeBar_b {R : Type*} [Ring R]
    (z : loopCycleSubmodule fig3Orientation R) :
    z.1 ⟨.b, Set.mem_univ _⟩ = z.1 ⟨.c, Set.mem_univ _⟩ + z.1 ⟨.h, Set.mem_univ _⟩ := by
  rw [fig3_cycle_apply_eq]
  simp [fig3BarChain_apply, mul_one, mul_zero]

/-- **Tree-bar superposition on arm `i` of Fig. 3**: `z(i) = z(j) - z(g)` from the right triangle
loop (`j`) and top quad loop (`g`). -/
theorem fig3_cycle_apply_treeBar_i {R : Type*} [Ring R]
    (z : loopCycleSubmodule fig3Orientation R) :
    z.1 ⟨.i, Set.mem_univ _⟩ = z.1 ⟨.j, Set.mem_univ _⟩ - z.1 ⟨.g, Set.mem_univ _⟩ := by
  rw [fig3_cycle_apply_eq]
  simp [fig3BarChain_apply, mul_neg, mul_one, mul_zero]; abel

/-- **Tree-bar superposition on arm `k` of Fig. 3**: `z(k) = z(j) + z(h)` from the right triangle
loop (`j`) and bottom quad loop (`h`). -/
theorem fig3_cycle_apply_treeBar_k {R : Type*} [Ring R]
    (z : loopCycleSubmodule fig3Orientation R) :
    z.1 ⟨.k, Set.mem_univ _⟩ = z.1 ⟨.j, Set.mem_univ _⟩ + z.1 ⟨.h, Set.mem_univ _⟩ := by
  rw [fig3_cycle_apply_eq]
  simp [fig3BarChain_apply, mul_one, mul_zero]; abel

end NineBarPrismBenchmark

end Papers.arxiv_2603_12093

