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
public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_23302.WalksAndQuotients
public import Papers.arxiv_2604_23302.WeightedLattice

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Weighted Discrete Tori, Heat Kernel, Spectrum, and Trace Formula

This module constructs the weighted discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ as a
quotient of the weighted integer lattice $(\mathbb{Z}^d, m, w)$ by lattice translations, derives
the closed-form heat kernel formula on $T_A$, computes the Laplacian eigenfunctions, eigenvalues,
and characteristic polynomial of $-\Delta_{T_A}$, and establishes the discrete trace formula on
$T_A$ from Section 3 of Huang and Yu, *Weighted discrete tori and weighted trigonometric sums*
(`arXiv:2604.23302v1`), all formalized in Lean with standard axioms.

## Main declarations

- **Equivalence transport**: `WeightedSimpleGraph.comapEquiv`, `locallyFiniteComapEquiv`,
  `laplacian_comapEquiv`, `laplacian_comapEquiv_symm`, `realLaplacian_comapEquiv`,
  `deltaMass_comapEquiv`, `heatKernel_comapEquiv`.
- **Weighted discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$**:
  `latticeTranslationAut`, `torusAutSubgroup`, `torusAutSubgroup_free`, `torusQuotientEquiv`,
  `weightedDiscreteTorus`, `instLocallyFiniteWeightedDiscreteTorus`,
  `weightedDiscreteTorus_vertexMeasure`.
- **Explicit heat kernel on $T_A$**: `finite_support_heatKernel_weightedDiscreteTorus`,
  `summable_heatKernel_weightedDiscreteTorus`, `heatKernel_weightedDiscreteTorus_eq_nat`,
  `heatKernel_weightedDiscreteTorus_eq`, `heatKernel_weightedDiscreteTorus_diag_nat`,
  `heatKernel_weightedDiscreteTorus_diag`.
- **Laplacian spectrum and trace formula on $T_A$**: `torusEigenvalue`, `laplacian_torusChar`,
  `weightedInner_torusChar_eq_zero`, `weightedInner_torusChar_self`, `normTorusChar`,
  `weightedInner_normTorusChar`, `laplacian_normTorusChar`, `negLaplacianOp`,
  `charpoly_negLaplacianOp`, `eigenvalues_negLaplacianOp`,
  `hasEigenvalue_negLaplacianOp_iff`, `trace_weightedDiscreteTorus`.

## Source correspondence

Corresponds to the second half of Section 3 of `weighted-discrete-tori-2026-0425.tex`
(`arXiv:2604.23302v1`, lines 572–619):
- Weighted discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ (lines 572–573):
  `torusAutSubgroup`, `torusAutSubgroup_free`, `torusQuotientEquiv`, `weightedDiscreteTorus`.
- Corollary 3.1 (`\label{cor-q-TA}`, lines 573–583):
  `summable_heatKernel_weightedDiscreteTorus`, `heatKernel_weightedDiscreteTorus_eq`,
  `heatKernel_weightedDiscreteTorus_diag`.
- Proposition 3.1 (`\label{prop-spec-TA}`, lines 585–610): `torusEigenvalue`,
  `laplacian_torusChar`, `weightedInner_torusChar_eq_zero`, `weightedInner_torusChar_self`,
  `charpoly_negLaplacianOp`, `eigenvalues_negLaplacianOp`, `hasEigenvalue_negLaplacianOp_iff`.
- Trace formula on $T_A$ (lines 611–619): `trace_weightedDiscreteTorus`.
-/

@[expose] public section

open scoped BigOperators Matrix Nat Real

namespace Papers.arxiv_2604_23302

/-! ### Equivalence Transport for Weighted Simple Graphs -/

section EquivalenceTransport

namespace WeightedSimpleGraph

/-- Pullback of a weighted simple graph along a vertex equivalence $e : W \simeq V$. -/
def comapEquiv {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V) :
    WeightedSimpleGraph W where
  graph := G.graph.comap e
  vertexMeasure w := G.vertexMeasure (e w)
  vertexMeasure_pos w := G.vertexMeasure_pos (e w)
  edgeWeight u := G.edgeWeight ⟨u.1.map e, by
    rcases u with ⟨u, hu⟩
    induction u using Sym2.ind with
    | _ x y => exact hu⟩
  edgeWeight_pos u := G.edgeWeight_pos _

/-- Unfolding equation for `WeightedSimpleGraph.comapEquiv`. -/
theorem comapEquiv_def {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V) :
    G.comapEquiv e =
      { graph := G.graph.comap e
        vertexMeasure := fun w ↦ G.vertexMeasure (e w)
        vertexMeasure_pos := fun w ↦ G.vertexMeasure_pos (e w)
        edgeWeight := fun u ↦ G.edgeWeight ⟨u.1.map e, by
          rcases u with ⟨u, hu⟩
          induction u using Sym2.ind with
          | _ x y => exact hu⟩
        edgeWeight_pos := fun u ↦ G.edgeWeight_pos _ } :=
  rfl

/-- Underlying simple graph of `G.comapEquiv e`. -/
@[simp, grind =]
theorem comapEquiv_graph {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V) :
    (G.comapEquiv e).graph = G.graph.comap e :=
  rfl

/-- Vertex measure of `G.comapEquiv e`. -/
@[simp, grind =]
theorem comapEquiv_vertexMeasure {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V)
    (w : W) :
    (G.comapEquiv e).vertexMeasure w = G.vertexMeasure (e w) :=
  rfl

/-- Adjacency in `G.comapEquiv e` corresponds to adjacency in `G` under `e`. -/
@[grind =]
theorem comapEquiv_adj {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V) (x y : W) :
    (G.comapEquiv e).graph.Adj x y ↔ G.graph.Adj (e x) (e y) :=
  Iff.rfl

/-- Extended edge weight of `G.comapEquiv e` pulls back along `e`. -/
@[simp, grind =]
theorem comapEquiv_weight {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V) (x y : W) :
    (G.comapEquiv e).weight x y = G.weight (e x) (e y) := by
  by_cases h : (G.comapEquiv e).graph.Adj x y
  · have h' : G.graph.Adj (e x) (e y) := h
    rw [weight_of_adj _ h, weight_of_adj _ h']
    rfl
  · have h' : ¬G.graph.Adj (e x) (e y) := h
    rw [weight_of_not_adj _ h, weight_of_not_adj _ h']

end WeightedSimpleGraph

/-- Local finiteness of `G.comapEquiv e` whenever `G` is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteComapEquiv {V W : Type*} (e : W ≃ V)
    (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] :
    (G.comapEquiv e).graph.LocallyFinite := by
  classical
  intro w
  exact Fintype.ofFinset ((G.graph.neighborFinset (e w)).image e.symm) fun x ↦ by
    simp only [SimpleGraph.mem_neighborSet, WeightedSimpleGraph.comapEquiv_adj,
      Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro h
      exact ⟨e x, h, e.symm_apply_apply x⟩

/-- Transport of the complex graph Laplacian along a vertex equivalence $e : W \simeq V$. -/
theorem laplacian_comapEquiv {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] [(G.comapEquiv e).graph.LocallyFinite]
    (f : V → ℂ) (w : W) :
    laplacian (G.comapEquiv e) (f ∘ e) w = laplacian G f (e w) := by
  rw [laplacian_eq_tsum, laplacian_eq_tsum, WeightedSimpleGraph.comapEquiv_vertexMeasure]
  congr 1
  rw [← Equiv.tsum_eq e (fun y ↦ (f y - f (e w)) * (G.weight (e w) y : ℂ))]
  refine tsum_congr fun y ↦ ?_
  simp

/-- Transport of the complex graph Laplacian on functions $f : W \to \mathbb{C}$ along a
vertex equivalence $e : W \simeq V$. -/
theorem laplacian_comapEquiv_symm {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] [(G.comapEquiv e).graph.LocallyFinite]
    (f : W → ℂ) (w : W) :
    laplacian (G.comapEquiv e) f w = laplacian G (f ∘ e.symm) (e w) := by
  have hf : f = (f ∘ e.symm) ∘ e := by
    ext x
    simp
  nth_rw 1 [hf]
  exact laplacian_comapEquiv e G (f ∘ e.symm) w

/-- Transport of the real graph Laplacian along a vertex equivalence $e : W \simeq V$. -/
theorem realLaplacian_comapEquiv {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] [(G.comapEquiv e).graph.LocallyFinite]
    (f : V → ℝ) (w : W) :
    realLaplacian (G.comapEquiv e) (f ∘ e) w = realLaplacian G f (e w) := by
  rw [realLaplacian_eq_tsum, realLaplacian_eq_tsum, WeightedSimpleGraph.comapEquiv_vertexMeasure]
  congr 1
  rw [← Equiv.tsum_eq e (fun y ↦ (f y - f (e w)) * G.weight (e w) y)]
  refine tsum_congr fun y ↦ ?_
  simp

/-- Transport of the normalized Dirac mass along a vertex equivalence $e : W \simeq V$. -/
theorem deltaMass_comapEquiv {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V) (x y : W) :
    deltaMass (G.comapEquiv e) y x = deltaMass G (e y) (e x) := by
  by_cases h : x = y
  · subst h
    simp [deltaMass_self]
  · have he : e x ≠ e y := fun h' ↦ h (e.injective h')
    simp [deltaMass_of_ne, h, he]

/-- Transport of the discrete-time heat kernel along a vertex equivalence $e : W \simeq V$. -/
theorem heatKernel_comapEquiv {V W : Type*} (e : W ≃ V) (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] [(G.comapEquiv e).graph.LocallyFinite]
    (n : ℕ) (x y : W) :
    heatKernel (G.comapEquiv e) n x y = heatKernel G n (e x) (e y) := by
  induction n generalizing x y with
  | zero =>
    simp [heatKernel_zero, deltaMass_comapEquiv]
  | succ n ih =>
    rw [heatKernel_succ, heatKernel_succ, ih x y]
    congr 1
    have hfun : (fun z : W ↦ heatKernel (G.comapEquiv e) n z y) =
        (fun z : V ↦ heatKernel G n z (e y)) ∘ e := by
      ext z
      exact ih z y
    rw [hfun, realLaplacian_comapEquiv]

end EquivalenceTransport

/-! ### Translation Automorphisms and Weighted Discrete Torus $T_A$ -/

section TorusDefinition

/-- Translation automorphism $\tau_z(x) = x + z$ of the weighted integer lattice
`weightedLatticeGraph d hd w hw`. -/
def latticeTranslationAut (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    (z : Fin d → ℤ) : WeightedGraphAut (weightedLatticeGraph d hd w hw) where
  toPerm := Equiv.addRight z
  map_vertexMeasure _ := rfl
  map_weight x y := weightedLatticeGraph_weight_translate hd w hw z x y

/-- Unfolding equation for `latticeTranslationAut`. -/
theorem latticeTranslationAut_def (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (z x : Fin d → ℤ) :
    (latticeTranslationAut d hd w hw z).toPerm x = x + z :=
  rfl

@[simp, grind =]
theorem latticeTranslationAut_smul (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (z x : Fin d → ℤ) :
    latticeTranslationAut d hd w hw z • x = x + z :=
  rfl

/-- Subgroup of translation automorphisms $\tau_z$ ($z \in A\mathbb{Z}^d$) acting on
`weightedLatticeGraph d hd w hw`. -/
def torusAutSubgroup (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    Subgroup (WeightedGraphAut (weightedLatticeGraph d hd w hw)) where
  carrier := {g | ∃ z ∈ Matrix.intLatticeSubgroup A, latticeTranslationAut d hd w hw z = g}
  one_mem' := ⟨0, zero_mem _, by
    apply WeightedGraphAut.ext_apply
    intro x
    change x + 0 = x
    simp⟩
  mul_mem' := by
    rintro a b ⟨za, hza, rfl⟩ ⟨zb, hzb, rfl⟩
    refine ⟨za + zb, add_mem hza hzb, ?_⟩
    apply WeightedGraphAut.ext_apply
    intro x
    change x + (za + zb) = (x + zb) + za
    abel
  inv_mem' := by
    rintro a ⟨z, hz, rfl⟩
    refine ⟨-z, neg_mem hz, ?_⟩
    apply WeightedGraphAut.ext_apply
    intro x
    change x + -z = (Equiv.addRight z).symm x
    simp

/-- Membership characterization for `torusAutSubgroup`. -/
@[simp, grind =]
theorem mem_torusAutSubgroup_iff (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    (g : WeightedGraphAut (weightedLatticeGraph d hd w hw)) :
    g ∈ torusAutSubgroup d hd A w hw ↔
      ∃ z ∈ Matrix.intLatticeSubgroup A, latticeTranslationAut d hd w hw z = g :=
  Iff.rfl

/-- The translation subgroup `torusAutSubgroup d hd A w hw` acts freely on $\mathbb{Z}^d$. -/
theorem torusAutSubgroup_free (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) :
    ∀ (g : torusAutSubgroup d hd A w hw) (x : Fin d → ℤ), g • x = x → g = 1 := by
  rintro ⟨g, hg⟩ x hx
  obtain ⟨z, _, rfl⟩ := (mem_torusAutSubgroup_iff d hd A w hw g).mp hg
  have hxz : x + z = x := hx
  have hz0 : z = 0 := add_left_cancel (a := x) (by simpa using hxz)
  subst hz0
  apply Subtype.ext
  apply WeightedGraphAut.ext_apply
  intro y
  change y + 0 = y
  simp

/-- Canonical equivalence between the orbit quotient
$\mathbb{Z}^d / \Gamma_A$ and the discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$. -/
def torusQuotientEquiv (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    QuotientVertex (weightedLatticeGraph d hd w hw) (torusAutSubgroup d hd A w hw) ≃
      DiscreteTorus A where
  toFun := Quotient.lift (fun x : Fin d → ℤ ↦ (QuotientAddGroup.mk x : DiscreteTorus A))
    fun x y hxy ↦ by
      obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.orbitRel_apply.mp hxy
      obtain ⟨z, hz, rfl⟩ := (mem_torusAutSubgroup_iff d hd A w hw g).mp hg
      change (QuotientAddGroup.mk (y + z) : DiscreteTorus A) = QuotientAddGroup.mk y
      rw [QuotientAddGroup.eq]
      have hmem : -(y + z) + y ∈ Matrix.intLatticeSubgroup A := by
        have heq : -(y + z) + y = -z := by abel
        rw [heq]
        exact neg_mem hz
      exact hmem
  invFun := Quotient.lift
    (quotMk (weightedLatticeGraph d hd w hw) (torusAutSubgroup d hd A w hw))
    fun x y hxy ↦ by
      have hxy' : -x + y ∈ Matrix.intLatticeSubgroup A := QuotientAddGroup.leftRel_apply.mp hxy
      have hz : -(-x + y) ∈ Matrix.intLatticeSubgroup A := neg_mem hxy'
      let g : torusAutSubgroup d hd A w hw :=
        ⟨latticeTranslationAut d hd w hw (-(-x + y)), -(-x + y), hz, rfl⟩
      have hgy : g • y = x := by
        change y + -(-x + y) = x
        abel
      exact (quotMk_eq_iff (weightedLatticeGraph d hd w hw)
        (torusAutSubgroup d hd A w hw) x y).mpr ⟨g, hgy⟩
  left_inv u := by
    induction u using Quotient.inductionOn with
    | h x => rfl
  right_inv u := by
    induction u using Quotient.inductionOn with
    | h x => rfl

@[simp, grind =]
theorem torusQuotientEquiv_quotMk (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (x : Fin d → ℤ) :
    torusQuotientEquiv d hd A w hw
        (quotMk (weightedLatticeGraph d hd w hw) (torusAutSubgroup d hd A w hw) x) =
      QuotientAddGroup.mk x :=
  rfl

@[simp, grind =]
theorem torusQuotientEquiv_symm_mk (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (x : Fin d → ℤ) :
    (torusQuotientEquiv d hd A w hw).symm (QuotientAddGroup.mk x) =
      quotMk (weightedLatticeGraph d hd w hw) (torusAutSubgroup d hd A w hw) x :=
  rfl

/-- The weighted discrete torus $(T_A, m_{T_A}, w_{T_A})$ induced on
$T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ by a nonsingular integer matrix $A \in M_d(\mathbb{Z})$
and positive coordinate weights $w \in \mathbb{R}_{>0}^d$. -/
noncomputable def weightedDiscreteTorus (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) : WeightedSimpleGraph (DiscreteTorus A) :=
  (quotientWeightedGraph (weightedLatticeGraph d hd w hw) (torusAutSubgroup d hd A w hw)
    (torusAutSubgroup_free d hd A w hw)).comapEquiv (torusQuotientEquiv d hd A w hw).symm

/-- Unfolding equation for `weightedDiscreteTorus`. -/
theorem weightedDiscreteTorus_def (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    weightedDiscreteTorus d hd A w hw =
      (quotientWeightedGraph (weightedLatticeGraph d hd w hw) (torusAutSubgroup d hd A w hw)
        (torusAutSubgroup_free d hd A w hw)).comapEquiv (torusQuotientEquiv d hd A w hw).symm :=
  rfl

/-- Local finiteness of the weighted discrete torus `weightedDiscreteTorus d hd A w hw`. -/
noncomputable instance instLocallyFiniteWeightedDiscreteTorus (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    (weightedDiscreteTorus d hd A w hw).graph.LocallyFinite :=
  locallyFiniteComapEquiv _ _

/-- Every vertex of `weightedDiscreteTorus d hd A w hw` has vertex measure $\sigma$. -/
@[simp, grind =]
theorem weightedDiscreteTorus_vertexMeasure (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (u : DiscreteTorus A) :
    (weightedDiscreteTorus d hd A w hw).vertexMeasure u = sigmaWeight w := by
  obtain ⟨x, rfl⟩ := discreteTorus_mk_surjective A u
  rfl

end TorusDefinition

/-! ### Explicit Heat Kernel Formula on $T_A$ -/

section TorusHeatKernel

private lemma latticeTranslationAut_injective (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    Function.Injective (latticeTranslationAut d hd w hw) := by
  intro z₁ z₂ h
  have h0 := congrArg (fun (g : WeightedGraphAut (weightedLatticeGraph d hd w hw)) ↦
    g.toPerm 0) h
  simpa [latticeTranslationAut_def] using h0

private noncomputable def latticeSubgroupEquivTorusAut (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) :
    Matrix.intLatticeSubgroup A ≃ torusAutSubgroup d hd A w hw where
  toFun g := ⟨latticeTranslationAut d hd w hw g.1, ⟨g.1, g.2, rfl⟩⟩
  invFun γ :=
    ⟨Classical.choose ((mem_torusAutSubgroup_iff d hd A w hw γ.1).mp γ.2),
      (Classical.choose_spec ((mem_torusAutSubgroup_iff d hd A w hw γ.1).mp γ.2)).1⟩
  left_inv g := by
    apply Subtype.ext
    have hspec := (Classical.choose_spec
      ((mem_torusAutSubgroup_iff d hd A w hw (latticeTranslationAut d hd w hw g.1)).mp
        ⟨g.1, g.2, rfl⟩)).2
    exact latticeTranslationAut_injective d hd w hw hspec
  right_inv γ := by
    apply Subtype.ext
    exact (Classical.choose_spec ((mem_torusAutSubgroup_iff d hd A w hw γ.1).mp γ.2)).2

private lemma latticeSubgroupEquivTorusAut_smul (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    (g : Matrix.intLatticeSubgroup A) (y : Fin d → ℤ) :
    (latticeSubgroupEquivTorusAut d hd A w hw g) • y = y + g.1 :=
  rfl

/-- Finite support of the lattice-sum series appearing in the explicit heat kernel formula on
$T_A$. -/
theorem finite_support_heatKernel_weightedDiscreteTorus {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ) (n : ℕ) (x y : Fin d → ℤ) :
    (Function.support (fun g : Matrix.intLatticeSubgroup A ↦
      ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y + g.1 - x) : ℚ)) / 2),
        ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y + g.1 - x) + z) *
          tupleFactorial z : ℕ) : ℝ)) *
          tuplePow w (intAbsTuple (y + g.1 - x) + 2 • z))).Finite := by
  classical
  let B : Finset (Fin d → ℤ) :=
    (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) n).image fun v ↦ x - y + v
  have hinj : Function.Injective (fun g : Matrix.intLatticeSubgroup A ↦ g.1) :=
    Subtype.val_injective
  refine (B.finite_toSet.preimage hinj.injOn).subset fun g hg ↦ ?_
  rw [Function.mem_support] at hg
  have hne : (simplexTuple d
      (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y + g.1 - x) : ℚ)) / 2)).Nonempty :=
    Finset.nonempty_of_sum_ne_zero hg
  obtain ⟨z, hz⟩ := hne
  have hmem := (mem_simplexTuple_half_sub_iff (d := d) (n := n)
    (x := y + g.1 - x) (y := z)).mp hz
  have hl1 : Combinatorics.Grid.intL1Norm (y + g.1 - x) ≤ n := by omega
  have hlinf : Combinatorics.Grid.intLInfDist 0 (y + g.1 - x) ≤ n := by
    rw [Combinatorics.Grid.intLInfDist_zero_left]
    exact (Combinatorics.Grid.intLInfNorm_le_intL1Norm (y + g.1 - x)).trans hl1
  rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_image]
  refine ⟨y + g.1 - x, Combinatorics.Grid.mem_intLInfBall.mpr hlinf, ?_⟩
  abel

/-- Summability of the lattice-sum series appearing in the explicit heat kernel formula on
$T_A$. -/
theorem summable_heatKernel_weightedDiscreteTorus {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ) (n : ℕ) (x y : Fin d → ℤ) :
    Summable (fun g : Matrix.intLatticeSubgroup A ↦
      ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y + g.1 - x) : ℚ)) / 2),
        ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y + g.1 - x) + z) *
          tupleFactorial z : ℕ) : ℝ)) *
          tuplePow w (intAbsTuple (y + g.1 - x) + 2 • z)) :=
  summable_of_hasFiniteSupport (finite_support_heatKernel_weightedDiscreteTorus A w n x y)

/-- Explicit closed-form formula for the discrete-time heat kernel on the weighted discrete
torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ for all $n \ge 0$ and $[x], [y] \in T_A$. -/
theorem heatKernel_weightedDiscreteTorus_eq_nat (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (x y : Fin d → ℤ) :
    heatKernel (weightedDiscreteTorus d hd A w hw) n
        (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) =
      (1 / sigmaWeight w ^ (n + 1)) *
        ∑' g : Matrix.intLatticeSubgroup A,
          ∑ z ∈ simplexTuple d
              (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y + g.1 - x) : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y + g.1 - x) + z) *
              tupleFactorial z : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple (y + g.1 - x) + 2 • z) := by
  have h1 : heatKernel (weightedDiscreteTorus d hd A w hw) n
      (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) =
      heatKernel (quotientWeightedGraph (weightedLatticeGraph d hd w hw)
        (torusAutSubgroup d hd A w hw) (torusAutSubgroup_free d hd A w hw)) n
        ((torusQuotientEquiv d hd A w hw).symm (QuotientAddGroup.mk x))
        ((torusQuotientEquiv d hd A w hw).symm (QuotientAddGroup.mk y)) :=
    @heatKernel_comapEquiv _ _ (torusQuotientEquiv d hd A w hw).symm
      (quotientWeightedGraph (weightedLatticeGraph d hd w hw)
        (torusAutSubgroup d hd A w hw) (torusAutSubgroup_free d hd A w hw))
      _ (instLocallyFiniteWeightedDiscreteTorus d hd A w hw) n
      (QuotientAddGroup.mk x) (QuotientAddGroup.mk y)
  rw [h1, torusQuotientEquiv_symm_mk,
    torusQuotientEquiv_symm_mk, quotient_heatKernel_eq]
  rw [← Equiv.tsum_eq (latticeSubgroupEquivTorusAut d hd A w hw)
    (fun γ : torusAutSubgroup d hd A w hw ↦
      heatKernel (weightedLatticeGraph d hd w hw) n x (γ • y))]
  simp_rw [latticeSubgroupEquivTorusAut_smul,
    heatKernel_weightedLatticeGraph_eq_nat d hd w hw n x]
  rw [tsum_mul_left]

/-- Explicit closed-form formula for the discrete-time heat kernel on the weighted discrete
torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ for all $n \ge 1$ and $[x], [y] \in T_A$. -/
theorem heatKernel_weightedDiscreteTorus_eq (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (hn : 1 ≤ n) (x y : Fin d → ℤ) :
    heatKernel (weightedDiscreteTorus d hd A w hw) n
        (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) =
      (1 / sigmaWeight w ^ (n + 1)) *
        ∑' g : Matrix.intLatticeSubgroup A,
          ∑ z ∈ simplexTuple d
              (((n : ℚ) - (Combinatorics.Grid.intL1Norm (y + g.1 - x) : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple (y + g.1 - x) + z) *
              tupleFactorial z : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple (y + g.1 - x) + 2 • z) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => exact heatKernel_weightedDiscreteTorus_eq_nat d hd A w hw (m + 1) x y

/-- Diagonal specialization of the discrete-time heat kernel on $T_A$ for all $n \ge 0$ and
$u \in T_A$. -/
theorem heatKernel_weightedDiscreteTorus_diag_nat (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (u : DiscreteTorus A) :
    heatKernel (weightedDiscreteTorus d hd A w hw) n u u =
      (1 / sigmaWeight w ^ (n + 1)) *
        ∑' g : Matrix.intLatticeSubgroup A,
          ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm g.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple g.1 + z) *
              tupleFactorial z : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple g.1 + 2 • z) := by
  obtain ⟨x, rfl⟩ := discreteTorus_mk_surjective A u
  rw [heatKernel_weightedDiscreteTorus_eq_nat d hd A w hw n x x]
  simp_rw [add_sub_cancel_left]

/-- Diagonal specialization of the discrete-time heat kernel on $T_A$ for all $n \ge 1$ and
$u \in T_A$. -/
theorem heatKernel_weightedDiscreteTorus_diag (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) (hn : 1 ≤ n) (u : DiscreteTorus A) :
    heatKernel (weightedDiscreteTorus d hd A w hw) n u u =
      (1 / sigmaWeight w ^ (n + 1)) *
        ∑' g : Matrix.intLatticeSubgroup A,
          ∑ z ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm g.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple g.1 + z) *
              tupleFactorial z : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple g.1 + 2 • z) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => exact heatKernel_weightedDiscreteTorus_diag_nat d hd A w hw (m + 1) u

end TorusHeatKernel

/-! ### Laplacian Spectrum and Trace Formula on $T_A$ -/

section TorusSpectrumAndTrace

/-- Laplacian eigenvalue $\mu_\xi = 1 - \frac{2}{\sigma} \sum_{i=1}^d w_i \cos(2\pi \xi_i)$
associated with $\xi \in T_A^*$. -/
noncomputable def torusEigenvalue {d : ℕ} (w : Fin d → ℝ)
    {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0} (ξ : DualTorus A hA) : ℝ :=
  1 - (2 / sigmaWeight w) * ∑ i : Fin d, w i * cosTwoPi ξ i

/-- Unfolding equation for `torusEigenvalue`. -/
theorem torusEigenvalue_def {d : ℕ} (w : Fin d → ℝ)
    {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0} (ξ : DualTorus A hA) :
    torusEigenvalue w ξ = 1 - (2 / sigmaWeight w) * ∑ i : Fin d, w i * cosTwoPi ξ i :=
  rfl

/-- Every Fourier character $\chi_\xi$ ($\xi \in T_A^*$) is a Laplacian eigenfunction on $T_A$
with eigenvalue $-\mu_\xi$:
$\Delta_{T_A} \chi_\xi(u) = -\left(1 - \frac{2}{\sigma} \sum_{i=1}^d w_i \cos(2\pi \xi_i)\right)
\chi_\xi(u)$. -/
theorem laplacian_torusChar (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    (ξ : DualTorus A hA) (u : DiscreteTorus A) :
    laplacian (weightedDiscreteTorus d hd A w hw) (torusChar A hA ξ) u =
      -(torusEigenvalue w ξ : ℂ) * torusChar A hA ξ u := by
  obtain ⟨x, rfl⟩ := discreteTorus_mk_surjective A u
  have h1 : laplacian (weightedDiscreteTorus d hd A w hw) (torusChar A hA ξ)
      (QuotientAddGroup.mk x) =
      laplacian (quotientWeightedGraph (weightedLatticeGraph d hd w hw)
        (torusAutSubgroup d hd A w hw) (torusAutSubgroup_free d hd A w hw))
        (torusChar A hA ξ ∘ (torusQuotientEquiv d hd A w hw).symm.symm)
        ((torusQuotientEquiv d hd A w hw).symm (QuotientAddGroup.mk x)) :=
    @laplacian_comapEquiv_symm _ _ (torusQuotientEquiv d hd A w hw).symm
      (quotientWeightedGraph (weightedLatticeGraph d hd w hw)
        (torusAutSubgroup d hd A w hw) (torusAutSubgroup_free d hd A w hw))
      _ (instLocallyFiniteWeightedDiscreteTorus d hd A w hw)
      (torusChar A hA ξ) (QuotientAddGroup.mk x)
  rw [h1, torusQuotientEquiv_symm_mk, quotient_laplacian_pullback]
  have hcomp : (fun z : Fin d → ℤ ↦
      (torusChar A hA ξ ∘ (torusQuotientEquiv d hd A w hw).symm.symm)
        (quotMk (weightedLatticeGraph d hd w hw) (torusAutSubgroup d hd A w hw) z)) =
      fun z : Fin d → ℤ ↦ torusChar A hA ξ (QuotientAddGroup.mk z) := by
    ext z
    rfl
  rw [hcomp]
  let G := weightedLatticeGraph d hd w hw
  let F : (Fin d → ℤ) → ℂ := fun z ↦ torusChar A hA ξ (QuotientAddGroup.mk z)
  change laplacian G F x = -(torusEigenvalue w ξ : ℂ) * F x
  rw [laplacian_def, weightedLatticeGraph_vertexMeasure]
  change (1 / (sigmaWeight w : ℂ)) *
      ∑ y ∈ (SimpleGraph.intLatticeGraph d).neighborFinset x,
        (F y - F x) * ((weightedLatticeGraph d hd w hw).weight x y : ℂ) =
    -(torusEigenvalue w ξ : ℂ) * F x
  rw [sum_neighborFinset_intLatticeGraph]
  simp_rw [weightedLatticeGraph_weight_add_single, weightedLatticeGraph_weight_sub_single]
  have hsum_split :
      ((∑ i : Fin d, (F (x + Pi.single i 1) - F x) * (w i : ℂ)) +
        ∑ i : Fin d, (F (x - Pi.single i 1) - F x) * (w i : ℂ)) =
        ∑ i : Fin d,
          ((F (x + Pi.single i 1) + F (x - Pi.single i 1) - 2 * F x) * (w i : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_split]
  have hstep : ∀ i : Fin d,
      ((F (x + Pi.single i 1) + F (x - Pi.single i 1) - 2 * F x) * (w i : ℂ)) =
        (2 * (w i : ℂ) * (cosTwoPi ξ i : ℂ) - 2 * (w i : ℂ)) * F x := by
    intro i
    have hadd_mk : (QuotientAddGroup.mk (x + Pi.single i 1) : DiscreteTorus A) =
        (QuotientAddGroup.mk x : DiscreteTorus A) + QuotientAddGroup.mk (Pi.single i 1) :=
      rfl
    have hsub_mk : (QuotientAddGroup.mk (x - Pi.single i 1) : DiscreteTorus A) =
        (QuotientAddGroup.mk x : DiscreteTorus A) - QuotientAddGroup.mk (Pi.single i 1) :=
      (QuotientAddGroup.mk' (Matrix.intLatticeSubgroup A)).map_sub x (Pi.single i 1)
    have hF : F (x + Pi.single i 1) + F (x - Pi.single i 1) =
        (2 * (cosTwoPi ξ i : ℂ)) * F x := by
      change torusChar A hA ξ (QuotientAddGroup.mk (x + Pi.single i 1)) +
          torusChar A hA ξ (QuotientAddGroup.mk (x - Pi.single i 1)) =
        (2 * (cosTwoPi ξ i : ℂ)) * torusChar A hA ξ (QuotientAddGroup.mk x)
      rw [hadd_mk, hsub_mk]
      exact torusChar_add_step A hA ξ (QuotientAddGroup.mk x) i
    rw [hF]
    ring
  simp_rw [hstep, ← Finset.sum_mul]
  have hsig : (sigmaWeight w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sigmaWeight_ne_zero hd hw)
  have hsum_w : (∑ i : Fin d, (2 * (w i : ℂ) * (cosTwoPi ξ i : ℂ) - 2 * (w i : ℂ))) =
      2 * (∑ i : Fin d, (w i : ℂ) * (cosTwoPi ξ i : ℂ)) - (sigmaWeight w : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, sigmaWeight_def]
    push_cast
    rw [Finset.mul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring) rfl
  rw [hsum_w, torusEigenvalue_def]
  push_cast
  field_simp
  ring

/-- Orthogonality of distinct characters $\chi_\xi, \chi_\eta$ ($\xi \neq \eta$) in the weighted
inner product on $T_A$. -/
theorem weightedInner_torusChar_eq_zero (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)]
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    {ξ η : DualTorus A hA} (hξη : ξ ≠ η) :
    weightedInner (weightedDiscreteTorus d hd A w hw)
      (torusChar A hA ξ) (torusChar A hA η) = 0 := by
  rw [weightedInner_def]
  simp_rw [weightedDiscreteTorus_vertexMeasure]
  rw [← Finset.sum_mul, sum_torusChar_eq_zero_of_ne A hA hξη, zero_mul]

/-- Squared weighted $L^2$ norm of every character $\chi_\xi$ on $T_A$:
$\langle \chi_\xi, \chi_\xi \rangle = \sigma |\det A|$. -/
theorem weightedInner_torusChar_self (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)]
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (ξ : DualTorus A hA) :
    weightedInner (weightedDiscreteTorus d hd A w hw)
      (torusChar A hA ξ) (torusChar A hA ξ) =
      (sigmaWeight w * (A.det.natAbs : ℝ) : ℂ) := by
  rw [weightedInner_def]
  simp_rw [torusChar_mul_star_self, one_mul, weightedDiscreteTorus_vertexMeasure,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_discreteTorus A hA]
  push_cast
  ring

/-- Normalized Fourier character $f_\xi = (\sigma |\det A|)^{-1/2} \chi_\xi$ on $T_A$. -/
noncomputable def normTorusChar {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (w : Fin d → ℝ) (ξ : DualTorus A hA) (u : DiscreteTorus A) : ℂ :=
  ((Real.sqrt (sigmaWeight w * (A.det.natAbs : ℝ)) : ℝ) : ℂ)⁻¹ * torusChar A hA ξ u

/-- Unfolding equation for `normTorusChar`. -/
theorem normTorusChar_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (w : Fin d → ℝ) (ξ : DualTorus A hA) (u : DiscreteTorus A) :
    normTorusChar A hA w ξ u =
      ((Real.sqrt (sigmaWeight w * (A.det.natAbs : ℝ)) : ℝ) : ℂ)⁻¹ * torusChar A hA ξ u :=
  rfl

private lemma normTorusChar_eq_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (w : Fin d → ℝ) (ξ : DualTorus A hA) :
    normTorusChar A hA w ξ =
      ((Real.sqrt (sigmaWeight w * (A.det.natAbs : ℝ)) : ℝ) : ℂ)⁻¹ • torusChar A hA ξ :=
  rfl

/-- Unit weighted $L^2$ norm of `normTorusChar`: $\langle f_\xi, f_\xi \rangle = 1$. -/
theorem weightedInner_normTorusChar_self (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)]
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (ξ : DualTorus A hA) :
    weightedInner (weightedDiscreteTorus d hd A w hw)
      (normTorusChar A hA w ξ) (normTorusChar A hA w ξ) = 1 := by
  rw [normTorusChar_eq_smul, weightedInner_smul_left, weightedInner_smul_right,
    weightedInner_torusChar_self]
  set r : ℝ := Real.sqrt (sigmaWeight w * (A.det.natAbs : ℝ))
  have hpos : 0 < sigmaWeight w * (A.det.natAbs : ℝ) :=
    mul_pos (sigmaWeight_pos hd hw) (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hA))
  have hr_sq : r * r = sigmaWeight w * (A.det.natAbs : ℝ) :=
    Real.mul_self_sqrt hpos.le
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsqC : (r : ℂ) * (r : ℂ) = (sigmaWeight w * (A.det.natAbs : ℝ) : ℂ) := by
    exact_mod_cast hr_sq
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← hsqC]
  field_simp

/-- Orthogonality of distinct normalized characters `normTorusChar` on $T_A$. -/
theorem weightedInner_normTorusChar_eq_zero (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)]
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    {ξ η : DualTorus A hA} (hξη : ξ ≠ η) :
    weightedInner (weightedDiscreteTorus d hd A w hw)
      (normTorusChar A hA w ξ) (normTorusChar A hA w η) = 0 := by
  rw [normTorusChar_eq_smul, normTorusChar_eq_smul, weightedInner_smul_left,
    weightedInner_smul_right, weightedInner_torusChar_eq_zero d hd A hA w hw hξη,
    mul_zero, mul_zero]

/-- Orthonormality of the normalized Fourier characters `normTorusChar` on $T_A$:
$\langle f_\xi, f_\eta \rangle = \delta_{\xi, \eta}$. -/
theorem weightedInner_normTorusChar (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)]
    [DecidableEq (DualTorus A hA)] (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    (ξ η : DualTorus A hA) :
    weightedInner (weightedDiscreteTorus d hd A w hw)
      (normTorusChar A hA w ξ) (normTorusChar A hA w η) = if ξ = η then 1 else 0 := by
  by_cases h : ξ = η
  · subst h
    rw [ite_eq_left rfl, weightedInner_normTorusChar_self]
  · rw [ite_eq_right h, weightedInner_normTorusChar_eq_zero d hd A hA w hw h]

/-- Eigenfunction equation for `normTorusChar`:
$\Delta_{T_A} f_\xi(u) = -\mu_\xi f_\xi(u)$. -/
theorem laplacian_normTorusChar (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    (ξ : DualTorus A hA) (u : DiscreteTorus A) :
    laplacian (weightedDiscreteTorus d hd A w hw) (normTorusChar A hA w ξ) u =
      -(torusEigenvalue w ξ : ℂ) * normTorusChar A hA w ξ u := by
  rw [normTorusChar_eq_smul, laplacian_smul, laplacian_torusChar]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The negative discrete Laplacian operator $-\Delta_{T_A} : \mathbb{C}^{T_A} \to \mathbb{C}^{T_A}$
on the weighted discrete torus. -/
noncomputable def negLaplacianOp (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) :
    (DiscreteTorus A → ℂ) →ₗ[ℂ] (DiscreteTorus A → ℂ) where
  toFun f u := -laplacian (weightedDiscreteTorus d hd A w hw) f u
  map_add' f g := by
    ext u
    simp only [Pi.add_apply, laplacian_add]
    ring
  map_smul' c f := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, laplacian_smul]
    ring

/-- Evaluation lemma for `negLaplacianOp`. -/
@[simp, grind =]
theorem negLaplacianOp_apply (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i)
    (f : DiscreteTorus A → ℂ) (u : DiscreteTorus A) :
    negLaplacianOp d hd A w hw f u =
      -laplacian (weightedDiscreteTorus d hd A w hw) f u :=
  rfl

private lemma negLaplacianOp_normTorusChar (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (ξ : DualTorus A hA) :
    negLaplacianOp d hd A w hw (normTorusChar A hA w ξ) =
      (torusEigenvalue w ξ : ℂ) • normTorusChar A hA w ξ := by
  ext u
  rw [negLaplacianOp_apply, laplacian_normTorusChar, Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def torusEigenBasis (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)]
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) :
    Module.Basis (DualTorus A hA) ℂ (DiscreteTorus A → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (normTorusChar A hA w)
    (Fintype.linearIndependent_iff.mpr fun c hc η ↦ by
      have h0 : weightedInner (weightedDiscreteTorus d hd A w hw)
          (∑ ξ : DualTorus A hA, c ξ • normTorusChar A hA w ξ)
          (normTorusChar A hA w η) = 0 := by
        rw [hc, weightedInner_zero_left]
      have hsum : ∀ (s : Finset (DualTorus A hA)),
          weightedInner (weightedDiscreteTorus d hd A w hw)
            (∑ ξ ∈ s, c ξ • normTorusChar A hA w ξ) (normTorusChar A hA w η) =
            ∑ ξ ∈ s, c ξ * weightedInner (weightedDiscreteTorus d hd A w hw)
              (normTorusChar A hA w ξ) (normTorusChar A hA w η) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, weightedInner_add_left,
            weightedInner_smul_left, ih]
      rw [hsum] at h0
      have hterm : ∀ ξ ∈ (Finset.univ : Finset (DualTorus A hA)), ξ ≠ η →
          c ξ * weightedInner (weightedDiscreteTorus d hd A w hw)
            (normTorusChar A hA w ξ) (normTorusChar A hA w η) = 0 := by
        intro ξ _ hne
        rw [weightedInner_normTorusChar_eq_zero d hd A hA w hw hne, mul_zero]
      rw [Finset.sum_eq_single η hterm (fun hmem ↦ False.elim (hmem (Finset.mem_univ η))),
        weightedInner_normTorusChar_self, mul_one] at h0
      exact h0)
    (by
      rw [Module.finrank_fintype_fun_eq_card, card_dualTorus A hA, card_discreteTorus A hA])

private lemma coe_torusEigenBasis (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)] (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (ξ : DualTorus A hA) :
    torusEigenBasis d hd A hA w hw ξ = normTorusChar A hA w ξ :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (normTorusChar A hA w) _ _) ξ

/-- Characteristic polynomial of $-\Delta_{T_A}$ on $T_A$, counting multiplicities:
$\chi_{-\Delta_{T_A}}(X) = \prod_{\xi \in T_A^*} (X - \mu_\xi)$. -/
theorem charpoly_negLaplacianOp (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) [Finite (DiscreteTorus A)] (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    (negLaplacianOp d hd A w hw).charpoly =
      ∏ ξ : DualTorus A hA, (Polynomial.X - Polynomial.C (torusEigenvalue w ξ : ℂ)) := by
  classical
  let _ : Fintype (DiscreteTorus A) := Fintype.ofFinite (DiscreteTorus A)
  let b := torusEigenBasis d hd A hA w hw
  have hb : ∀ ζ, b ζ = normTorusChar A hA w ζ := coe_torusEigenBasis d hd A hA w hw
  have hmat : LinearMap.toMatrix b b (negLaplacianOp d hd A w hw) =
      Matrix.diagonal (fun ξ : DualTorus A hA ↦ (torusEigenvalue w ξ : ℂ)) := by
    ext η ξ
    rw [LinearMap.toMatrix_apply, hb, negLaplacianOp_normTorusChar,
      map_smul, Finsupp.smul_apply, smul_eq_mul, ← hb, b.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hξη : ξ = η
    · subst hξη; simp
    · have hηξ : η ≠ ξ := Ne.symm hξη
      simp [hξη, hηξ]
  rw [← LinearMap.charpoly_toMatrix (negLaplacianOp d hd A w hw) b, hmat,
    Matrix.charpoly_diagonal]

/-- Multiset of eigenvalues of $-\Delta_{T_A}$ counting algebraic multiplicities: the roots of
$\chi_{-\Delta_{T_A}}$ are $\mu_\xi = 1 - \frac{2}{\sigma} \sum_{i=1}^d w_i \cos(2\pi \xi_i)$
for $\xi \in T_A^*$. -/
theorem eigenvalues_negLaplacianOp (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) [Finite (DiscreteTorus A)] (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) :
    (negLaplacianOp d hd A w hw).charpoly.roots =
      Finset.univ.val.map fun ξ : DualTorus A hA ↦ (torusEigenvalue w ξ : ℂ) := by
  rw [charpoly_negLaplacianOp]
  simpa using Polynomial.roots_multiset_prod_X_sub_C
    (Finset.univ.val.map fun ξ : DualTorus A hA ↦ (torusEigenvalue w ξ : ℂ))

/-- Spectral characterization of $-\Delta_{T_A}$: $\mu \in \mathbb{C}$ is an eigenvalue of
$-\Delta_{T_A}$ if and only if $\mu = 1 - \frac{2}{\sigma} \sum_{i=1}^d w_i \cos(2\pi \xi_i)$
for some $\xi \in T_A^*$. -/
theorem hasEigenvalue_negLaplacianOp_iff (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (μ : ℂ) :
    Module.End.HasEigenvalue (negLaplacianOp d hd A w hw) μ ↔
      ∃ ξ : DualTorus A hA, μ = (torusEigenvalue w ξ : ℂ) := by
  let _ : Fintype (DiscreteTorus A) := instFintypeDiscreteTorus A hA
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_negLaplacianOp d hd A hA w hw, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]

/-- Discrete trace formula on the weighted discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$:
$\sum_{\xi \in T_A^*} \left(\frac{2}{\sigma} \sum_{i=1}^d w_i \cos(2\pi \xi_i)\right)^n =
\sum_{u \in T_A} q_n^{T_A}(u, u) \sigma$ for all $n \ge 0$. -/
theorem trace_weightedDiscreteTorus (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) [Fintype (DiscreteTorus A)]
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) :
    ∑ ξ : DualTorus A hA, ((2 / sigmaWeight w) * ∑ i : Fin d, w i * cosTwoPi ξ i) ^ n =
      ∑ u : DiscreteTorus A,
        heatKernel (weightedDiscreteTorus d hd A w hw) n u u * sigmaWeight w := by
  classical
  have hcard : Fintype.card (DualTorus A hA) = Fintype.card (DiscreteTorus A) := by
    rw [card_dualTorus A hA, card_discreteTorus A hA]
  have htr := discrete_trace_formula_of_card_eq (weightedDiscreteTorus d hd A w hw)
    hcard (normTorusChar A hA w) (fun ξ ↦ torusEigenvalue w ξ)
    (weightedInner_normTorusChar d hd A hA w hw)
    (laplacian_normTorusChar d hd A hA w hw) n
  have hlhs : (∑ ξ : DualTorus A hA, (1 - torusEigenvalue w ξ) ^ n) =
      ∑ ξ : DualTorus A hA, ((2 / sigmaWeight w) * ∑ i : Fin d, w i * cosTwoPi ξ i) ^ n := by
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [torusEigenvalue_def]
    ring
  have hrhs : (∑ u : DiscreteTorus A,
      heatKernel (weightedDiscreteTorus d hd A w hw) n u u *
        (weightedDiscreteTorus d hd A w hw).vertexMeasure u) =
      ∑ u : DiscreteTorus A,
        heatKernel (weightedDiscreteTorus d hd A w hw) n u u * sigmaWeight w := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [weightedDiscreteTorus_vertexMeasure]
  rw [hlhs, hrhs] at htr
  exact htr

end TorusSpectrumAndTrace

/-! ### Benchmark Witness on a Non-Diagonal 2D Weighted Discrete Torus -/

section BenchmarkWitness

private def benchMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 2
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 3

private lemma benchMatrix_det : benchMatrix.det ≠ 0 := by
  decide

private def benchTorusWeights : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

private lemma benchTorusWeights_pos (i : Fin 2) : 0 < benchTorusWeights i := by
  fin_cases i <;> norm_num [benchTorusWeights]

private noncomputable def benchTorus : WeightedSimpleGraph (DiscreteTorus benchMatrix) :=
  weightedDiscreteTorus 2 (by decide) benchMatrix benchTorusWeights
    benchTorusWeights_pos

private lemma benchTorus_card :
    @Fintype.card (DiscreteTorus benchMatrix)
      (instFintypeDiscreteTorus benchMatrix benchMatrix_det) = 6 := by
  let inst : Fintype (DiscreteTorus benchMatrix) :=
    instFintypeDiscreteTorus benchMatrix benchMatrix_det
  change Fintype.card (DiscreteTorus benchMatrix) = 6
  rw [card_discreteTorus benchMatrix benchMatrix_det]
  decide

end BenchmarkWitness

end Papers.arxiv_2604_23302

end
