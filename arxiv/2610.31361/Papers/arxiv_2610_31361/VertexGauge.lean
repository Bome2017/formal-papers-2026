module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah BenAbdallah, Mohsen Dlala,
   "Gradient Discrete Schrodinger Bridge Matching for Peptide Generation", arXiv:2610.31361,
   https://arxiv.org/abs/2610.31361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2610_31361.PerStateAction
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sequence Edit Graph and Vertex-Gauge Action Regularization

This module formalizes under standard Lean axioms the masked peptide sequence edit graph,
discrete-gradient circulation geometry, local vertex-potential control parameterization, and the
expressiveness, anchor decomposition, and penalized posterior shrinkage theory of Gradient
Discrete Schrödinger Bridge Matching (GDSBM).

## Main declarations

- `AminoAcid`, `MaskedToken`, `PeptideSeq`, `allMaskedSeq`, `seqReplace`, `seqUnmask`,
  `IsEditEdge`, `editEdges`, `card_peptideSeq`, `card_editEdges`: masked peptide sequence space
  $\mathcal{X} = (V \cup \{\mathsf{m}\})^L$, unmasking graph $\mathcal{E}$, and exact counts.
- `discreteGrad`, `pathEdgeSum`, `closedWalk_circulation_discreteGrad_eq_zero`,
  `discreteGrad_square_comm`, `exists_globalPotential_on_editEdges_iff_square_comm`,
  `edgeDiscreteGradLinearMap`, `ker_edgeDiscreteGradLinearMap`,
  `finrank_range_edgeDiscreteGradLinearMap`, `finrank_quotient_edgeDiscreteGrad`,
  `localVertexControl`, `seqLocalControl`: global discrete gradient, zero walk circulation,
  square-commutation characterization of conservative edge fields, rotational codimension
  $|\mathcal{E}| - |\mathcal{X}| + 1$, local vertex reading, and nonzero-curl witness.
- `softmaxKernel`, `temperedRefKernel`, `freeControlClass`, `vertexControlClass`,
  `controlledDist_eq_iff`, `existsUnique_vertexControlClass_orbit`,
  `image_controlledDist_vertexControlClass_eq_free`,
  `sInf_crossEntropy_vertexControlClass_eq_free`: token kernel, logit-gradient orthogonality,
  gauge-orbit pinning, conditional recovery, and equal cross-entropy infima.
- `perStateReverseAction_eq_discreteKL_add_gaugeExcess`, `vertexAnchor_eq_zero_iff`:
  vertex-gauge action decomposition $\mathcal{A}_\Psi = \mathrm{KL}(r \parallel p) +
  h(r(s)/p(s))$ derived from `PerStateAction.perStateReverseAction_eq_add_gaugeExcess` at unit
  total reference rate.
- `optimalPosterior`, `existsUnique_openSimplex_minimiser_gdsbmSimplexObjective`,
  `condOnSet_eq_convexShrinkage_of_isMinOn`, `tvDistFin_condOnSet_eq_shrinkageWeight_mul`,
  `tvDist_condOnSet_toMeasure_eq_shrinkageWeight_mul`: unique interior penalized minimizer for
  $\lambda > 0$, amino-acid convex shrinkage, and total-variation contraction.

## Source correspondence

Source file: `arxivmain.tex` (`arXiv:2610.31361v1`):

- Section `\label{sec:background}` and Remark `\label{rem:geometry}`: `AminoAcid`, `MaskedToken`,
  `PeptideSeq`, `allMaskedSeq`, `seqReplace`, `seqUnmask`, `IsEditEdge`, `editEdges`,
  `card_peptideSeq`, `card_editEdges`, `discreteGrad`, `pathEdgeSum`,
  `closedWalk_circulation_discreteGrad_eq_zero`, `discreteGrad_square_comm`,
  `exists_globalPotential_on_editEdges_iff_square_comm`, `edgeDiscreteGradLinearMap`,
  `ker_edgeDiscreteGradLinearMap`, `finrank_ker_edgeDiscreteGradLinearMap`,
  `finrank_range_edgeDiscreteGradLinearMap`, `finrank_quotient_edgeDiscreteGrad`,
  `exists_localVertexFamily_nonzero_square_circulation`.
- Section `\label{sec:gdsbm}`, equations `\label{eq:token-kernel}`, and Definition
  `\label{def:vertex}`: `localVertexControl`, `seqLocalControl`, `softmaxKernel`,
  `temperedRefKernel`, `controlledDist_temperedRefKernel_eq_softmaxKernel`,
  `sum_controlledDist_sub_mul_const_eq_zero`, `hasDerivAt_crossEntropy_controlledDist`,
  `freeControlClass`, `vertexControlClass`, `gdsbmControlObjective`, `gdsbmSimplexObjective`.
- Theorem `\label{thm:vertex}`(a)–(c), equations `\label{eq:vgauge}` and `\label{eq:shrink}`,
  Remark `\label{rem:shrink}`, and Appendix `\label{app:vertex}`: `controlledDist_eq_iff`,
  `existsUnique_vertexControlClass_orbit`, `mem_vertexControlClass_iff_exists_diff`,
  `vertexRecoveryControl`, `controlledDist_vertexRecoveryControl`,
  `image_controlledDist_vertexControlClass_eq_free`,
  `sInf_crossEntropy_vertexControlClass_eq_free`, `rate_vertexGaugePin_eq_exp_neg_mul`,
  `perStateReverseAction_eq_discreteKL_add_gaugeExcess`, `vertexAnchor_eq_zero_iff`,
  `gdsbmSimplexObjective_eq_explicit_decomp`, `optimalPosterior_stat_and_quadratic`,
  `existsUnique_openSimplex_minimiser_gdsbmSimplexObjective`,
  `condOnSet_eq_convexShrinkage_of_isMinOn`, `tvDistFin_condOnSet_eq_shrinkageWeight_mul`.

## Formalization Notes

In `arXiv:2610.31361v1`, Section `\label{sec:gdsbm}` introduces the
penalty weight under $\lambda \ge 0$, while Theorem `\label{thm:vertex}`(c) states existence of an
interior minimizer of $J(p)$ on the open simplex without restating $\lambda > 0$ (used in Appendix
`\label{app:vertex}`, Steps 2–3). At $\lambda = 0$, no interior minimizer exists on
`openSimplex T` (`not_exists_openSimplex_minimiser_at_zero_penalty`,
`esm2Vocab_not_exists_openSimplex_minimiser_at_zero`); among $\lambda \ge 0$, `0 < lam` is
necessary and sufficient (`exists_openSimplex_minimiser_iff_pos`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory InformationTheory ProbabilityTheory

namespace Papers.arxiv_2610_31361

/-! ### 1. Masked Peptide Sequence Space, Edit Graph, and Circulation Geometry -/

/-- The canonical alphabet of $20$ standard amino acids. -/
abbrev AminoAcid : Type := Fin 20

/-- The masked token alphabet $V \cup \{\mathsf{m}\}$ over an amino-acid alphabet $V$, where
`none` represents the mask token $\mathsf{m} \notin V$ and `some a` represents $a \in V$. -/
abbrev MaskedToken (V : Type*) : Type _ := Option V

/-- The space $\mathcal{X} = (V \cup \{\mathsf{m}\})^L$ of length-$L$ partially masked peptide
sequences over an amino-acid alphabet $V$. -/
abbrev PeptideSeq (V : Type*) (L : ℕ) : Type _ := Fin L → Option V

/-- The fully masked source sequence $\mathsf{m}^L \in (V \cup \{\mathsf{m}\})^L$. -/
def allMaskedSeq (V : Type*) (L : ℕ) : PeptideSeq V L := fun _ ↦ none
lemma allMaskedSeq_def (V : Type*) (L : ℕ) : allMaskedSeq V L = fun _ ↦ none := rfl
@[simp, grind =]
lemma allMaskedSeq_apply (V : Type*) {L : ℕ} (i : Fin L) : allMaskedSeq V L i = none := rfl

section SequenceOps

variable {V : Type*} {L : ℕ}

/-- Single-position token replacement $x^{i \leftarrow \tau}$, updating coordinate $i$ of $x$. -/
def seqReplace (x : PeptideSeq V L) (i : Fin L) (tok : Option V) : PeptideSeq V L :=
  Function.update x i tok
lemma seqReplace_def (x : PeptideSeq V L) (i : Fin L) (tok : Option V) :
    seqReplace x i tok = Function.update x i tok := rfl
@[simp, grind =] lemma seqReplace_same (x : PeptideSeq V L) (i : Fin L) (tok : Option V) :
    seqReplace x i tok i = tok := by simp [seqReplace]
@[simp, grind =] lemma seqReplace_ne (x : PeptideSeq V L) {i j : Fin L} (tok : Option V)
    (hne : j ≠ i) : seqReplace x i tok j = x j := by simp [seqReplace, hne]
@[simp, grind =] lemma seqReplace_self (x : PeptideSeq V L) (i : Fin L) :
    seqReplace x i (x i) = x := Function.update_eq_self i x

/-- Consecutive replacements at distinct residue positions commute. -/
lemma seqReplace_comm (x : PeptideSeq V L) {i j : Fin L} (hij : i ≠ j) (tok₁ tok₂ : Option V) :
    seqReplace (seqReplace x i tok₁) j tok₂ = seqReplace (seqReplace x j tok₂) i tok₁ := by
  simp only [seqReplace_def]; exact Function.update_comm hij tok₁ tok₂ x

/-- Unmasking transition $x^{i \leftarrow a}$ replacing position $i$ of $x$ by $a \in V$. -/
def seqUnmask (x : PeptideSeq V L) (i : Fin L) (a : V) : PeptideSeq V L :=
  seqReplace x i (some a)
lemma seqUnmask_def (x : PeptideSeq V L) (i : Fin L) (a : V) :
    seqUnmask x i a = seqReplace x i (some a) := rfl
@[simp, grind =] lemma seqUnmask_same (x : PeptideSeq V L) (i : Fin L) (a : V) :
    seqUnmask x i a i = some a := seqReplace_same x i (some a)
@[simp, grind =] lemma seqUnmask_ne (x : PeptideSeq V L) {i j : Fin L} (a : V) (hne : j ≠ i) :
    seqUnmask x i a j = x j := seqReplace_ne x (some a) hne

/-- Unmasking two distinct positions $i \neq j$ yields the same sequence in either order. -/
lemma seqUnmask_comm (x : PeptideSeq V L) {i j : Fin L} (hij : i ≠ j) (a b : V) :
    seqUnmask (seqUnmask x i a) j b = seqUnmask (seqUnmask x j b) i a :=
  seqReplace_comm x hij (some a) (some b)

/-- Directed edit-graph relation $(x, y) \in \mathcal{E}$: $y$ is obtained from $x$ by replacing
one masked position $i$ ($x_i = \mathsf{m}$) by one amino acid $a \in V$. -/
def IsEditEdge (x y : PeptideSeq V L) : Prop :=
  ∃ (i : Fin L) (a : V), x i = none ∧ y = seqUnmask x i a
lemma isEditEdge_def (x y : PeptideSeq V L) :
    IsEditEdge x y = ∃ (i : Fin L) (a : V), x i = none ∧ y = seqUnmask x i a := rfl
@[simp, grind =] lemma isEditEdge_iff {x y : PeptideSeq V L} :
    IsEditEdge x y ↔ ∃ (i : Fin L) (a : V), x i = none ∧ y = seqUnmask x i a := Iff.rfl

/-- No edit edge is a self-loop because an edit edge strictly decreases the mask count. -/
lemma IsEditEdge.ne {x y : PeptideSeq V L} (h : IsEditEdge x y) : x ≠ y := by
  rcases h with ⟨i, a, hxi, rfl⟩; intro heq
  have hcon := congr_fun heq i; simp [hxi] at hcon

/-- On a directed edit edge $(x, y)$, the unmasked position $i$ and inserted amino acid $a$ are
uniquely determined by $(x, y)$. -/
lemma isEditEdge_unique_witness {x : PeptideSeq V L} {i j : Fin L} {a b : V}
    (hxi : x i = none) (hxj : x j = none) (heq : seqUnmask x i a = seqUnmask x j b) :
    i = j ∧ a = b := by
  have hij : i = j := by
    by_contra hne
    have hcon := congr_fun heq i
    rw [seqUnmask_same, seqUnmask_ne x b hne, hxi] at hcon; simp at hcon
  subst hij
  have hcon := congr_fun heq i
  rw [seqUnmask_same, seqUnmask_same] at hcon
  exact ⟨rfl, Option.some.inj hcon⟩

end SequenceOps

/-- The finite set $\mathcal{E} \subset \mathcal{X} \times \mathcal{X}$ of directed unmasking
edges on length-$L$ sequences over a finite alphabet $V$. -/
def editEdges (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :
    Finset (PeptideSeq V L × PeptideSeq V L) :=
  let inst : DecidablePred (fun e : PeptideSeq V L × PeptideSeq V L ↦ IsEditEdge e.1 e.2) := by
    intro e; unfold IsEditEdge; infer_instance
  @Finset.filter _ _ inst Finset.univ

@[simp, grind =] lemma mem_editEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    {e : PeptideSeq V L × PeptideSeq V L} :
    e ∈ editEdges V L ↔ IsEditEdge e.1 e.2 := by simp [editEdges]

/-- Exact vertex count of $\mathcal{X} = (V \cup \{\mathsf{m}\})^L$:
$|\mathcal{X}| = (|V| + 1)^L$. -/
theorem card_peptideSeq (V : Type*) [Fintype V] (L : ℕ) :
    Fintype.card (PeptideSeq V L) = (Fintype.card V + 1) ^ L := by
  simp [PeptideSeq, Fintype.card_option]

private def maskedAtEquiv (V : Type*) {L : ℕ} (i : Fin L) :
    {x : PeptideSeq V L // x i = none} ≃ ({j : Fin L // j ≠ i} → Option V) where
  toFun x j := x.1 j.1
  invFun f := ⟨fun j ↦ if h : j = i then none else f ⟨j, h⟩, by simp⟩
  left_inv x := Subtype.ext <| funext fun j ↦ by
    dsimp only
    by_cases hj : j = i
    · subst hj; simp [x.2]
    · simp [hj]
  right_inv f := funext fun ⟨j, hj⟩ ↦ by simp [hj]

/-- Exact edge count of the sequence edit graph $\mathcal{E}$:
$|\mathcal{E}| = L |V| (|V| + 1)^{L - 1}$. -/
theorem card_editEdges (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :
    (editEdges V L).card = L * Fintype.card V * (Fintype.card V + 1) ^ (L - 1) := by
  let slice (p : Fin L × V) : Finset (PeptideSeq V L × PeptideSeq V L) :=
    (Finset.univ.filter (fun x : PeptideSeq V L ↦ x p.1 = none)).image
      (fun x ↦ (x, seqUnmask x p.1 p.2))
  have hbi : editEdges V L = (Finset.univ : Finset (Fin L × V)).biUnion slice := by
    ext ⟨x, y⟩
    simp only [mem_editEdges_iff, IsEditEdge, Finset.mem_biUnion, Finset.mem_univ, true_and,
      slice, Finset.mem_image, Finset.mem_filter, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨i, a, hxi, hy⟩ ↦ ⟨i, a, x, hxi, rfl, hy.symm⟩,
      fun ⟨i, a, _, hx', hxx, hy⟩ ↦ ⟨i, a, hxx ▸ hx', hxx ▸ hy.symm⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L × V))) slice := by
    rintro ⟨i₁, a₁⟩ _ ⟨i₂, a₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun ⟨x, y⟩ hm₁ hm₂ ↦ hne ?_
    simp only [slice, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq] at hm₁ hm₂
    rcases hm₁ with ⟨_, hx₁, rfl, hy₁⟩; rcases hm₂ with ⟨_, hx₂, rfl, hy₂⟩
    obtain ⟨rfl, rfl⟩ := isEditEdge_unique_witness hx₁ hx₂ (hy₁.trans hy₂.symm); rfl
  have hcard_slice (p : Fin L × V) : (slice p).card = (Fintype.card V + 1) ^ (L - 1) := by
    rcases p with ⟨i, a⟩; dsimp only [slice]
    have hsub : (Finset.univ.filter (fun x : PeptideSeq V L ↦ x i = none)).card =
        Fintype.card {x : PeptideSeq V L // x i = none} :=
      (Fintype.card_of_subtype _ (fun _ ↦ by simp)).symm
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ (Prod.mk.inj h).1), hsub,
      Fintype.card_congr (maskedAtEquiv V i), Fintype.card_fun, Fintype.card_option,
      show Fintype.card {j : Fin L // j ≠ i} = L - 1 by simp]
  rw [hbi, Finset.card_biUnion hdisj]; simp [hcard_slice, mul_assoc]

/-- Global discrete gradient $(\bar\nabla V)(x, y) = V(y) - V(x)$ of a potential $V$. -/
def discreteGrad {X : Type*} (Vpot : X → ℝ) (x y : X) : ℝ := Vpot y - Vpot x
lemma discreteGrad_def {X : Type*} (Vpot : X → ℝ) :
    discreteGrad Vpot = fun x y ↦ Vpot y - Vpot x := rfl
@[simp, grind =] lemma discreteGrad_apply {X : Type*} (Vpot : X → ℝ) (x y : X) :
    discreteGrad Vpot x y = Vpot y - Vpot x := rfl
@[grind =] lemma discreteGrad_self {X : Type*} (Vpot : X → ℝ) (x : X) :
    discreteGrad Vpot x x = 0 := sub_self (Vpot x)

/-- Linearity of the discrete gradient under addition of vertex potentials. -/
lemma discreteGrad_add {X : Type*} (V₁ V₂ : X → ℝ) (x y : X) :
    discreteGrad (fun z ↦ V₁ z + V₂ z) x y = discreteGrad V₁ x y + discreteGrad V₂ x y := by
  simp only [discreteGrad_apply]; ring

/-- Edge-sum functional accumulating a pairwise field `u` along a walk `x :: ys`. -/
def pathEdgeSum {X : Type*} (u : X → X → ℝ) : X → List X → ℝ
  | _, [] => 0
  | x, y :: ys => u x y + pathEdgeSum u y ys
@[simp, grind =] lemma pathEdgeSum_nil {X : Type*} (u : X → X → ℝ) (x : X) :
    pathEdgeSum u x [] = 0 := rfl
@[simp, grind =] lemma pathEdgeSum_cons {X : Type*} (u : X → X → ℝ) (x y : X) (ys : List X) :
    pathEdgeSum u x (y :: ys) = u x y + pathEdgeSum u y ys := rfl

/-- Telescoping identity: the edge sum of `discreteGrad Vpot` along any walk depends only on its
initial and terminal vertices. -/
theorem pathEdgeSum_discreteGrad {X : Type*} (Vpot : X → ℝ) (x : X) (ys : List X) :
    pathEdgeSum (discreteGrad Vpot) x ys =
      Vpot ((x :: ys).getLast (List.cons_ne_nil x ys)) - Vpot x := by
  induction ys generalizing x with
  | nil => simp
  | cons y zs ih =>
    rw [pathEdgeSum_cons, discreteGrad_apply, ih y, List.getLast_cons_cons]; ring

/-- Zero circulation: a global potential's discrete gradient integrates to zero around every
closed walk. -/
theorem closedWalk_circulation_discreteGrad_eq_zero {X : Type*} (Vpot : X → ℝ) (x : X)
    (ys : List X) (hclosed : (x :: ys).getLast (List.cons_ne_nil x ys) = x) :
    pathEdgeSum (discreteGrad Vpot) x ys = 0 := by
  rw [pathEdgeSum_discreteGrad, hclosed, sub_self]

/-- Square commutation identity: on an edit square $(i \leftarrow a, j \leftarrow b)$ with
$i \neq j$, a global discrete gradient accumulates the same control in either unmasking order. -/
theorem discreteGrad_square_comm {V : Type*} {L : ℕ} (Vpot : PeptideSeq V L → ℝ)
    (x : PeptideSeq V L) {i j : Fin L} (hij : i ≠ j) (a b : V) :
    discreteGrad Vpot x (seqUnmask x i a) +
        discreteGrad Vpot (seqUnmask x i a) (seqUnmask (seqUnmask x i a) j b) =
      discreteGrad Vpot x (seqUnmask x j b) +
        discreteGrad Vpot (seqUnmask x j b) (seqUnmask (seqUnmask x j b) i a) := by
  rw [seqUnmask_comm x hij a b]; simp only [discreteGrad_apply]; ring

private def prefixMasked {V : Type*} {L : ℕ} (k : ℕ) (x : PeptideSeq V L) : PeptideSeq V L :=
  fun j ↦ if j.1 < k then x j else none

private lemma prefixMasked_zero {V : Type*} {L : ℕ} (x : PeptideSeq V L) :
    prefixMasked 0 x = allMaskedSeq V L := funext fun j ↦ by simp [prefixMasked, allMaskedSeq]

private lemma prefixMasked_self {V : Type*} {L : ℕ} (x : PeptideSeq V L) :
    prefixMasked L x = x := funext fun j ↦ by simp [prefixMasked, j.2]

private lemma prefixMasked_succ_of_none {V : Type*} {L : ℕ} {k : Fin L} {x : PeptideSeq V L}
    (hxk : x k = none) : prefixMasked (k.1 + 1) x = prefixMasked k.1 x := funext fun j ↦ by
  by_cases hjk : j = k
  · subst hjk; simp [prefixMasked, hxk]
  · simp [prefixMasked, show (j.1 < k.1 + 1 ↔ j.1 < k.1) from
      ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Fin.val_ne_of_ne hjk), Nat.lt_succ_of_lt⟩]

private lemma prefixMasked_succ_of_some {V : Type*} {L : ℕ} {k : Fin L} {x : PeptideSeq V L}
    {b : V} (hxk : x k = some b) :
    prefixMasked (k.1 + 1) x = seqUnmask (prefixMasked k.1 x) k b := funext fun j ↦ by
  by_cases hjk : j = k
  · subst hjk; simp [prefixMasked, hxk]
  · rw [seqUnmask_ne _ _ hjk]; simp [prefixMasked, show (j.1 < k.1 + 1 ↔ j.1 < k.1) from
      ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Fin.val_ne_of_ne hjk), Nat.lt_succ_of_lt⟩]

private lemma prefixMasked_seqUnmask_of_le {V : Type*} {L : ℕ} {k : ℕ} (x : PeptideSeq V L)
    {i : Fin L} (hki : k ≤ i.1) (a : V) :
    prefixMasked k (seqUnmask x i a) = prefixMasked k x := funext fun j ↦ by
  simp only [prefixMasked]; split_ifs with hj
  · exact seqUnmask_ne x a fun h ↦ by subst h; omega
  · rfl

private lemma prefixMasked_seqUnmask_of_gt {V : Type*} {L : ℕ} {k : ℕ} (x : PeptideSeq V L)
    {i : Fin L} (hik : i.1 < k) (a : V) :
    prefixMasked k (seqUnmask x i a) = seqUnmask (prefixMasked k x) i a := funext fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp [prefixMasked, hik]
  · rw [seqUnmask_ne _ _ hji]; simp only [prefixMasked]; split_ifs with hj
    · exact seqUnmask_ne x a hji
    · rfl

/-- Square-commutation characterization of global discrete gradients on the sequence edit graph:
an edge field $u$ agrees on $\mathcal{E}$ with $\bar\nabla V$ for some global potential
$V : \mathcal{X} \to \mathbb{R}$ if and only if $u$ commutes around every unmasking square
$(i \leftarrow a, j \leftarrow b)$ at distinct masked positions $i \neq j$ ($x_i = x_j =
\mathsf{m}$). -/
theorem exists_globalPotential_on_editEdges_iff_square_comm {V : Type*} {L : ℕ}
    (u : PeptideSeq V L → PeptideSeq V L → ℝ) :
    (∃ Vpot : PeptideSeq V L → ℝ, ∀ x y, IsEditEdge x y → u x y = discreteGrad Vpot x y) ↔
      ∀ (x : PeptideSeq V L) (i j : Fin L), i ≠ j → x i = none → x j = none → ∀ a b : V,
        u x (seqUnmask x i a) + u (seqUnmask x i a) (seqUnmask (seqUnmask x i a) j b) =
          u x (seqUnmask x j b) + u (seqUnmask x j b) (seqUnmask (seqUnmask x j b) i a) := by
  refine ⟨fun ⟨Vpot, hV⟩ x i j hij hxi hxj a b ↦ ?_, fun hsq ↦ ?_⟩
  · rw [hV x (seqUnmask x i a) ⟨i, a, hxi, rfl⟩,
      hV (seqUnmask x i a) (seqUnmask (seqUnmask x i a) j b)
        ⟨j, b, by rw [seqUnmask_ne x a hij.symm, hxj], rfl⟩,
      hV x (seqUnmask x j b) ⟨j, b, hxj, rfl⟩,
      hV (seqUnmask x j b) (seqUnmask (seqUnmask x j b) i a)
        ⟨i, a, by rw [seqUnmask_ne x b hij, hxi], rfl⟩]
    exact discreteGrad_square_comm Vpot x hij a b
  · let step (x : PeptideSeq V L) (k : Fin L) : ℝ :=
      match x k with
      | none => 0
      | some b => u (prefixMasked k.1 x) (seqUnmask (prefixMasked k.1 x) k b)
    refine ⟨fun x ↦ ∑ k : Fin L, step x k, ?_⟩
    rintro x _ ⟨i, a, hxi, rfl⟩
    let g (m : ℕ) : ℝ :=
      if m ≤ i.1 then 0 else u (prefixMasked m x) (seqUnmask (prefixMasked m x) i a)
    have hterm (k : Fin L) : step (seqUnmask x i a) k - step x k = g (k.1 + 1) - g k.1 := by
      rcases lt_trichotomy k.1 i.1 with hlt | heq | hgt
      · have hne : k ≠ i := fun h ↦ by subst h; omega
        simp only [step, seqUnmask_ne x a hne, prefixMasked_seqUnmask_of_le x hlt.le a, g, hlt.le,
          show k.1 + 1 ≤ i.1 from hlt, ↓reduceIte, sub_self]
      · rcases Fin.ext heq with rfl
        simp only [step, seqUnmask_same, hxi, prefixMasked_seqUnmask_of_le x le_rfl a, g, le_rfl,
          show ¬ (k.1 + 1 ≤ k.1) by omega, ↓reduceIte, sub_zero, prefixMasked_succ_of_none hxi]
      · have hne : k ≠ i := fun h ↦ by subst h; omega
        have h1 : ¬ (k.1 ≤ i.1) := by omega
        have h2 : ¬ (k.1 + 1 ≤ i.1) := by omega
        cases hxk : x k with
        | none =>
          simp only [step, seqUnmask_ne x a hne, hxk, g, h1, h2, ↓reduceIte,
            prefixMasked_succ_of_none hxk, sub_self]
        | some b =>
          have hcomm := hsq (prefixMasked k.1 x) i k hne.symm
            (by simp [prefixMasked, hgt, hxi]) (by simp [prefixMasked]) a b
          simp only [step, seqUnmask_ne x a hne, hxk, prefixMasked_seqUnmask_of_gt x hgt a, g, h1,
            h2, ↓reduceIte, prefixMasked_succ_of_some hxk]
          linarith
    have htele : (∑ k : Fin L, (g (k.1 + 1) - g k.1)) = g L - g 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m) L]; exact Finset.sum_range_sub g L
    rw [discreteGrad_apply, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k,
      htele]
    simp [g, not_le.mpr i.2, prefixMasked_self]

/-- Linear discrete-gradient operator $V \mapsto \bar\nabla V|_{\mathcal{E}}$ from vertex
potentials on $\mathcal{X}$ to edge fields on $\mathcal{E}$. -/
def edgeDiscreteGradLinearMap (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :
    (PeptideSeq V L → ℝ) →ₗ[ℝ] (editEdges V L → ℝ) where
  toFun Vpot e := discreteGrad Vpot e.1.1 e.1.2
  map_add' V₁ V₂ := by ext e; simp [discreteGrad_apply]; ring
  map_smul' c Vpot := by ext e; simp [discreteGrad_apply]; ring

@[simp, grind =]
lemma edgeDiscreteGradLinearMap_apply {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Vpot : PeptideSeq V L → ℝ) (e : editEdges V L) :
    edgeDiscreteGradLinearMap V L Vpot e = discreteGrad Vpot e.1.1 e.1.2 := rfl

/-- The kernel of `edgeDiscreteGradLinearMap V L` is the subspace of constant vertex potentials
on $\mathcal{X}$. -/
theorem ker_edgeDiscreteGradLinearMap (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :
    LinearMap.ker (edgeDiscreteGradLinearMap V L) =
      LinearMap.range (Algebra.linearMap ℝ (PeptideSeq V L → ℝ)) := by
  ext Vpot; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hker ↦ ⟨Vpot (allMaskedSeq V L), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hpref (k : ℕ) (hk : k ≤ L) (x : PeptideSeq V L) :
        Vpot (prefixMasked k x) = Vpot (allMaskedSeq V L) := by
      induction k with
      | zero => rw [prefixMasked_zero]
      | succ m ih =>
        let idx : Fin L := ⟨m, hk⟩
        have hidx : idx.1 = m := rfl
        cases hx : x idx with
        | none =>
          rw [← hidx, prefixMasked_succ_of_none hx, hidx]; exact ih (Nat.le_of_succ_le hk)
        | some b =>
          have hed : IsEditEdge (prefixMasked m x) (prefixMasked (m + 1) x) :=
            ⟨idx, b, by simp [prefixMasked, idx], by rw [← hidx, prefixMasked_succ_of_some hx]⟩
          have he0 := congr_fun hker ⟨(prefixMasked m x, prefixMasked (m + 1) x),
            mem_editEdges_iff.mpr hed⟩
          simp only [edgeDiscreteGradLinearMap_apply, discreteGrad_apply, Pi.zero_apply,
            sub_eq_zero] at he0
          exact he0.trans (ih (Nat.le_of_succ_le hk))
    funext x
    simpa [prefixMasked_self] using (hpref L le_rfl x).symm
  · subst hc; ext e; simp [discreteGrad_apply]

/-- The kernel of `edgeDiscreteGradLinearMap V L` has dimension $1$. -/
theorem finrank_ker_edgeDiscreteGradLinearMap (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :
    Module.finrank ℝ (LinearMap.ker (edgeDiscreteGradLinearMap V L)) = 1 := by
  have hinj : Function.Injective (Algebra.linearMap ℝ (PeptideSeq V L → ℝ)) := fun c₁ c₂ h ↦ by
    simpa using congr_fun h (allMaskedSeq V L)
  rw [ker_edgeDiscreteGradLinearMap, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

/-- The subspace of global discrete-gradient edge fields on $\mathcal{E}$ has dimension
$|\mathcal{X}| - 1 = (|V| + 1)^L - 1$. -/
theorem finrank_range_edgeDiscreteGradLinearMap (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :
    Module.finrank ℝ (LinearMap.range (edgeDiscreteGradLinearMap V L)) =
      (Fintype.card V + 1) ^ L - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (edgeDiscreteGradLinearMap V L)
  rw [finrank_ker_edgeDiscreteGradLinearMap, Module.finrank_pi, card_peptideSeq] at hrn; omega

/-- Rotational codimension of global discrete gradients in the space of free edge fields on
$\mathcal{E}$: the quotient space has dimension $|\mathcal{E}| - |\mathcal{X}| + 1 =
L |V| (|V| + 1)^{L - 1} - (|V| + 1)^L + 1$. -/
theorem finrank_quotient_edgeDiscreteGrad (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :
    Module.finrank ℝ ((editEdges V L → ℝ) ⧸ LinearMap.range (edgeDiscreteGradLinearMap V L)) =
        (editEdges V L).card + 1 - Fintype.card (PeptideSeq V L) ∧
      (Module.finrank ℝ
          ((editEdges V L → ℝ) ⧸ LinearMap.range (edgeDiscreteGradLinearMap V L)) : ℤ) =
        (L * Fintype.card V * (Fintype.card V + 1) ^ (L - 1) : ℤ) -
          ((Fintype.card V + 1) ^ L : ℤ) + 1 := by
  have hquot := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (edgeDiscreteGradLinearMap V L))
  have hposX : 1 ≤ Fintype.card (PeptideSeq V L) := Fintype.card_pos_iff.mpr ⟨allMaskedSeq V L⟩
  rw [finrank_range_edgeDiscreteGradLinearMap, ← card_peptideSeq, Module.finrank_pi,
    Fintype.card_coe] at hquot
  have hnat : Module.finrank ℝ
      ((editEdges V L → ℝ) ⧸ LinearMap.range (edgeDiscreteGradLinearMap V L)) +
      Fintype.card (PeptideSeq V L) = (editEdges V L).card + 1 := by omega
  have hint : (Module.finrank ℝ
      ((editEdges V L → ℝ) ⧸ LinearMap.range (edgeDiscreteGradLinearMap V L)) : ℤ) +
      (Fintype.card (PeptideSeq V L) : ℤ) = ((editEdges V L).card : ℤ) + 1 := by
    exact_mod_cast hnat
  rw [card_peptideSeq, card_editEdges] at hint; push_cast at hint
  exact ⟨by omega, by linarith⟩

/-- Local vertex-potential control reading $u(a) = \tilde v(a) - \tilde v(s)$ at current token $s$
from a per-state energy head output $\tilde v : T \to \mathbb{R}$. -/
def localVertexControl {T : Type*} (vTilde : T → ℝ) (s a : T) : ℝ := vTilde a - vTilde s
lemma localVertexControl_def {T : Type*} (vTilde : T → ℝ) (s : T) :
    localVertexControl vTilde s = fun a ↦ vTilde a - vTilde s := rfl
@[simp, grind =] lemma localVertexControl_apply {T : Type*} (vTilde : T → ℝ) (s a : T) :
    localVertexControl vTilde s a = vTilde a - vTilde s := rfl
@[grind =] lemma localVertexControl_self {T : Type*} (vTilde : T → ℝ) (s : T) :
    localVertexControl vTilde s s = 0 := sub_self (vTilde s)
@[simp, grind =] lemma localVertexControl_zero {T : Type*} (s : T) :
    localVertexControl (0 : T → ℝ) s = 0 := by ext a; simp

/-- Sequence-level local vertex control $u_\theta(x, x^{i \leftarrow \tau}) =
\tilde v(x, i)_\tau - \tilde v(x, i)_{x_i}$ induced by a local energy head. -/
def seqLocalControl {V : Type*} {L : ℕ} (head : PeptideSeq V L → Fin L → Option V → ℝ)
    (x : PeptideSeq V L) (i : Fin L) (tok : Option V) : ℝ :=
  localVertexControl (head x i) (x i) tok
lemma seqLocalControl_def {V : Type*} {L : ℕ} (head : PeptideSeq V L → Fin L → Option V → ℝ)
    (x : PeptideSeq V L) (i : Fin L) (tok : Option V) :
    seqLocalControl head x i tok = head x i tok - head x i (x i) := rfl
@[simp, grind =] lemma seqLocalControl_self {V : Type*} {L : ℕ}
    (head : PeptideSeq V L → Fin L → Option V → ℝ) (x : PeptideSeq V L) (i : Fin L) :
    seqLocalControl head x i (x i) = 0 := localVertexControl_self (head x i) (x i)

/-- Whenever a local head evaluates a global potential $V$ on single-residue replacements
$x^{i \leftarrow \tau}$, `seqLocalControl` coincides with `discreteGrad Vpot`. -/
lemma seqLocalControl_eq_discreteGrad {V : Type*} {L : ℕ} (Vpot : PeptideSeq V L → ℝ)
    (x : PeptideSeq V L) (i : Fin L) (tok : Option V) :
    seqLocalControl (fun z j t ↦ Vpot (seqReplace z j t)) x i tok =
      discreteGrad Vpot x (seqReplace x i tok) := by
  simp [seqLocalControl_def, discreteGrad_apply, seqReplace_self]

/-- Pinning the gauge locally at each state does not enforce zero curl across states: on length-$2$
sequences over `AminoAcid`, there exists a local energy head whose `seqLocalControl` has nonzero
circulation around an unmasking square. -/
theorem exists_localVertexFamily_nonzero_square_circulation :
    ∃ (head : PeptideSeq AminoAcid 2 → Fin 2 → Option AminoAcid → ℝ),
      let x := allMaskedSeq AminoAcid 2
      seqLocalControl head x 0 (some 0) + seqLocalControl head (seqUnmask x 0 0) 1 (some 0) ≠
        seqLocalControl head x 1 (some 0) + seqLocalControl head (seqUnmask x 1 0) 0 (some 0) := by
  classical
  let x₀ := allMaskedSeq AminoAcid 2; let y₀ := seqUnmask x₀ 0 (0 : AminoAcid)
  refine ⟨fun z k tok ↦ if z = y₀ ∧ k = 1 ∧ tok = some (0 : AminoAcid) then 1 else 0, ?_⟩
  intro x
  have hy_ne_x : y₀ ≠ x₀ := (IsEditEdge.ne ⟨0, 0, rfl, rfl⟩).symm
  have hz_ne_y : seqUnmask x₀ 1 (0 : AminoAcid) ≠ y₀ := fun h ↦ by
    simpa [y₀, x₀] using congr_fun h 0
  simp [seqLocalControl_def, x, x₀, y₀, hy_ne_x.symm, hz_ne_y]

/-! ### 2. Softmax Token Kernel, Cross-Entropy, Logit Gradient, and Control Classes -/

section TokenVocabulary
variable {T : Type*}

/-- The free control class $\mathcal{U}_{\mathrm{free}} = \mathbb{R}^T$ (MadSBM). -/
def freeControlClass (T : Type*) : Set (T → ℝ) := Set.univ
lemma freeControlClass_def (T : Type*) : freeControlClass T = Set.univ := rfl
@[simp] lemma mem_freeControlClass (T : Type*) (u : T → ℝ) : u ∈ freeControlClass T := trivial

/-- The vertex control class $\mathcal{U}_{\mathrm{vtx}} = \{u \in \mathbb{R}^T : u(s) = 0\}$
pinning the control to zero at the current token $s$. -/
def vertexControlClass (s : T) : Set (T → ℝ) := {u | u s = 0}
lemma vertexControlClass_def (s : T) : vertexControlClass s = {u | u s = 0} := rfl
@[simp, grind =] lemma mem_vertexControlClass_iff {s : T} {u : T → ℝ} :
    u ∈ vertexControlClass s ↔ u s = 0 := Iff.rfl

/-- Every `localVertexControl vTilde s` lies in `vertexControlClass s`. -/
lemma localVertexControl_mem_vertexControlClass (vTilde : T → ℝ) (s : T) :
    localVertexControl vTilde s ∈ vertexControlClass s := localVertexControl_self vTilde s

/-- Canonical gauge-pinning projection $u \mapsto u - u_s \mathbf{1}$ onto
`vertexControlClass s`. -/
def vertexGaugePin (s : T) (u : T → ℝ) (a : T) : ℝ := u a - u s
lemma vertexGaugePin_def (s : T) (u : T → ℝ) : vertexGaugePin s u = fun a ↦ u a - u s := rfl
@[simp, grind =] lemma vertexGaugePin_apply (s : T) (u : T → ℝ) (a : T) :
    vertexGaugePin s u a = u a - u s := rfl
lemma vertexGaugePin_mem_vertexControlClass (s : T) (u : T → ℝ) :
    vertexGaugePin s u ∈ vertexControlClass s := by simp

/-- A control lies in `vertexControlClass s` if and only if it is the local difference
$v(a) - v(s)$ of a star potential $v : T \to \mathbb{R}$. -/
theorem mem_vertexControlClass_iff_exists_diff (s : T) (u : T → ℝ) :
    u ∈ vertexControlClass s ↔ ∃ v : T → ℝ, ∀ a, u a = v a - v s := by
  rw [mem_vertexControlClass_iff]
  exact ⟨fun hus ↦ ⟨u, fun a ↦ by simp [hus]⟩, fun ⟨v, hv⟩ ↦ by simpa using hv s⟩

/-- Rate-level factor between a free control $u$ and its vertex-gauge projection
$u - u_s \mathbf{1}$: the controlled transition rates differ by the state scalar $e^{-u_s}$. -/
theorem rate_vertexGaugePin_eq_exp_neg_mul (R0 u : T → ℝ) (s a : T) :
    R0 a * Real.exp (vertexGaugePin s u a) = Real.exp (- u s) * (R0 a * Real.exp (u a)) := by
  rw [vertexGaugePin_apply, sub_eq_add_neg, Real.exp_add]; ring

/-- Explicit vertex-gauge control $u_a = \log\big((p_a / r_a) / (p_s / r_s)\big)$ recovering an
interior token conditional $p$ from reference $r$. -/
noncomputable def vertexRecoveryControl (r : T → ℝ) (s : T) (p : T → ℝ) (a : T) : ℝ :=
  Real.log ((p a / r a) / (p s / r s))
lemma vertexRecoveryControl_def (r : T → ℝ) (s : T) (p : T → ℝ) (a : T) :
    vertexRecoveryControl r s p a = Real.log ((p a / r a) / (p s / r s)) := rfl
lemma vertexRecoveryControl_mem_vertexControlClass {r p : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hp_pos : ∀ y, 0 < p y) (s : T) :
    vertexRecoveryControl r s p ∈ vertexControlClass s := by
  rw [mem_vertexControlClass_iff, vertexRecoveryControl_def,
    div_self (ne_of_gt (div_pos (hp_pos s) (hr_pos s))), Real.log_one]

end TokenVocabulary

/-- The open probability simplex $\{p : T \to \mathbb{R} \mid (\forall y, 0 < p(y)) \wedge
\sum_y p(y) = 1\}$. -/
def openSimplex (T : Type*) [Fintype T] : Set (T → ℝ) := {p | (∀ y, 0 < p y) ∧ ∑ y, p y = 1}
lemma openSimplex_def (T : Type*) [Fintype T] :
    openSimplex T = {p | (∀ y, 0 < p y) ∧ ∑ y, p y = 1} := rfl

section FiniteVocabulary
variable {T : Type*} [Fintype T]

/-- Softmax probability kernel $\mathrm{softmax}_y(\ell) = e^{\ell_y} / \sum_{y'} e^{\ell_{y'}}$
over a finite vocabulary $T$. -/
noncomputable def softmaxKernel (logits : T → ℝ) (y : T) : ℝ :=
  Real.exp (logits y) / ∑ y', Real.exp (logits y')
lemma softmaxKernel_def (logits : T → ℝ) :
    softmaxKernel logits = fun y ↦ Real.exp (logits y) / ∑ y', Real.exp (logits y') := rfl
@[simp, grind =] lemma softmaxKernel_apply (logits : T → ℝ) (y : T) :
    softmaxKernel logits y = Real.exp (logits y) / ∑ y', Real.exp (logits y') := rfl

/-- Every coordinate of `softmaxKernel logits` is strictly positive. -/
lemma softmaxKernel_pos (logits : T → ℝ) (y : T) : 0 < softmaxKernel logits y :=
  div_pos (Real.exp_pos (logits y))
    (Finset.sum_pos (fun y' _ ↦ Real.exp_pos (logits y')) ⟨y, Finset.mem_univ y⟩)

/-- On a nonempty finite vocabulary, `softmaxKernel logits` sums to $1$. -/
lemma sum_softmaxKernel_eq_one [Nonempty T] (logits : T → ℝ) :
    ∑ y, softmaxKernel logits y = 1 := by
  obtain ⟨y₀⟩ := ‹Nonempty T›
  have hsum := Finset.sum_pos (fun y' _ ↦ Real.exp_pos (logits y')) ⟨y₀, Finset.mem_univ y₀⟩
  simp only [softmaxKernel_apply, ← Finset.sum_div]; exact div_self (ne_of_gt hsum)

/-- Tempered reference token kernel $r(y) = \mathrm{softmax}_y(\beta \cdot \ell)$. -/
noncomputable def temperedRefKernel (beta : ℝ) (logits : T → ℝ) : T → ℝ :=
  softmaxKernel (fun y ↦ beta * logits y)
lemma temperedRefKernel_def (beta : ℝ) (logits : T → ℝ) :
    temperedRefKernel beta logits = softmaxKernel (fun y ↦ beta * logits y) := rfl
@[simp, grind =] lemma temperedRefKernel_apply (beta : ℝ) (logits : T → ℝ) (y : T) :
    temperedRefKernel beta logits y = softmaxKernel (fun y' ↦ beta * logits y') y := rfl

/-- Equivalence of multiplicative rate tilting and additive logit tilting: tilting
`temperedRefKernel beta logits` by $e^{u}$ produces `softmaxKernel (beta * logits + u)`. -/
theorem controlledDist_temperedRefKernel_eq_softmaxKernel (beta : ℝ) (logits u : T → ℝ) :
    controlledDist (temperedRefKernel beta logits) u =
      softmaxKernel (fun y ↦ beta * logits y + u y) := funext fun y ↦ by
  have hZ₀ : ∑ y', Real.exp (beta * logits y') ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun y' _ ↦ Real.exp_pos _) ⟨y, Finset.mem_univ y⟩)
  have hnum (b : T) : temperedRefKernel beta logits b * Real.exp (u b) =
      Real.exp (beta * logits b + u b) / ∑ y', Real.exp (beta * logits y') := by
    rw [temperedRefKernel_apply, softmaxKernel_apply, Real.exp_add, div_mul_eq_mul_div]
  simp only [controlledDist_apply, controlledPartition_def, hnum, ← Finset.sum_div,
    softmaxKernel_apply]
  exact div_div_div_cancel_right₀ hZ₀ _ _

/-- At zero initialization ($u = 0$), `controlledDist r 0` coincides with normalized $r$. -/
theorem controlledDist_zero {r : T → ℝ} (hr_sum : ∑ y, r y = 1) : controlledDist r 0 = r := by
  ext y; simp [controlledDist_apply, controlledPartition_def, hr_sum]

/-- At zero initialization of a local energy head ($\tilde v = 0$), the induced posterior equals
the reference $r$. -/
theorem controlledDist_localVertexControl_zero {r : T → ℝ} (hr_sum : ∑ y, r y = 1) (s : T) :
    controlledDist r (localVertexControl 0 s) = r := by
  rw [localVertexControl_zero, controlledDist_zero hr_sum]

@[simp, grind =] lemma mem_openSimplex_iff {p : T → ℝ} :
    p ∈ openSimplex T ↔ (∀ y, 0 < p y) ∧ ∑ y, p y = 1 := Iff.rfl
lemma isProbDist_of_mem_openSimplex {p : T → ℝ} (hp : p ∈ openSimplex T) : IsProbDist p :=
  ⟨fun y ↦ le_of_lt (hp.1 y), hp.2⟩

private lemma nonempty_of_sum_eq_one {r : T → ℝ} (hr_sum : ∑ y, r y = 1) : Nonempty T := by
  by_contra! h; linarith [show (∑ y : T, r y) = 0 by simp]

private lemma unit_controlledPartition_pos {r : T → ℝ} (hr_pos : ∀ y, 0 < r y)
    (hr_sum : ∑ y, r y = 1) (u : T → ℝ) : 0 < controlledPartition r u :=
  controlledPartition_pos (fun y ↦ (hr_pos y).le)
    (by rw [totalRefRate_def, hr_sum]; exact zero_lt_one) u

/-- For a strictly positive normalized reference $r$, `controlledDist r u` lies in
`openSimplex T` for every control $u$. -/
theorem controlledDist_mem_openSimplex {r : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) (u : T → ℝ) :
    controlledDist r u ∈ openSimplex T := by
  have hν : 0 < totalRefRate r := by rw [totalRefRate_def, hr_sum]; exact zero_lt_one
  exact ⟨fun y ↦ (controlledDist_pos_iff (fun z ↦ (hr_pos z).le) hν u y).mpr (hr_pos y),
    sum_controlledDist (fun z ↦ (hr_pos z).le) hν u⟩

private lemma crossEntropy_nonneg_of_mem_openSimplex {q p : T → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hp : p ∈ openSimplex T) : 0 ≤ crossEntropy q p := by
  rw [crossEntropy_def, ← Finset.sum_neg_distrib]; refine Finset.sum_nonneg fun y _ ↦ ?_
  nlinarith [hq_nonneg y, Real.log_nonpos (hp.1 y).le ((isProbDist_of_mem_openSimplex hp).le_one y)]

/-- The logit-space cross-entropy gradient $p_\theta[u] - q$ sums to zero and is orthogonal to
every constant shift $c \mathbf{1}$. -/
theorem sum_controlledDist_sub_mul_const_eq_zero {q r : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) (hq_sum : ∑ y, q y = 1) (u : T → ℝ) (c : ℝ) :
    ∑ y, (controlledDist r u y - q y) * c = 0 := by
  rw [← Finset.sum_mul, Finset.sum_sub_distrib,
    (controlledDist_mem_openSimplex hr_pos hr_sum u).2, hq_sum, sub_self, zero_mul]

/-- Directional derivative of the cross-entropy $u \mapsto \mathrm{CE}(q, p_\theta[u])$ along any
perturbation $\delta : T \to \mathbb{R}$ equals $\sum_y (p_\theta[u](y) - q(y)) \delta(y)$. -/
theorem hasDerivAt_crossEntropy_controlledDist {q r : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) (hq_sum : ∑ y, q y = 1) (u δ : T → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ crossEntropy q (controlledDist r (fun y ↦ u y + ε * δ y)))
      (∑ y, (controlledDist r u y - q y) * δ y) 0 := by
  have hZ (ε : ℝ) : 0 < controlledPartition r (fun y ↦ u y + ε * δ y) :=
    unit_controlledPartition_pos hr_pos hr_sum _
  have hfun : (fun ε : ℝ ↦ crossEntropy q (controlledDist r (fun y ↦ u y + ε * δ y))) =
      fun ε : ℝ ↦ ((- ∑ y, q y * Real.log (r y)) - ∑ y, q y * u y) + ε * (- ∑ y, q y * δ y) +
        Real.log (controlledPartition r (fun y ↦ u y + ε * δ y)) := funext fun ε ↦ by
    have hlog (y : T) : Real.log (controlledDist r (fun y' ↦ u y' + ε * δ y') y) =
        Real.log (r y) + u y + ε * δ y -
          Real.log (controlledPartition r (fun y' ↦ u y' + ε * δ y')) := by
      rw [controlledDist_apply,
        Real.log_div (ne_of_gt (mul_pos (hr_pos y) (Real.exp_pos _))) (ne_of_gt (hZ ε)),
        Real.log_mul (ne_of_gt (hr_pos y)) (ne_of_gt (Real.exp_pos _)), Real.log_exp]; ring
    have hmul (y : T) : q y * (ε * δ y) = ε * (q y * δ y) := by ring
    simp only [crossEntropy_def, hlog, mul_sub, mul_add, hmul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq_sum, one_mul]; ring
  rw [hfun]
  have hlin : HasDerivAt (fun ε : ℝ ↦ ((- ∑ y, q y * Real.log (r y)) - ∑ y, q y * u y) +
      ε * (- ∑ y, q y * δ y)) (- ∑ y, q y * δ y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (- ∑ y, q y * δ y)).const_add
      ((- ∑ y, q y * Real.log (r y)) - ∑ y, q y * u y)
  have hpart : HasDerivAt (fun ε : ℝ ↦ controlledPartition r (fun y ↦ u y + ε * δ y))
      (∑ b, r b * (Real.exp (u b) * δ b)) 0 := by
    have hterm : ∀ b ∈ (Finset.univ : Finset T),
        HasDerivAt (fun ε : ℝ ↦ r b * Real.exp (u b + ε * δ b))
          (r b * (Real.exp (u b) * δ b)) 0 := fun b _ ↦ by
      have hin : HasDerivAt (fun ε : ℝ ↦ u b + ε * δ b) (δ b) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ b)).const_add (u b)
      simpa using ((Real.hasDerivAt_exp (u b + 0 * δ b)).comp 0 hin).const_mul (r b)
    simpa [controlledPartition_def] using HasDerivAt.fun_sum hterm
  have hlogZ : HasDerivAt (fun ε : ℝ ↦ Real.log (controlledPartition r (fun y ↦ u y + ε * δ y)))
      ((∑ b, r b * (Real.exp (u b) * δ b)) / controlledPartition r u) 0 := by
    simpa [show controlledPartition r (fun y ↦ u y + (0 : ℝ) * δ y) = controlledPartition r u by
      simp] using hpart.log (ne_of_gt (hZ 0))
  convert hlin.add hlogZ using 1
  simp only [controlledDist_apply, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
    ← Finset.sum_div, mul_assoc]; ring

/-! ### 3. Vertex Gauge Expressiveness and Orbit Pinning -/

/-- Two controls induce the same controlled distribution under a strictly positive normalized
reference if and only if their difference is a constant shift $c \mathbf{1}$. -/
theorem controlledDist_eq_iff {r : T → ℝ} (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    {u w : T → ℝ} : controlledDist r u = controlledDist r w ↔ ∃ c : ℝ, ∀ a, u a - w a = c := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hZu := unit_controlledPartition_pos hr_pos hr_sum u
    have hZw := unit_controlledPartition_pos hr_pos hr_sum w
    refine ⟨Real.log (controlledPartition r u / controlledPartition r w), fun a ↦ ?_⟩
    have ha := congr_fun heq a; simp only [controlledDist_apply] at ha
    have hexp_eq : Real.exp (u a) =
        Real.exp (w a + Real.log (controlledPartition r u / controlledPartition r w)) := by
      rw [Real.exp_add, Real.exp_log (div_pos hZu hZw), ← mul_div_assoc]
      have hmul := (div_eq_div_iff (ne_of_gt hZu) (ne_of_gt hZw)).mp ha
      exact eq_div_of_mul_eq (ne_of_gt hZw) (mul_left_cancel₀ (ne_of_gt (hr_pos a)) (by linarith))
    linarith [Real.exp_injective hexp_eq]
  · rw [show u = fun a ↦ w a + c from funext fun a ↦ by linarith [hc a], controlledDist_add_const]

/-- Every gauge orbit $u + \mathbb{R}\mathbf{1}$ meets `vertexControlClass s` in a unique element,
namely `vertexGaugePin s u = fun a ↦ u a - u s`, preserving `controlledDist`. -/
theorem existsUnique_vertexControlClass_orbit {r : T → ℝ} (hr_pos : ∀ y, 0 < r y)
    (hr_sum : ∑ y, r y = 1) (s : T) (u : T → ℝ) :
    ∃! w, w ∈ vertexControlClass s ∧ controlledDist r w = controlledDist r u := by
  refine ⟨vertexGaugePin s u, ⟨vertexGaugePin_mem_vertexControlClass s u, ?_⟩, fun w ⟨hws, hp⟩ ↦ ?_⟩
  · rw [show vertexGaugePin s u = fun a ↦ u a + -u s from funext fun a ↦ by simp [sub_eq_add_neg],
      controlledDist_add_const]
  · rw [mem_vertexControlClass_iff] at hws
    obtain ⟨c, hc⟩ := (controlledDist_eq_iff hr_pos hr_sum).mp hp.symm
    ext a; simp only [vertexGaugePin_apply]; linarith [hc s, hc a]

private lemma controlledPartition_vertexRecoveryControl {r p : T → ℝ} (hr_pos : ∀ y, 0 < r y)
    (hp : p ∈ openSimplex T) (s : T) :
    controlledPartition r (vertexRecoveryControl r s p) = r s / p s := by
  have hterm (b : T) : r b * Real.exp (vertexRecoveryControl r s p b) = p b / (p s / r s) := by
    rw [vertexRecoveryControl_def,
      Real.exp_log (div_pos (div_pos (hp.1 b) (hr_pos b)) (div_pos (hp.1 s) (hr_pos s))),
      mul_div_assoc', mul_div_cancel₀ _ (ne_of_gt (hr_pos b))]
  simp only [controlledPartition_def, hterm, ← Finset.sum_div, hp.2, one_div_div]

/-- `vertexRecoveryControl r s p` exactly recovers any interior conditional
$p \in \mathrm{openSimplex}(T)$ under `controlledDist r`. -/
theorem controlledDist_vertexRecoveryControl {r p : T → ℝ} (hr_pos : ∀ y, 0 < r y)
    (hp : p ∈ openSimplex T) (s : T) : controlledDist r (vertexRecoveryControl r s p) = p := by
  ext a; rw [controlledDist_apply, controlledPartition_vertexRecoveryControl hr_pos hp s,
    vertexRecoveryControl_def,
    Real.exp_log (div_pos (div_pos (hp.1 a) (hr_pos a)) (div_pos (hp.1 s) (hr_pos s)))]
  field_simp [ne_of_gt (hr_pos a), ne_of_gt (hr_pos s), ne_of_gt (hp.1 s)]

private lemma vertexRecoveryControl_controlledDist {r u : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) {s : T} (hu : u ∈ vertexControlClass s) :
    vertexRecoveryControl r s (controlledDist r u) = u := by
  have hp := controlledDist_mem_openSimplex hr_pos hr_sum u
  obtain ⟨_, _, hw_uniq⟩ := existsUnique_vertexControlClass_orbit hr_pos hr_sum s u
  exact (hw_uniq _ ⟨vertexRecoveryControl_mem_vertexControlClass hr_pos hp.1 s,
    controlledDist_vertexRecoveryControl hr_pos hp s⟩).trans (hw_uniq u ⟨hu, rfl⟩).symm

/-- The conditionals realized by `vertexControlClass s` are precisely `openSimplex T`. -/
theorem image_controlledDist_vertexControlClass {r : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) (s : T) :
    controlledDist r '' vertexControlClass s = openSimplex T := by
  ext p; refine ⟨fun ⟨u, _, h⟩ ↦ h ▸ controlledDist_mem_openSimplex hr_pos hr_sum u,
    fun hp ↦ ⟨vertexRecoveryControl r s p, vertexRecoveryControl_mem_vertexControlClass hr_pos
      hp.1 s, controlledDist_vertexRecoveryControl hr_pos hp s⟩⟩

/-- The conditionals realized by `freeControlClass T` are precisely `openSimplex T`. -/
theorem image_controlledDist_freeControlClass {r : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) :
    controlledDist r '' freeControlClass T = openSimplex T := by
  obtain ⟨s⟩ := nonempty_of_sum_eq_one hr_sum
  ext p; refine ⟨fun ⟨u, _, h⟩ ↦ h ▸ controlledDist_mem_openSimplex hr_pos hr_sum u,
    fun hp ↦ ⟨vertexRecoveryControl r s p, trivial,
      controlledDist_vertexRecoveryControl hr_pos hp s⟩⟩

/-- Both `vertexControlClass s` and `freeControlClass T` realize the exact same conditionals. -/
theorem image_controlledDist_vertexControlClass_eq_free {r : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) (s : T) :
    controlledDist r '' vertexControlClass s = controlledDist r '' freeControlClass T := by
  rw [image_controlledDist_vertexControlClass hr_pos hr_sum s,
    image_controlledDist_freeControlClass hr_pos hr_sum]

/-- Both control classes have nonempty, bounded-below cross-entropy value sets and attain the
exact same cross-entropy infimum (functional equivalence of GDSBM at $\lambda = 0$ and MadSBM). -/
theorem sInf_crossEntropy_vertexControlClass_eq_free {q r : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) (hq_nonneg : ∀ y, 0 ≤ q y) (s : T) :
    BddBelow ((fun u ↦ crossEntropy q (controlledDist r u)) '' vertexControlClass s) ∧
      ((fun u ↦ crossEntropy q (controlledDist r u)) '' vertexControlClass s).Nonempty ∧
      sInf ((fun u ↦ crossEntropy q (controlledDist r u)) '' vertexControlClass s) =
        sInf ((fun u ↦ crossEntropy q (controlledDist r u)) '' freeControlClass T) := by
  have himg_eq : ((fun u ↦ crossEntropy q (controlledDist r u)) '' vertexControlClass s) =
      ((fun u ↦ crossEntropy q (controlledDist r u)) '' freeControlClass T) := by
    rw [← Set.image_image (crossEntropy q) (controlledDist r),
      ← Set.image_image (crossEntropy q) (controlledDist r),
      image_controlledDist_vertexControlClass_eq_free hr_pos hr_sum s]
  refine ⟨⟨0, fun _ ⟨u, _, h⟩ ↦ h ▸ crossEntropy_nonneg_of_mem_openSimplex hq_nonneg
    (controlledDist_mem_openSimplex hr_pos hr_sum u)⟩,
    ⟨crossEntropy q (controlledDist r 0), 0, by simp, rfl⟩, congrArg sInf himg_eq⟩

end FiniteVocabulary

/-! ### 4. Vertex-Gauge Action Decomposition and Anchor -/

/-- The anchor term $h(r(s) / p(s))$ is nonnegative and vanishes if and only if $p(s) = r(s)$. -/
theorem vertexAnchor_eq_zero_iff {T : Type*} {r p : T → ℝ} {s : T}
    (hrs : 0 < r s) (hps : 0 < p s) :
    0 ≤ gaugeExcess (r s / p s) ∧ (gaugeExcess (r s / p s) = 0 ↔ p s = r s) := by
  have hpos : 0 < r s / p s := div_pos hrs hps
  exact ⟨gaugeExcess_nonneg hpos,
    (gaugeExcess_eq_zero_iff hpos).trans ((div_eq_one_iff_eq (ne_of_gt hps)).trans eq_comm)⟩

section ActionAndShrinkage

variable {T : Type*} [Fintype T]

private lemma controlledPartition_eq_div_of_mem_vertexControlClass {r u : T → ℝ} {s : T}
    (hrs : 0 < r s) (hu : u ∈ vertexControlClass s) :
    controlledPartition r u = r s / controlledDist r u s := by
  rw [mem_vertexControlClass_iff] at hu
  rw [show controlledDist r u s = r s / controlledPartition r u by simp [controlledDist_apply, hu],
    div_div_cancel₀ (ne_of_gt hrs)]

/-- In `vertexControlClass s`, the unit-intensity per-state reverse action penalty is a pure
function of $p = p_\theta[u]$:
$\mathcal{A}_\Psi(u; x) = \mathrm{KL}(r \parallel p) + h(r(s) / p(s))$, specializing
`PerStateAction.perStateReverseAction_eq_add_gaugeExcess` at $\nu = \sum_y r(y) = 1$. -/
theorem perStateReverseAction_eq_discreteKL_add_gaugeExcess {r u : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) {s : T} (hu : u ∈ vertexControlClass s) :
    let p := controlledDist r u
    perStateReverseAction r u = discreteKL r p + gaugeExcess (r s / p s) := by
  intro p
  have hν_eq : totalRefRate r = 1 := by rw [totalRefRate_def, hr_sum]
  have hν_pos : 0 < totalRefRate r := by rw [hν_eq]; exact zero_lt_one
  have href : refDist r = r := by ext y; rw [refDist_apply, hν_eq, div_one]
  have hinfl : rateInflation r u = r s / p s := by
    rw [rateInflation_def, hν_eq, div_one]
    exact controlledPartition_eq_div_of_mem_vertexControlClass (hr_pos s) hu
  rw [perStateReverseAction_eq_add_gaugeExcess (fun y ↦ (hr_pos y).le) hν_pos u,
    hν_eq, one_mul, one_mul, href, hinfl]

/-! ### 5. Exact Penalized Minimizer and Convex Shrinkage on Amino Acids -/

/-- Penalized GDSBM control objective
$\mathrm{CE}(q, p_\theta[u]) + \lambda \mathcal{A}_\Psi(u; x)$. -/
noncomputable def gdsbmControlObjective (q r : T → ℝ) (lam : ℝ) (u : T → ℝ) : ℝ :=
  crossEntropy q (controlledDist r u) + lam * perStateReverseAction r u
lemma gdsbmControlObjective_def (q r : T → ℝ) (lam : ℝ) (u : T → ℝ) :
    gdsbmControlObjective q r lam u =
      crossEntropy q (controlledDist r u) + lam * perStateReverseAction r u := rfl

/-- Penalized simplex objective $J(p) = \mathrm{CE}(q, p) + \lambda [\mathrm{KL}(r \parallel p) +
h(r(s) / p(s))]$ obtained by reading $\mathcal{A}_\Psi$ in the vertex gauge. -/
noncomputable def gdsbmSimplexObjective (q r : T → ℝ) (s : T) (lam : ℝ) (p : T → ℝ) : ℝ :=
  crossEntropy q p + lam * (discreteKL r p + gaugeExcess (r s / p s))
lemma gdsbmSimplexObjective_def (q r : T → ℝ) (s : T) (lam : ℝ) (p : T → ℝ) :
    gdsbmSimplexObjective q r s lam p =
      crossEntropy q p + lam * (discreteKL r p + gaugeExcess (r s / p s)) := rfl

lemma gdsbmControlObjective_eq_simplexObjective {q r u : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) {s : T} (hu : u ∈ vertexControlClass s)
    (lam : ℝ) :
    gdsbmControlObjective q r lam u = gdsbmSimplexObjective q r s lam (controlledDist r u) := by
  rw [gdsbmControlObjective_def, gdsbmSimplexObjective_def,
    perStateReverseAction_eq_discreteKL_add_gaugeExcess hr_pos hr_sum hu]

/-- Explicit coordinate decomposition of $J(p)$ separating $y \neq s$ from the mask coordinate $s$
when $q(s) = 0$. -/
theorem gdsbmSimplexObjective_eq_explicit_decomp [DecidableEq T] {q r p : T → ℝ}
    (hr_pos : ∀ y, 0 < r y) (hp : p ∈ openSimplex T) {s : T} (hqs : q s = 0) (lam : ℝ) :
    gdsbmSimplexObjective q r s lam p =
      - (∑ y ∈ Finset.univ.erase s, (q y + lam * r y) * Real.log (p y)) +
        lam * (1 - r s) * Real.log (p s) + lam * (r s / p s) +
        lam * ((∑ y, r y * Real.log (r y)) - 1 - Real.log (r s)) := by
  have hce : crossEntropy q p = - ∑ y ∈ Finset.univ.erase s, q y * Real.log (p y) := by
    rw [crossEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), hqs, zero_mul, zero_add]
  have hkl : discreteKL r p = (∑ y, r y * Real.log (r y)) - r s * Real.log (p s) -
      ∑ y ∈ Finset.univ.erase s, r y * Real.log (p y) := by
    have hlog (y : T) : r y * Real.log (r y / p y) = r y * Real.log (r y) - r y * Real.log (p y) :=
      by rw [Real.log_div (ne_of_gt (hr_pos y)) (ne_of_gt (hp.1 y)), mul_sub]
    simp only [discreteKL_def, hlog, Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ (fun y ↦ r y * Real.log (p y)) (Finset.mem_univ s)]; ring
  have hanc : gaugeExcess (r s / p s) = r s / p s - 1 - Real.log (r s) + Real.log (p s) := by
    rw [gaugeExcess_apply, Real.log_div (ne_of_gt (hr_pos s)) (ne_of_gt (hp.1 s))]; ring
  have hcomb : (∑ y ∈ Finset.univ.erase s, (q y + lam * r y) * Real.log (p y)) =
      (∑ y ∈ Finset.univ.erase s, q y * Real.log (p y)) +
        lam * ∑ y ∈ Finset.univ.erase s, r y * Real.log (p y) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [gdsbmSimplexObjective_def, hce, hkl, hanc, hcomb]; ring

/-- Total variation distance $\mathrm{TV}(f, g) = \frac{1}{2} \sum_{y \in T} |f(y) - g(y)|$ in the
standard probability normalization used in the source paper. -/
noncomputable def tvDistFin (f g : T → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ y, |f y - g y|
lemma tvDistFin_def (f g : T → ℝ) : tvDistFin f g = (1 / 2 : ℝ) * ∑ y, |f y - g y| := rfl

/-- Bridge between `tvDistFin` and `MeasureTheory.tvDist`: `tvDistFin` equals one half of
`MeasureTheory.tvDist` between the associated probability measures. -/
theorem tvDistFin_eq_half_tvDist [MeasurableSpace T] [MeasurableSingletonClass T] {f g : T → ℝ}
    (hf : IsProbDist f) (hg : IsProbDist g) :
    tvDistFin f g = (1 / 2 : ℝ) * tvDist hf.toPMF.toMeasure hg.toPMF.toMeasure := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, tvDistFin_def]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hf.toReal_toPMF_apply,
    hg.toReal_toPMF_apply]

end ActionAndShrinkage

/-- Reference probability mass $\nu_V = \sum_{a \in V} r(a)$ on the amino-acid subset $V$. -/
def aminoRefMass {T : Type*} (V : Finset T) (r : T → ℝ) : ℝ := ∑ a ∈ V, r a
lemma aminoRefMass_def {T : Type*} (V : Finset T) (r : T → ℝ) :
    aminoRefMass V r = ∑ a ∈ V, r a := rfl

/-- Amino-acid-restricted reference distribution $\tilde r = r|_V / \nu_V$ (supported on $V$). -/
noncomputable def aminoRefDist {T : Type*} [DecidableEq T] (V : Finset T) (r : T → ℝ) (y : T) :
    ℝ := if y ∈ V then r y / aminoRefMass V r else 0
lemma aminoRefDist_def {T : Type*} [DecidableEq T] (V : Finset T) (r : T → ℝ) (y : T) :
    aminoRefDist V r y = if y ∈ V then r y / aminoRefMass V r else 0 := rfl
@[simp, grind =] lemma aminoRefDist_of_mem {T : Type*} [DecidableEq T] {V : Finset T} (r : T → ℝ)
    {a : T} (ha : a ∈ V) : aminoRefDist V r a = r a / aminoRefMass V r := by
  simp [aminoRefDist_def, ha]
@[simp, grind =] lemma aminoRefDist_of_notMem {T : Type*} [DecidableEq T] {V : Finset T}
    (r : T → ℝ) {y : T} (hy : y ∉ V) : aminoRefDist V r y = 0 := by simp [aminoRefDist_def, hy]

/-- Conditional distribution $p(\cdot \mid V)$ restricted to $V$ (zero-extended outside $V$). -/
noncomputable def condOnSet {T : Type*} [DecidableEq T] (V : Finset T) (p : T → ℝ) (y : T) : ℝ :=
  if y ∈ V then p y / ∑ b ∈ V, p b else 0
lemma condOnSet_def {T : Type*} [DecidableEq T] (V : Finset T) (p : T → ℝ) (y : T) :
    condOnSet V p y = if y ∈ V then p y / ∑ b ∈ V, p b else 0 := rfl
@[simp, grind =] lemma condOnSet_of_mem {T : Type*} [DecidableEq T] {V : Finset T} (p : T → ℝ)
    {a : T} (ha : a ∈ V) : condOnSet V p a = p a / ∑ b ∈ V, p b := by simp [condOnSet_def, ha]
@[simp, grind =] lemma condOnSet_of_notMem {T : Type*} [DecidableEq T] {V : Finset T} (p : T → ℝ)
    {y : T} (hy : y ∉ V) : condOnSet V p y = 0 := by simp [condOnSet_def, hy]

lemma isProbDist_condOnSet {T : Type*} [Fintype T] [DecidableEq T] {V : Finset T}
    (hV : V.Nonempty) {p : T → ℝ} (hp_pos : ∀ a ∈ V, 0 < p a) : IsProbDist (condOnSet V p) := by
  have hsum_pos : 0 < ∑ b ∈ V, p b := Finset.sum_pos hp_pos hV
  refine ⟨fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ V
    · simp [hy, div_nonneg (hp_pos y hy).le hsum_pos.le]
    · simp [hy]
  · simp only [condOnSet_def]; rw [← Finset.sum_filter]
    rw [show Finset.univ.filter (fun y ↦ y ∈ V) = V by ext y; simp, ← Finset.sum_div,
      div_self (ne_of_gt hsum_pos)]

lemma isProbDist_aminoRefDist {T : Type*} [Fintype T] [DecidableEq T] {V : Finset T}
    (hV : V.Nonempty) {r : T → ℝ} (hr_pos : ∀ y, 0 < r y) : IsProbDist (aminoRefDist V r) :=
  isProbDist_condOnSet hV fun a _ ↦ hr_pos a

private lemma nonempty_of_sum_finset_eq_one {T : Type*} {V : Finset T} {q : T → ℝ}
    (hq_sumV : ∑ a ∈ V, q a = 1) : V.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hq_sumV

private lemma isProbDist_of_supported_on {T : Type*} [Fintype T] {V : Finset T} {q : T → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1) :
    IsProbDist q :=
  ⟨hq_nonneg, by
    rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy ↦ hq_supp y hy]; exact hq_sumV⟩

/-- Shrinkage weight $w = \lambda \nu_V / (1 + \lambda \nu_V)$ towards the amino-acid reference. -/
noncomputable def shrinkageWeight (lam nuV : ℝ) : ℝ := lam * nuV / (1 + lam * nuV)
lemma shrinkageWeight_def (lam nuV : ℝ) :
    shrinkageWeight lam nuV = lam * nuV / (1 + lam * nuV) := rfl

/-- Closed-form mask coordinate $p^\star(s) = (-\lambda + \sqrt{\lambda^2 + 4 \lambda r(s)}) / 2$
of the unique interior minimizer of $J(p)$ for $\lambda > 0$. -/
noncomputable def optimalMaskProb (lam rs : ℝ) : ℝ :=
  (-lam + Real.sqrt (lam ^ 2 + 4 * lam * rs)) / 2
lemma optimalMaskProb_def (lam rs : ℝ) :
    optimalMaskProb lam rs = (-lam + Real.sqrt (lam ^ 2 + 4 * lam * rs)) / 2 := rfl

private lemma optimalMaskProb_quad {lam rs : ℝ} (hlam : 0 < lam) (hrs : 0 < rs) :
    (optimalMaskProb lam rs) ^ 2 + lam * optimalMaskProb lam rs - lam * rs = 0 := by
  rw [optimalMaskProb_def]; nlinarith [Real.sq_sqrt (show 0 ≤ lam ^ 2 + 4 * lam * rs by positivity)]

private lemma optimalMaskProb_pos_and_lt_one {lam rs : ℝ} (hlam : 0 < lam) (hrs : 0 < rs)
    (hrs_lt : rs < 1) : 0 < optimalMaskProb lam rs ∧ optimalMaskProb lam rs < 1 := by
  have hlt1 : lam < Real.sqrt (lam ^ 2 + 4 * lam * rs) :=
    (Real.sqrt_sq hlam.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg lam) (by nlinarith))
  have hlt2 : Real.sqrt (lam ^ 2 + 4 * lam * rs) < lam + 2 :=
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  rw [optimalMaskProb_def]; exact ⟨by linarith, by linarith⟩

/-- Closed-form interior minimizer $p^\star \in \mathrm{openSimplex}(T)$ of the penalized GDSBM
objective $J(p)$ for $\lambda > 0$. -/
noncomputable def optimalPosterior {T : Type*} [DecidableEq T] (q r : T → ℝ) (s : T) (lam : ℝ)
    (y : T) : ℝ :=
  let ps := optimalMaskProb lam (r s); if y = s then ps else (q y + lam * r y) / (1 + ps + lam)
lemma optimalPosterior_def {T : Type*} [DecidableEq T] (q r : T → ℝ) (s : T) (lam : ℝ) (y : T) :
    optimalPosterior q r s lam y = if y = s then optimalMaskProb lam (r s)
      else (q y + lam * r y) / (1 + optimalMaskProb lam (r s) + lam) := rfl

/-- Stationarity equations at `optimalPosterior`: with $\kappa = 1 + p^\star(s) + \lambda > 0$,
$p^\star(y) = (q(y) + \lambda r(y)) / \kappa$ for $y \neq s$, and $p^\star(s)$ satisfies the
quadratic $\kappa p^\star(s)^2 + \lambda (1 - r(s)) p^\star(s) - \lambda r(s) = 0$. -/
theorem optimalPosterior_stat_and_quadratic {T : Type*} [DecidableEq T]
    {q r : T → ℝ} {s : T} (hrs : 0 < r s) {lam : ℝ} (hlam : 0 < lam) :
    let pStar := optimalPosterior q r s lam
    let kappa := 1 + pStar s + lam
    (∀ y, y ≠ s → pStar y = (q y + lam * r y) / kappa) ∧
      kappa * (pStar s) ^ 2 + lam * (1 - r s) * pStar s - lam * r s = 0 := by
  intro pStar kappa
  refine ⟨fun y hy ↦ by simp [pStar, optimalPosterior_def, hy, kappa], ?_⟩
  rw [show kappa * (pStar s) ^ 2 + lam * (1 - r s) * pStar s - lam * r s =
    (1 + pStar s) * ((pStar s) ^ 2 + lam * pStar s - lam * r s) by simp only [kappa]; ring,
    show pStar s = optimalMaskProb lam (r s) by simp [pStar, optimalPosterior_def],
    optimalMaskProb_quad hlam hrs, mul_zero]

section PenalizedMinimizer
variable {T : Type*} [Fintype T]

private lemma mask_ref_lt_one {V : Finset T} {q r : T → ℝ} {s : T}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) : r s < 1 := by
  classical
  obtain ⟨a₀, ha₀⟩ := nonempty_of_sum_finset_eq_one hq_sumV
  have ha₀_ne : a₀ ≠ s := fun h ↦ hs_notMem (h ▸ ha₀)
  have hp := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({s, a₀} : Finset T))
    fun y _ _ ↦ le_of_lt (hr_pos y)
  rw [Finset.sum_pair ha₀_ne.symm] at hp; linarith [hr_pos a₀]

/-- For $\lambda > 0$, `optimalPosterior q r s lam` belongs to `openSimplex T`. -/
theorem optimalPosterior_mem_openSimplex [DecidableEq T] {V : Finset T} {q r : T → ℝ} {s : T}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) :
    optimalPosterior q r s lam ∈ openSimplex T := by
  have hqs : q s = 0 := hq_supp s hs_notMem
  have hq_sum : ∑ y, q y = 1 := (isProbDist_of_supported_on hq_nonneg hq_supp hq_sumV).2
  set ps := optimalMaskProb lam (r s)
  obtain ⟨hps_pos, _⟩ :=
    optimalMaskProb_pos_and_lt_one hlam (hr_pos s) (mask_ref_lt_one hr_pos hr_sum hq_sumV hs_notMem)
  have hquad := optimalMaskProb_quad hlam (hr_pos s)
  have hkappa_pos : 0 < 1 + ps + lam := by linarith
  refine ⟨fun y ↦ (by
    rw [optimalPosterior_def]; split_ifs
    exacts [hps_pos, div_pos (by nlinarith [hq_nonneg y, hr_pos y]) hkappa_pos]), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    show optimalPosterior q r s lam s = ps by simp [optimalPosterior_def, ps],
    Finset.sum_congr rfl (show ∀ y ∈ Finset.univ.erase s, optimalPosterior q r s lam y =
      (q y + lam * r y) / (1 + ps + lam) from fun y hy ↦ by
        simp [optimalPosterior_def, Finset.ne_of_mem_erase hy, ps]), ← Finset.sum_div]
  have hsum_q : ∑ y ∈ Finset.univ.erase s, q y = 1 := by
    linarith [Finset.add_sum_erase Finset.univ q (Finset.mem_univ s)]
  have hsum_r : ∑ y ∈ Finset.univ.erase s, r y = 1 - r s := by
    linarith [Finset.add_sum_erase Finset.univ r (Finset.mem_univ s)]
  have hsum_num : ∑ y ∈ Finset.univ.erase s, (q y + lam * r y) = (1 - ps) * (1 + ps + lam) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_q, hsum_r]; nlinarith [hquad]
  rw [hsum_num, mul_div_cancel_right₀ _ (ne_of_gt hkappa_pos)]; ring

/-- Exact Bregman-type optimality identity on `openSimplex T`: for every interior distribution $p$
with vertex-gauge control $u$ and optimal control $u^\star$,
$J(p) - J(p^\star) = \mathrm{KL}(p^\star \parallel p) +
\lambda \sum_y r(y) e^{u^\star(y)} \Psi(u(y) - u^\star(y))$. -/
theorem gdsbmSimplexObjective_sub_optimalPosterior [DecidableEq T] {V : Finset T} {q r p : T → ℝ}
    {s : T} (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) (hp : p ∈ openSimplex T) :
    let pStar := optimalPosterior q r s lam
    let u := vertexRecoveryControl r s p
    let uStar := vertexRecoveryControl r s pStar
    gdsbmSimplexObjective q r s lam p - gdsbmSimplexObjective q r s lam pStar =
      discreteKL pStar p +
        lam * ∑ y, r y * Real.exp (uStar y) * reverseKernel (u y - uStar y) := by
  intro pStar u uStar
  have hq_sum : ∑ y, q y = 1 := (isProbDist_of_supported_on hq_nonneg hq_supp hq_sumV).2
  have hpStar : pStar ∈ openSimplex T :=
    optimalPosterior_mem_openSimplex hr_pos hr_sum hq_nonneg hq_supp hq_sumV hs_notMem hlam
  have hu : u ∈ vertexControlClass s := vertexRecoveryControl_mem_vertexControlClass hr_pos hp.1 s
  have huStar : uStar ∈ vertexControlClass s :=
    vertexRecoveryControl_mem_vertexControlClass hr_pos hpStar.1 s
  have hpost_u : controlledDist r u = p := controlledDist_vertexRecoveryControl hr_pos hp s
  have hpost_uStar : controlledDist r uStar = pStar :=
    controlledDist_vertexRecoveryControl hr_pos hpStar s
  rw [← hpost_u, ← gdsbmControlObjective_eq_simplexObjective hr_pos hr_sum hu lam,
    ← hpost_uStar, ← gdsbmControlObjective_eq_simplexObjective hr_pos hr_sum huStar lam,
    gdsbmControlObjective_def, gdsbmControlObjective_def, hpost_u, hpost_uStar]
  set δ : T → ℝ := fun y ↦ u y - uStar y
  have hδs : δ s = 0 := by rw [mem_vertexControlClass_iff] at hu huStar; simp [δ, hu, huStar]
  have hZ_u : controlledPartition r u = r s / p s :=
    controlledPartition_vertexRecoveryControl hr_pos hp s
  have hZ_uStar : controlledPartition r uStar = r s / pStar s :=
    controlledPartition_vertexRecoveryControl hr_pos hpStar s
  have hlog_ratio (y : T) :
      Real.log (pStar y / p y) = - δ y + Real.log ((r s / p s) / (r s / pStar s)) := by
    have hpy : p y = r y * Real.exp (u y) / (r s / p s) := by
      simpa [controlledDist_apply, hZ_u] using (congr_fun hpost_u y).symm
    have hpSy : pStar y = r y * Real.exp (uStar y) / (r s / pStar s) := by
      simpa [controlledDist_apply, hZ_uStar] using (congr_fun hpost_uStar y).symm
    have hexp_d : Real.exp (uStar y) / Real.exp (u y) = Real.exp (- δ y) := by
      rw [← Real.exp_sub]; congr 1; simp [δ]
    have hquot_eq : pStar y / p y = Real.exp (- δ y) * ((r s / p s) / (r s / pStar s)) := by
      rw [hpy, hpSy, ← hexp_d]
      field_simp [ne_of_gt (hr_pos y), ne_of_gt (Real.exp_pos (u y)),
        ne_of_gt (div_pos (hr_pos s) (hp.1 s)), ne_of_gt (div_pos (hr_pos s) (hpStar.1 s))]
    rw [hquot_eq, Real.log_mul (ne_of_gt (Real.exp_pos _))
      (ne_of_gt (div_pos (div_pos (hr_pos s) (hp.1 s)) (div_pos (hr_pos s) (hpStar.1 s)))),
      Real.log_exp]
  have hce_diff : crossEntropy q p - crossEntropy q pStar =
      discreteKL pStar p + ∑ y, (pStar y - q y) * δ y := by
    have h1 : crossEntropy q p - crossEntropy q pStar - discreteKL pStar p =
        ∑ y, (q y - pStar y) * Real.log (pStar y / p y) := by
      have hterm (y : T) : q y * Real.log (pStar y) - q y * Real.log (p y) -
          pStar y * Real.log (pStar y / p y) = (q y - pStar y) * Real.log (pStar y / p y) := by
        rw [Real.log_div (ne_of_gt (hpStar.1 y)) (ne_of_gt (hp.1 y))]; ring
      rw [crossEntropy_def, crossEntropy_def, discreteKL_def]
      calc (-∑ y, q y * Real.log (p y)) - (-∑ y, q y * Real.log (pStar y)) -
              ∑ y, pStar y * Real.log (pStar y / p y)
          = ∑ y, (q y * Real.log (pStar y) - q y * Real.log (p y) -
              pStar y * Real.log (pStar y / p y)) := by simp only [Finset.sum_sub_distrib]; ring
        _ = ∑ y, (q y - pStar y) * Real.log (pStar y / p y) :=
            Finset.sum_congr rfl fun y _ ↦ hterm y
    have h2 : ∑ y, (q y - pStar y) * Real.log (pStar y / p y) = ∑ y, (pStar y - q y) * δ y := by
      simp only [hlog_ratio, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_sub_distrib, hq_sum, hpStar.2, sub_self, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    linarith
  have hact_diff : perStateReverseAction r u - perStateReverseAction r uStar =
      (∑ y, r y * (Real.exp (uStar y) - 1) * δ y) +
        ∑ y, r y * Real.exp (uStar y) * reverseKernel (δ y) := by
    have hterm (y : T) : r y * reverseKernel (u y) - r y * reverseKernel (uStar y) =
        r y * (Real.exp (uStar y) - 1) * δ y + r y * Real.exp (uStar y) * reverseKernel (δ y) := by
      rw [show u y = uStar y + δ y by simp [δ], reverseKernel_apply, reverseKernel_apply,
        reverseKernel_apply, Real.exp_add]; ring
    simp only [perStateReverseAction_def, ← Finset.sum_add_distrib, ← hterm, Finset.sum_sub_distrib]
  have hstat_cancel :
      ∑ y, ((pStar y - q y) + lam * (r y * (Real.exp (uStar y) - 1))) * δ y = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y = s
    · subst hy; simp [hδs]
    · have hpSy_exp : r y * Real.exp (uStar y) = (r s / pStar s) * pStar y := by
        have h := congr_fun hpost_uStar y; rw [controlledDist_apply, hZ_uStar] at h
        field_simp [ne_of_gt (hr_pos s), ne_of_gt (hpStar.1 s)] at h ⊢; linarith
      have hdiv_clean : lam * (r s / pStar s) = pStar s + lam :=
        mul_right_cancel₀ (ne_of_gt (hpStar.1 s)) <| by
          rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt (hpStar.1 s)),
            show pStar s = optimalMaskProb lam (r s) by simp [pStar, optimalPosterior_def]]
          nlinarith [optimalMaskProb_quad hlam (hr_pos s)]
      have hpy_form : pStar y = (q y + lam * r y) / (1 + pStar s + lam) := by
        simp [pStar, optimalPosterior_def, hy]
      have hkappa_pos : 0 < 1 + pStar s + lam := by linarith [hpStar.1 s]
      have hcoef : (pStar y - q y) + lam * (r y * (Real.exp (uStar y) - 1)) = 0 := by
        calc (pStar y - q y) + lam * (r y * (Real.exp (uStar y) - 1))
            = pStar y * (1 + lam * (r s / pStar s)) - (q y + lam * r y) := by
              rw [show r y * (Real.exp (uStar y) - 1) = (r s / pStar s) * pStar y - r y by
                linarith [hpSy_exp]]; ring
          _ = pStar y * (1 + pStar s + lam) - (q y + lam * r y) := by rw [hdiv_clean]; ring
          _ = 0 := by rw [hpy_form, div_mul_cancel₀ _ (ne_of_gt hkappa_pos), sub_self]
      rw [hcoef, zero_mul]
  have hlin_split :
      (∑ y, (pStar y - q y) * δ y) + lam * (∑ y, r y * (Real.exp (uStar y) - 1) * δ y) = 0 := by
    rw [← hstat_cancel, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  calc crossEntropy q p + lam * perStateReverseAction r u -
        (crossEntropy q pStar + lam * perStateReverseAction r uStar)
      = (crossEntropy q p - crossEntropy q pStar) +
          lam * (perStateReverseAction r u - perStateReverseAction r uStar) := by ring
    _ = discreteKL pStar p + lam * ∑ y, r y * Real.exp (uStar y) * reverseKernel (u y - uStar y) :=
        by dsimp only [δ] at hce_diff hact_diff hlin_split; rw [hce_diff, hact_diff, mul_add]
           linarith

/-- Explicit global optimality and uniqueness of `optimalPosterior q r s lam` on `openSimplex T`
when $\lambda > 0$. -/
theorem optimalPosterior_isUniqueMinOn_openSimplex [DecidableEq T] {V : Finset T} {q r : T → ℝ}
    {s : T} (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) :
    let pStar := optimalPosterior q r s lam
    pStar ∈ openSimplex T ∧ IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T) pStar ∧
      ∀ p ∈ openSimplex T,
        IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T) p → p = pStar := by
  intro pStar
  have hpStar := optimalPosterior_mem_openSimplex hr_pos hr_sum hq_nonneg hq_supp hq_sumV
    hs_notMem hlam
  have hpsi_nn (p : T → ℝ) :
      0 ≤ lam * ∑ y, r y * Real.exp (vertexRecoveryControl r s pStar y) *
        reverseKernel (vertexRecoveryControl r s p y - vertexRecoveryControl r s pStar y) :=
    mul_nonneg hlam.le <| Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (hr_pos y).le (Real.exp_nonneg _)) (reverseKernel_nonneg _)
  have hkl_nn {p : T → ℝ} (hp : p ∈ openSimplex T) : 0 ≤ discreteKL pStar p :=
    discreteKL_nonneg (fun y ↦ (hpStar.1 y).le) hpStar.2 hp.1 hp.2
  have hmin : IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T) pStar := fun p hp ↦ by
    have hdiff := gdsbmSimplexObjective_sub_optimalPosterior hr_pos hr_sum hq_nonneg hq_supp
      hq_sumV hs_notMem hlam hp
    change gdsbmSimplexObjective q r s lam pStar ≤ gdsbmSimplexObjective q r s lam p
    linarith [hkl_nn hp, hpsi_nn p]
  refine ⟨hpStar, hmin, fun p hp hp_min ↦ ?_⟩
  have hle : gdsbmSimplexObjective q r s lam p ≤ gdsbmSimplexObjective q r s lam pStar :=
    hp_min hpStar
  have hdiff := gdsbmSimplexObjective_sub_optimalPosterior hr_pos hr_sum hq_nonneg hq_supp
    hq_sumV hs_notMem hlam hp
  exact ((discreteKL_eq_zero_iff (fun y ↦ (hpStar.1 y).le) hpStar.2 hp.1 hp.2).mp
    (by linarith [hkl_nn hp, hpsi_nn p])).symm

/-- Existence and uniqueness of the interior minimizer on `openSimplex T` when $\lambda > 0$. -/
theorem existsUnique_openSimplex_minimiser_gdsbmSimplexObjective {V : Finset T} {q r : T → ℝ}
    {s : T} (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) :
    ∃! p, p ∈ openSimplex T ∧ IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T) p := by
  classical
  obtain ⟨hpStar, hmin, huniq⟩ := optimalPosterior_isUniqueMinOn_openSimplex hr_pos hr_sum
    hq_nonneg hq_supp hq_sumV hs_notMem hlam
  exact ⟨optimalPosterior q r s lam, ⟨hpStar, hmin⟩, fun p ⟨hp, hp_min⟩ ↦ huniq p hp hp_min⟩

/-- Existence and uniqueness of the vertex-gauge control minimizer of `gdsbmControlObjective` on
`vertexControlClass s` when $\lambda > 0$. -/
theorem existsUnique_vertexControlClass_minimiser_gdsbmControlObjective {V : Finset T}
    {q r : T → ℝ} {s : T} (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) :
    ∃! u, u ∈ vertexControlClass s ∧
      IsMinOn (gdsbmControlObjective q r lam) (vertexControlClass s) u := by
  obtain ⟨pStar, ⟨hpStar, hmin_p⟩, huniq_p⟩ :=
    existsUnique_openSimplex_minimiser_gdsbmSimplexObjective hr_pos hr_sum hq_nonneg hq_supp
      hq_sumV hs_notMem hlam
  set uStar := vertexRecoveryControl r s pStar
  have huStar := vertexRecoveryControl_mem_vertexControlClass hr_pos hpStar.1 s
  have hpost_uStar := controlledDist_vertexRecoveryControl hr_pos hpStar s
  refine ⟨uStar, ⟨huStar, fun u hu ↦ ?_⟩, fun u ⟨hu, hu_min⟩ ↦ ?_⟩
  · change gdsbmControlObjective q r lam uStar ≤ gdsbmControlObjective q r lam u
    rw [gdsbmControlObjective_eq_simplexObjective hr_pos hr_sum huStar lam,
      gdsbmControlObjective_eq_simplexObjective hr_pos hr_sum hu lam, hpost_uStar]
    exact hmin_p (controlledDist_mem_openSimplex hr_pos hr_sum u)
  · have hp_min : IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T)
        (controlledDist r u) := fun p hp ↦ by
      have hvw := vertexRecoveryControl_mem_vertexControlClass hr_pos hp.1 s
      have hle : gdsbmControlObjective q r lam u ≤
          gdsbmControlObjective q r lam (vertexRecoveryControl r s p) := hu_min hvw
      rwa [gdsbmControlObjective_eq_simplexObjective hr_pos hr_sum hu lam,
        gdsbmControlObjective_eq_simplexObjective hr_pos hr_sum hvw lam,
        controlledDist_vertexRecoveryControl hr_pos hp s] at hle
    have hp_eq := huniq_p _ ⟨controlledDist_mem_openSimplex hr_pos hr_sum u, hp_min⟩
    exact (vertexRecoveryControl_controlledDist hr_pos hr_sum hu).symm.trans (by rw [hp_eq])

/-- Convex shrinkage on the amino acids: for any expressive control class $C$ realizing
`openSimplex T` (including both `vertexControlClass s` and `freeControlClass T`), every interior
minimizer $p$ of $J(p)$ satisfies $p(\cdot \mid V) = (1 - w) q + w \tilde r$ with
$w = \lambda \nu_V / (1 + \lambda \nu_V)$. -/
theorem condOnSet_eq_convexShrinkage_of_isMinOn [DecidableEq T] {V : Finset T} {q r p : T → ℝ}
    {s : T} {C : Set (T → ℝ)} (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hC_expr : controlledDist r '' C = openSimplex T)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) (hp_mem : p ∈ controlledDist r '' C)
    (hp_min : IsMinOn (gdsbmSimplexObjective q r s lam) (controlledDist r '' C) p) :
    let w := shrinkageWeight lam (aminoRefMass V r)
    0 < w ∧ w < 1 ∧ condOnSet V p = fun y ↦ (1 - w) * q y + w * aminoRefDist V r y := by
  intro w; rw [hC_expr] at hp_mem hp_min
  have hV := nonempty_of_sum_finset_eq_one hq_sumV
  have hp_eq := (optimalPosterior_isUniqueMinOn_openSimplex hr_pos hr_sum hq_nonneg hq_supp
    hq_sumV hs_notMem hlam).2.2 p hp_mem hp_min
  set nuV := aminoRefMass V r
  have hnuV_pos : 0 < nuV := Finset.sum_pos (fun a _ ↦ hr_pos a) hV
  have hden_pos : 0 < 1 + lam * nuV := by positivity
  refine ⟨div_pos (mul_pos hlam hnuV_pos) hden_pos, (div_lt_one hden_pos).mpr (by linarith), ?_⟩
  ext y; by_cases hy : y ∈ V
  · have hy_ne_s : y ≠ s := fun h ↦ hs_notMem (h ▸ hy)
    set ps := optimalMaskProb lam (r s)
    obtain ⟨hps_pos, _⟩ := optimalMaskProb_pos_and_lt_one hlam (hr_pos s)
      (mask_ref_lt_one hr_pos hr_sum hq_sumV hs_notMem)
    have hkappa_pos : 0 < 1 + ps + lam := by linarith
    have hpy : p y = (q y + lam * r y) / (1 + ps + lam) := by
      simp [hp_eq, optimalPosterior_def, hy_ne_s, ps]
    have hsumV : ∑ b ∈ V, p b = (1 + lam * nuV) / (1 + ps + lam) := by
      have hterm : ∀ b ∈ V, p b = (q b + lam * r b) / (1 + ps + lam) := fun b hb ↦ by
        simp [hp_eq, optimalPosterior_def, show b ≠ s from fun h ↦ hs_notMem (h ▸ hb), ps]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        hq_sumV]; rfl
    rw [condOnSet_of_mem p hy, hpy, hsumV, div_div_div_cancel_right₀ (ne_of_gt hkappa_pos) _ _,
      aminoRefDist_of_mem r hy]
    change (q y + lam * r y) / (1 + lam * nuV) =
      (1 - lam * nuV / (1 + lam * nuV)) * q y + (lam * nuV / (1 + lam * nuV)) * (r y / nuV)
    field_simp [ne_of_gt hden_pos, ne_of_gt hnuV_pos]; ring
  · simp [condOnSet_of_notMem p hy, hq_supp y hy, aminoRefDist_of_notMem r hy]

/-- Total-variation contraction for every interior minimizer $p$ of $J(p)$:
$\|p(\cdot \mid V) - q\|_{\mathrm{TV}} = w \|\tilde r - q\|_{\mathrm{TV}}$. -/
theorem tvDistFin_condOnSet_eq_shrinkageWeight_mul [DecidableEq T] {V : Finset T} {q r p : T → ℝ}
    {s : T} (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) (hp_mem : p ∈ openSimplex T)
    (hp_min : IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T) p) :
    let w := shrinkageWeight lam (aminoRefMass V r)
    tvDistFin (condOnSet V p) q = w * tvDistFin (aminoRefDist V r) q := by
  intro w
  have hC := image_controlledDist_freeControlClass hr_pos hr_sum
  obtain ⟨hw_pos, _, hcond⟩ := condOnSet_eq_convexShrinkage_of_isMinOn hr_pos hr_sum hC
    hq_nonneg hq_supp hq_sumV hs_notMem hlam (hC.symm ▸ hp_mem) (hC.symm ▸ hp_min)
  rw [hcond, tvDistFin_def, tvDistFin_def]
  have hdiff : ∀ y ∈ (Finset.univ : Finset T),
      |(1 - w) * q y + w * aminoRefDist V r y - q y| = w * |aminoRefDist V r y - q y| :=
    fun y _ ↦ by
      rw [show (1 - w) * q y + w * aminoRefDist V r y - q y = w * (aminoRefDist V r y - q y) by
        ring, abs_mul, abs_of_pos hw_pos]
  rw [Finset.sum_congr rfl hdiff, ← Finset.mul_sum]; ring

/-- Measure-theoretic total-variation contraction (`MeasureTheory.tvDist`) for every interior
minimizer $p$ of $J(p)$. -/
theorem tvDist_condOnSet_toMeasure_eq_shrinkageWeight_mul [DecidableEq T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {V : Finset T} {q r p : T → ℝ} {s : T}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam : 0 < lam) (hp_mem : p ∈ openSimplex T)
    (hp_min : IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T) p) :
    ∃ (hcondP : IsProbDist (condOnSet V p)) (hqP : IsProbDist q)
      (hrVP : IsProbDist (aminoRefDist V r)),
      tvDist hcondP.toPMF.toMeasure hqP.toPMF.toMeasure =
        shrinkageWeight lam (aminoRefMass V r) *
          tvDist hrVP.toPMF.toMeasure hqP.toPMF.toMeasure := by
  have hV := nonempty_of_sum_finset_eq_one hq_sumV
  let hcondP := isProbDist_condOnSet hV fun a _ ↦ hp_mem.1 a
  let hqP := isProbDist_of_supported_on hq_nonneg hq_supp hq_sumV
  let hrVP := isProbDist_aminoRefDist hV hr_pos
  refine ⟨hcondP, hqP, hrVP, ?_⟩
  have hfin := tvDistFin_condOnSet_eq_shrinkageWeight_mul hr_pos hr_sum hq_nonneg hq_supp
    hq_sumV hs_notMem hlam hp_mem hp_min
  rw [tvDistFin_eq_half_tvDist hcondP hqP, tvDistFin_eq_half_tvDist hrVP hqP] at hfin; linarith

/-! ### 6. Sharpness at Zero Penalty ($\lambda = 0$) and ESM-2 Peptide Benchmark -/

/-- At zero penalty ($\lambda = 0$), `gdsbmSimplexObjective q r s 0` admits no minimizer in
`openSimplex T`: shifting half of the positive mask mass $p(s)$ onto a clean amino acid strictly
decreases the cross-entropy while remaining in `openSimplex T`. -/
theorem not_exists_openSimplex_minimiser_at_zero_penalty {V : Finset T} {q : T → ℝ} (r : T → ℝ)
    {s : T} (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0)
    (hq_sumV : ∑ a ∈ V, q a = 1) (hs_notMem : s ∉ V) :
    ¬ ∃ p ∈ openSimplex T, IsMinOn (gdsbmSimplexObjective q r s 0) (openSimplex T) p := by
  classical
  rintro ⟨p, hp, hp_min⟩
  have hqa_exists : ∃ a₀ ∈ V, 0 < q a₀ := by
    by_contra! hall
    linarith [Finset.sum_eq_zero fun a ha ↦ le_antisymm (hall a ha) (hq_nonneg a)]
  obtain ⟨a₀, ha₀, hqa₀⟩ := hqa_exists
  have ha₀_ne_s : a₀ ≠ s := fun h ↦ hs_notMem (h ▸ ha₀)
  let p' : T → ℝ := fun y ↦ if y = a₀ then p a₀ + p s / 2 else if y = s then p s / 2 else p y
  have hp' : p' ∈ openSimplex T := by
    refine ⟨fun y ↦ by dsimp only [p']; split_ifs <;> linarith [hp.1 a₀, hp.1 s, hp.1 y], ?_⟩
    have hsum_diff : ∑ y, (p' y - p y) = 0 := by
      have hrest : ∀ y ∈ (Finset.univ.erase a₀).erase s, p' y - p y = 0 := fun y hy ↦ by
        simp [p', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy), Finset.ne_of_mem_erase hy]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha₀_ne_s.symm, Finset.mem_univ s⟩),
        Finset.sum_eq_zero hrest]
      simp [p', ha₀_ne_s.symm]; ring
    rw [Finset.sum_sub_distrib] at hsum_diff; linarith [hp.2]
  have hle : gdsbmSimplexObjective q r s 0 p ≤ gdsbmSimplexObjective q r s 0 p' := hp_min hp'
  have hlog_a₀ : Real.log (p a₀) < Real.log (p' a₀) := by
    rw [show p' a₀ = p a₀ + p s / 2 by simp [p']]
    exact Real.log_lt_log (hp.1 a₀) (by linarith [hp.1 s])
  have hlt : gdsbmSimplexObjective q r s 0 p' < gdsbmSimplexObjective q r s 0 p := by
    simp only [gdsbmSimplexObjective_def, zero_mul, add_zero, crossEntropy_def, neg_lt_neg_iff]
    refine Finset.sum_lt_sum (fun y _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀,
      mul_lt_mul_of_pos_left hlog_a₀ hqa₀⟩
    by_cases hyV : y ∈ V
    · rcases eq_or_ne y a₀ with rfl | hya
      · exact le_of_lt (mul_lt_mul_of_pos_left hlog_a₀ hqa₀)
      · simp [p', hya, show y ≠ s from fun h ↦ hs_notMem (h ▸ hyV)]
    · simp [hq_supp y hyV]
  linarith

/-- Sharp characterization for $\lambda \ge 0$: `gdsbmSimplexObjective q r s lam` has an interior
minimizer in `openSimplex T` if and only if $0 < \lambda$. -/
theorem exists_openSimplex_minimiser_iff_pos {V : Finset T} {q r : T → ℝ} {s : T}
    (hr_pos : ∀ y, 0 < r y) (hr_sum : ∑ y, r y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_supp : ∀ y, y ∉ V → q y = 0) (hq_sumV : ∑ a ∈ V, q a = 1)
    (hs_notMem : s ∉ V) {lam : ℝ} (hlam_nonneg : 0 ≤ lam) :
    (∃ p ∈ openSimplex T, IsMinOn (gdsbmSimplexObjective q r s lam) (openSimplex T) p) ↔
      0 < lam := by
  refine ⟨fun hex ↦ (eq_or_lt_of_le hlam_nonneg).resolve_left fun h0 ↦
    not_exists_openSimplex_minimiser_at_zero_penalty r hq_nonneg hq_supp hq_sumV hs_notMem
      (h0 ▸ hex), fun hpos ↦ ?_⟩
  obtain ⟨pStar, hpStar, _⟩ := existsUnique_openSimplex_minimiser_gdsbmSimplexObjective hr_pos
    hr_sum hq_nonneg hq_supp hq_sumV hs_notMem hpos
  exact ⟨pStar, hpStar⟩

end PenalizedMinimizer

/-- Concrete $33$-token ESM-2 protein-language-model vocabulary (`Fin 33`), embedding the $20$
canonical amino acids as indices `0..19` and placing the mask token at index `20`. -/
abbrev Esm2Vocab : Type := Fin 33

/-- Canonical subset $V \subset \mathrm{Fin}\,33$ of the $20$ standard amino acids. -/
def esm2AminoSet : Finset Esm2Vocab := Finset.univ.filter (fun y : Esm2Vocab ↦ y.val < 20)

/-- Mask token index $\mathsf{m} = 20 \notin V$ in `Esm2Vocab`. -/
def esm2MaskToken : Esm2Vocab := ⟨20, by decide⟩

private lemma esm2_clean_facts :
    let q : Esm2Vocab → ℝ := fun y ↦ if y = 0 then 1 else 0
    (∀ y, 0 ≤ q y) ∧ (∀ y ∉ esm2AminoSet, q y = 0) ∧
      (∑ a ∈ esm2AminoSet, q a = 1) ∧ esm2MaskToken ∉ esm2AminoSet := by
  refine ⟨fun y ↦ by dsimp only; split_ifs <;> norm_num,
    fun y hy ↦ by simp [show y ≠ 0 from fun h ↦ by subst h; simp [esm2AminoSet] at hy],
    by simp [show (0 : Esm2Vocab) ∈ esm2AminoSet by simp [esm2AminoSet]],
    by simp [esm2AminoSet, esm2MaskToken]⟩

/-- On the $33$-token ESM-2 setup with uniform tempered reference $r(y) = 1/33$ and clean-token
Dirac posterior $q = \delta_0$ on amino acid $0$, at $\lambda = 0$ no interior minimizer exists in
`openSimplex Esm2Vocab`. -/
theorem esm2Vocab_not_exists_openSimplex_minimiser_at_zero :
    let r : Esm2Vocab → ℝ := fun _ ↦ (1 : ℝ) / 33
    let q : Esm2Vocab → ℝ := fun y ↦ if y = (0 : Esm2Vocab) then 1 else 0
    ¬ ∃ p ∈ openSimplex Esm2Vocab,
      IsMinOn (gdsbmSimplexObjective q r esm2MaskToken 0) (openSimplex Esm2Vocab) p := by
  intro r q; obtain ⟨hq_nn, hq_sp, hq_sm, hs_nm⟩ := esm2_clean_facts
  exact not_exists_openSimplex_minimiser_at_zero_penalty r hq_nn hq_sp hq_sm hs_nm

/-- Joint intended-domain benchmark on the $33$-token ESM-2 vocabulary with $20$ amino acids,
mask token $\mathsf{m} = 20 \notin V$, and GDSBM penalty weight $\lambda = 1/10$: both control
classes realize `openSimplex Esm2Vocab`, $J(p)$ has a unique interior minimizer $p^\star$, and
$p^\star(\cdot \mid V)$ contracts towards the amino-acid reference with exact weight
$w = (1/10 \cdot 20/33) / (1 + 1/10 \cdot 20/33) = 2 / 35$. -/
theorem esm2Benchmark_vertex_shrinkage :
    let r : Esm2Vocab → ℝ := fun _ ↦ (1 : ℝ) / 33
    let q : Esm2Vocab → ℝ := fun y ↦ if y = (0 : Esm2Vocab) then 1 else 0
    let lam : ℝ := 1 / 10
    controlledDist r '' vertexControlClass esm2MaskToken =
        controlledDist r '' freeControlClass Esm2Vocab ∧
      shrinkageWeight lam (aminoRefMass esm2AminoSet r) = 2 / 35 ∧
      ∃! p, p ∈ openSimplex Esm2Vocab ∧
        IsMinOn (gdsbmSimplexObjective q r esm2MaskToken lam) (openSimplex Esm2Vocab) p ∧
        tvDistFin (condOnSet esm2AminoSet p) q =
          (2 / 35 : ℝ) * tvDistFin (aminoRefDist esm2AminoSet r) q := by
  intro r q lam
  have hr_pos : ∀ y : Esm2Vocab, 0 < r y := fun _ ↦ by positivity
  have hr_sum : ∑ y : Esm2Vocab, r y = 1 := by simp [r]
  obtain ⟨hq_nn, hq_sp, hq_sm, hs_nm⟩ := esm2_clean_facts
  have hlam : 0 < lam := by norm_num [lam]
  have hw : shrinkageWeight lam (aminoRefMass esm2AminoSet r) = 2 / 35 := by
    simp [shrinkageWeight_def, aminoRefMass_def, r, show esm2AminoSet.card = 20 by decide]
    norm_num [lam]
  refine ⟨image_controlledDist_vertexControlClass_eq_free hr_pos hr_sum esm2MaskToken, hw, ?_⟩
  obtain ⟨pStar, ⟨hpStar, hmin⟩, huniq⟩ :=
    existsUnique_openSimplex_minimiser_gdsbmSimplexObjective hr_pos hr_sum hq_nn hq_sp hq_sm hs_nm
      hlam
  have htv := tvDistFin_condOnSet_eq_shrinkageWeight_mul hr_pos hr_sum hq_nn hq_sp hq_sm hs_nm
    hlam hpStar hmin
  exact ⟨pStar, ⟨hpStar, hmin, hw ▸ htv⟩, fun p ⟨hp, hp_min, _⟩ ↦ huniq p ⟨hp, hp_min⟩⟩

end Papers.arxiv_2610_31361
