module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Biondi, Mirco Tribastone, Max
   Tschaikowski, "Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs",
   arXiv:2607.02603, https://arxiv.org/abs/2607.02603. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColorRefinement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Card
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.Linarith

/-!
# Background: Stable Colorings, Quotient Graphs, and Linear-Algebraic Invariance

This module formalizes Section 3 (Background) of Biondi, Tribastone, and Tschaikowski,
*Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs*
(`arXiv:2607.02603`, `main.tex:142-195`).

## Main definitions

- `Papers.arxiv_2607_02603.blockWeight`: total outgoing weight from a vertex `i` into a block `b`.
- `Papers.arxiv_2607_02603.IsStableColoring`: stable coloring / equitable partition of a weighted
  directed graph `(V, A)` (Definition 1, `main.tex:148-155`).
- `Papers.arxiv_2607_02603.IsCoarser`: coarseness order on partitions (Definition 2,
  `main.tex:161-163`).
- `Papers.arxiv_2607_02603.IsCoarsestStableColoringRefining` and
  `Papers.arxiv_2607_02603.IsCoarsestStableColoring`: coarsest stable coloring (Definition 3,
  `main.tex:165-167`).
- `Papers.arxiv_2607_02603.quotientMatrix`: quotient graph adjacency matrix (Definition 4,
  `def:qg`, `eq:sc`, `main.tex:170-176`).
- `Papers.arxiv_2607_02603.blockConstSubspace`: subspace `U_H` of block-constant vectors
  (`main.tex:182-186`).

## Main results

- `Papers.arxiv_2607_02603.isStableColoring_adjMatrix_iff`: equivalence with `CslibFrontier`'s
  `SimpleGraph.IsEquitablePartition` for unweighted graphs.
- `Papers.arxiv_2607_02603.isCoarsestStableColoringRefining_coarsestStableColoringRefining`:
  existence and uniqueness of the coarsest stable coloring refining an initial partition `H₀`.
- `Papers.arxiv_2607_02603.isStableColoring_quotientMatrix_iff` and
  `Papers.arxiv_2607_02603.isCoarsestStableColoring_quotientMatrix_iff`: quotient graphs preserve
  stable colorings and the coarsest stable coloring (`main.tex:179, 403-405`).
- `Papers.arxiv_2607_02603.isStableColoring_iff_mulVec_invariant_real`: linear-algebraic
  invariance characterization `A(U_H) ⊆ U_H` (`eq:inv`, `main.tex:188-192`).
- `Papers.arxiv_2607_02603.isStableColoring_add_one_iff`: adding the identity preserves stable
  colorings (Footnote 1, `main.tex:333-335`).
-/

public section

namespace Papers.arxiv_2607_02603

open Cslib.SetPartition
open scoped Matrix

section PartitionOrder

variable {V : Type*}

/-- Definition 2 (Coarseness, `main.tex:161-163`): partition `H` is coarser than `H'` if every
block of `H'` is contained in a block of `H` (equivalently `H' ≤ H` in the `Setoid` lattice). -/
def IsCoarser (H H' : Setoid V) : Prop :=
  H' ≤ H

/-- Characterization of `IsCoarser` directly in terms of block inclusion. -/
theorem isCoarser_iff_forall_block (H H' : Setoid V) :
    IsCoarser H H' ↔
      ∀ b' : Quotient H', ∃ b : Quotient H,
        ∀ x : V, Quotient.mk H' x = b' → Quotient.mk H x = b := by
  constructor
  · intro hle b'
    refine Quotient.inductionOn b' fun c ↦ ⟨Quotient.mk H c, fun x hx ↦ ?_⟩
    exact Quotient.sound (hle (Quotient.exact hx))
  · intro h x y hxy
    obtain ⟨b, hb⟩ := h (Quotient.mk H' y)
    have hx := hb x (Quotient.sound hxy)
    have hy := hb y rfl
    exact Quotient.exact (hx.trans hy.symm)

/-- Pullback of a partition `K` on `Quotient H` to a partition on `V`. -/
def pullbackSetoid (H : Setoid V) (K : Setoid (Quotient H)) : Setoid V :=
  Setoid.comap (Quotient.mk H) K

/-- `pullbackSetoid H K` is coarser than `H`. -/
theorem le_pullbackSetoid (H : Setoid V) (K : Setoid (Quotient H)) :
    H ≤ pullbackSetoid H K := by
  intro i j hij
  change K (Quotient.mk H i) (Quotient.mk H j)
  rw [Quotient.sound hij]

/-- Descent of a partition `H₂` on `V` coarser than `H` to `Quotient H`. -/
def quotientSetoid {H H₂ : Setoid V} (hle : H ≤ H₂) : Setoid (Quotient H) where
  r := Quotient.lift₂ (fun i j ↦ H₂ i j) fun _ _ _ _ ha hb ↦
    propext ⟨fun h ↦ H₂.trans (H₂.symm (hle ha)) (H₂.trans h (hle hb)),
      fun h ↦ H₂.trans (hle ha) (H₂.trans h (H₂.symm (hle hb)))⟩
  iseqv := ⟨fun x ↦ Quotient.inductionOn x fun a ↦ H₂.refl a,
    fun {x y} ↦ Quotient.inductionOn₂ x y fun _ _ h ↦ H₂.symm h,
    fun {x y z} ↦ Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ ↦ H₂.trans h₁ h₂⟩

/-- Pulling back the descended partition recovers `H₂`. -/
@[simp]
theorem pullbackSetoid_quotientSetoid {H H₂ : Setoid V} (hle : H ≤ H₂) :
    pullbackSetoid H (quotientSetoid hle) = H₂ := by
  ext i j
  rfl

/-- Descending a pulled-back partition recovers `K`. -/
@[simp]
theorem quotientSetoid_pullbackSetoid (H : Setoid V) (K : Setoid (Quotient H)) :
    quotientSetoid (le_pullbackSetoid H K) = K := by
  ext x y
  refine Quotient.inductionOn₂ x y fun _ _ ↦ Iff.rfl

/-- Pullback preserves and reflects coarseness order. -/
theorem pullbackSetoid_le_iff (H : Setoid V) (K₁ K₂ : Setoid (Quotient H)) :
    pullbackSetoid H K₁ ≤ pullbackSetoid H K₂ ↔ K₁ ≤ K₂ := by
  constructor
  · intro h x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab ↦ h hab) hxy
  · intro h i j hij
    exact h hij

/-- The subspace `U_H` of vectors in `V → R` that are constant on every block of `H`
(`main.tex:182-186`). -/
def blockConstSubspace (R : Type*) [Semiring R] (H : Setoid V) : Submodule R (V → R) where
  carrier := { x : V → R | ∀ ⦃i j : V⦄, H i j → x i = x j }
  add_mem' {x y} hx hy i j hij := by simp only [Pi.add_apply, hx hij, hy hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {x} hx i j hij := by simp only [Pi.smul_apply, hx hij]

/-- Membership in `blockConstSubspace R H`. -/
theorem mem_blockConstSubspace_iff (R : Type*) [Semiring R] (H : Setoid V) (x : V → R) :
    x ∈ blockConstSubspace R H ↔ ∀ ⦃i j : V⦄, H i j → x i = x j :=
  Iff.rfl

end PartitionOrder

section StableColoring

variable {V : Type*} [Fintype V]

/-- Total outgoing edge weight from node `i` to the block `b : Quotient H`, i.e.,
`∑_{l ∈ b} A i l`. -/
noncomputable def blockWeight (A : Matrix V V ℕ) (H : Setoid V) (i : V) (b : Quotient H) : ℕ := by
  classical
  exact ∑ l ∈ Finset.univ.filter (fun l ↦ Quotient.mk H l = b), A i l

/-- Expression for `blockWeight` with any `DecidableEq (Quotient H)` instance. -/
theorem blockWeight_eq_sum_filter (A : Matrix V V ℕ) (H : Setoid V) [DecidableEq (Quotient H)]
    (i : V) (b : Quotient H) :
    blockWeight A H i b = ∑ l ∈ Finset.univ.filter (fun l ↦ Quotient.mk H l = b), A i l := by
  unfold blockWeight
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp

/-- Expression for `blockWeight` on a representative block `⟦c⟧` via `H c l`. -/
theorem blockWeight_mk_eq_sum_filter (A : Matrix V V ℕ) (H : Setoid V) [DecidableRel H.r]
    (i c : V) :
    blockWeight A H i (Quotient.mk H c) = ∑ l ∈ Finset.univ.filter (fun l ↦ H c l), A i l := by
  classical
  rw [blockWeight_eq_sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨fun h ↦ H.symm h, fun h ↦ H.symm h⟩

/-- Summing `blockWeight` over all blocks recovers the full row sum of `A`. -/
theorem sum_blockWeight (A : Matrix V V ℕ) (H : Setoid V) [Fintype (Quotient H)] (i : V) :
    ∑ b : Quotient H, blockWeight A H i b = ∑ l : V, A i l := by
  classical
  simp_rw [blockWeight_eq_sum_filter]
  exact Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (fun l _ ↦ Finset.mem_univ _) _

/-- Each `blockWeight` is bounded above by the corresponding row sum of `A`. -/
theorem blockWeight_le_rowSum (A : Matrix V V ℕ) (H : Setoid V) (i : V) (b : Quotient H) :
    blockWeight A H i b ≤ ∑ l : V, A i l := by
  classical
  rw [blockWeight_eq_sum_filter]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- For a coarser partition `H₂` (`H₁ ≤ H₂`), the weight to a block of `H₂` is the sum of
weights to the constituent blocks of `H₁`. -/
theorem blockWeight_of_le (A : Matrix V V ℕ) {H₁ H₂ : Setoid V} (hle : H₁ ≤ H₂)
    [Fintype (Quotient H₁)] (i : V) (b₂ : Quotient H₂) :
    blockWeight A H₂ i b₂ =
      ∑ b₁ ∈ by classical exact Finset.univ.filter (fun b₁ : Quotient H₁ ↦
        Setoid.map_of_le hle b₁ = b₂), blockWeight A H₁ i b₁ := by
  classical
  simp_rw [blockWeight_eq_sum_filter]
  symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨b₁, hb₁, rfl⟩
      exact hb₁
    · intro hl
      exact ⟨Quotient.mk H₁ l, hl, rfl⟩
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun l hlx hly ↦ hxy ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlx hly
    exact hlx.symm.trans hly

/-- Definition 1 (Stable Coloring, `main.tex:148-155`): a partition `H` of `V` is a stable
coloring of `(V, A)` if for every pair of blocks `B, B'` and all `i, j ∈ B`,
`∑_{l ∈ B'} A i l = ∑_{l ∈ B'} A j l`. -/
def IsStableColoring (A : Matrix V V ℕ) (H : Setoid V) : Prop :=
  ∀ ⦃i j : V⦄, H i j → ∀ b : Quotient H, blockWeight A H i b = blockWeight A H j b

/-- Characterization of `IsStableColoring` in terms of `blockWeight`. -/
theorem isStableColoring_iff (A : Matrix V V ℕ) (H : Setoid V) :
    IsStableColoring A H ↔
      ∀ ⦃i j : V⦄, H i j → ∀ b : Quotient H, blockWeight A H i b = blockWeight A H j b :=
  Iff.rfl

/-- For an unweighted simple graph `G`, `IsStableColoring` of its `0`/`1` adjacency matrix
coincides with `CslibFrontier`'s `SimpleGraph.IsEquitablePartition`. -/
theorem isStableColoring_adjMatrix_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Setoid V) :
    IsStableColoring (G.adjMatrix ℕ) H ↔ G.IsEquitablePartition H := by
  classical
  rw [G.isEquitablePartition_iff_isEquitable_mk, G.isEquitable_iff_card_filter]
  have hwt : ∀ (i : V) (b : Quotient H),
      blockWeight (G.adjMatrix ℕ) H i b =
        ((G.neighborFinset i).filter (Quotient.mk H · = b)).card := by
    intro i b
    rw [blockWeight_eq_sum_filter, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    have hnb : G.neighborFinset i = Finset.univ.filter (G.Adj i) := by
      ext l
      simp [SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hb : Quotient.mk H l = b <;> by_cases ha : G.Adj i l <;>
      simp [hb, ha, SimpleGraph.adjMatrix_apply]
  constructor
  · intro hH i j hij b
    have hij' : H i j := Quotient.exact hij
    rw [← hwt i b, ← hwt j b]
    exact hH hij' b
  · intro hH i j hij b
    rw [hwt i b, hwt j b]
    exact hH (Quotient.sound hij) b

/-- The discrete partition `⊥` is always a stable coloring. -/
theorem isStableColoring_bot (A : Matrix V V ℕ) : IsStableColoring A ⊥ := by
  intro i j hij b
  have h : i = j := hij
  subst h
  rfl

/-- The supremum of any family of stable colorings is a stable coloring. -/
theorem isStableColoring_sSup (A : Matrix V V ℕ) (S : Set (Setoid V))
    (hS : ∀ H ∈ S, IsStableColoring A H) :
    IsStableColoring A (sSup S) := by
  classical
  let R : Setoid V :=
    Setoid.ker (fun i : V ↦ fun b : Quotient (sSup S) ↦ blockWeight A (sSup S) i b)
  have hle : sSup S ≤ R := by
    refine sSup_le fun H hHS i j hij ↦ ?_
    funext b
    dsimp only
    have hHle : H ≤ sSup S := le_sSup hHS
    rw [blockWeight_of_le A hHle i b, blockWeight_of_le A hHle j b]
    exact Finset.sum_congr rfl fun b₁ _ ↦ hS H hHS hij b₁
  intro i j hij b
  exact congrFun (hle hij) b

/-- Footnote 1 (`main.tex:333-335`): replacing `A` by `A + 1` preserves the set of stable
colorings. -/
theorem isStableColoring_add_one_iff [DecidableEq V] (A : Matrix V V ℕ) (H : Setoid V) :
    IsStableColoring (A + 1) H ↔ IsStableColoring A H := by
  classical
  have hadd : ∀ (i : V) (b : Quotient H),
      blockWeight (A + 1) H i b =
        blockWeight A H i b + if Quotient.mk H i = b then 1 else 0 := by
    intro i b
    simp_rw [blockWeight_eq_sum_filter, Matrix.add_apply, Matrix.one_apply]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hH i j hij b
    have h := hH hij b
    rw [hadd i b, hadd j b, Quotient.sound hij] at h
    exact Nat.add_right_cancel h
  · intro hH i j hij b
    rw [hadd i b, hadd j b, Quotient.sound hij, hH hij b]

/-- Definition 3 (Coarsest Stable Coloring refining `H₀`, `main.tex:165-167, 230-231`): `H` is the
coarsest stable coloring refining `H₀` if `H` is a stable coloring with `H ≤ H₀` that is coarser
than every stable coloring refining `H₀`. -/
def IsCoarsestStableColoringRefining (A : Matrix V V ℕ) (H₀ H : Setoid V) : Prop :=
  IsGreatest { K : Setoid V | K ≤ H₀ ∧ IsStableColoring A K } H

/-- Definition 3 (Coarsest Stable Coloring, `main.tex:165-167`): `H` is the coarsest stable
coloring of `(V, A)` if it is a stable coloring coarser than every stable coloring of `(V, A)`. -/
def IsCoarsestStableColoring (A : Matrix V V ℕ) (H : Setoid V) : Prop :=
  IsCoarsestStableColoringRefining A ⊤ H

/-- The canonical coarsest stable coloring refining `H₀`, defined as the supremum of all stable
colorings refining `H₀`. -/
noncomputable def coarsestStableColoringRefining (A : Matrix V V ℕ) (H₀ : Setoid V) : Setoid V :=
  sSup { K : Setoid V | K ≤ H₀ ∧ IsStableColoring A K }

/-- The canonical coarsest stable coloring of `(V, A)`. -/
noncomputable def coarsestStableColoring (A : Matrix V V ℕ) : Setoid V :=
  coarsestStableColoringRefining A ⊤

/-- `coarsestStableColoringRefining A H₀` is indeed the unique coarsest stable coloring refining
`H₀`. -/
theorem isCoarsestStableColoringRefining_coarsestStableColoringRefining
    (A : Matrix V V ℕ) (H₀ : Setoid V) :
    IsCoarsestStableColoringRefining A H₀ (coarsestStableColoringRefining A H₀) := by
  refine ⟨⟨?_, ?_⟩, fun K hK ↦ le_sSup hK⟩
  · exact sSup_le fun K hK ↦ hK.1
  · exact isStableColoring_sSup A _ fun K hK ↦ hK.2

/-- `coarsestStableColoringRefining A H₀` refines `H₀`. -/
theorem coarsestStableColoringRefining_le (A : Matrix V V ℕ) (H₀ : Setoid V) :
    coarsestStableColoringRefining A H₀ ≤ H₀ :=
  (isCoarsestStableColoringRefining_coarsestStableColoringRefining A H₀).1.1

/-- `coarsestStableColoringRefining A H₀` is a stable coloring. -/
theorem isStableColoring_coarsestStableColoringRefining (A : Matrix V V ℕ) (H₀ : Setoid V) :
    IsStableColoring A (coarsestStableColoringRefining A H₀) :=
  (isCoarsestStableColoringRefining_coarsestStableColoringRefining A H₀).1.2

/-- Every stable coloring refining `H₀` also refines `coarsestStableColoringRefining A H₀`. -/
theorem le_coarsestStableColoringRefining (A : Matrix V V ℕ) {H₀ K : Setoid V}
    (hle : K ≤ H₀) (hK : IsStableColoring A K) :
    K ≤ coarsestStableColoringRefining A H₀ :=
  (isCoarsestStableColoringRefining_coarsestStableColoringRefining A H₀).2 ⟨hle, hK⟩

/-- Uniqueness of the coarsest stable coloring refining `H₀`. -/
theorem eq_coarsestStableColoringRefining_of_isCoarsest (A : Matrix V V ℕ) {H₀ H : Setoid V}
    (hH : IsCoarsestStableColoringRefining A H₀ H) :
    H = coarsestStableColoringRefining A H₀ :=
  hH.unique (isCoarsestStableColoringRefining_coarsestStableColoringRefining A H₀)

/-- `coarsestStableColoring A` equals `coarsestStableColoringRefining A ⊤`. -/
theorem coarsestStableColoring_eq (A : Matrix V V ℕ) :
    coarsestStableColoring A = coarsestStableColoringRefining A ⊤ := by
  unfold coarsestStableColoring
  rfl

/-- `coarsestStableColoring A` is a stable coloring of `(V, A)`. -/
theorem isStableColoring_coarsestStableColoring (A : Matrix V V ℕ) :
    IsStableColoring A (coarsestStableColoring A) :=
  isStableColoring_coarsestStableColoringRefining A ⊤

/-- `coarsestStableColoring A` is the coarsest stable coloring of `(V, A)`. -/
theorem isCoarsestStableColoring_coarsestStableColoring (A : Matrix V V ℕ) :
    IsCoarsestStableColoring A (coarsestStableColoring A) :=
  isCoarsestStableColoringRefining_coarsestStableColoringRefining A ⊤

/-- If `H₀` is already a stable coloring, then `coarsestStableColoringRefining A H₀ = H₀`. -/
theorem coarsestStableColoringRefining_eq_self (A : Matrix V V ℕ) {H₀ : Setoid V}
    (hH₀ : IsStableColoring A H₀) :
    coarsestStableColoringRefining A H₀ = H₀ :=
  le_antisymm (coarsestStableColoringRefining_le A H₀)
    (le_coarsestStableColoringRefining A le_rfl hH₀)

/-- If `coarsestStableColoringRefining A H₀ ≤ H ≤ H₀`, then the coarsest stable coloring refining
`H` equals `coarsestStableColoringRefining A H₀`. -/
theorem coarsestStableColoringRefining_eq_of_between (A : Matrix V V ℕ) {H₀ H : Setoid V}
    (hlo : coarsestStableColoringRefining A H₀ ≤ H) (hhi : H ≤ H₀) :
    coarsestStableColoringRefining A H = coarsestStableColoringRefining A H₀ := by
  refine le_antisymm ?_ ?_
  · exact le_coarsestStableColoringRefining A ((coarsestStableColoringRefining_le A H).trans hhi)
      (isStableColoring_coarsestStableColoringRefining A H)
  · exact le_coarsestStableColoringRefining A hlo
      (isStableColoring_coarsestStableColoringRefining A H₀)

/-- Bridge to `CslibFrontier`: for an unweighted simple graph `G`, `coarsestStableColoring` of
its `0`/`1` adjacency matrix coincides with the kernel of `G.stableColoring` from a constant
initial coloring. -/
theorem coarsestStableColoring_adjMatrix_eq_ker_stableColoring
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    coarsestStableColoring (G.adjMatrix ℕ) = Setoid.ker (G.stableColoring (fun _ : V ↦ ())) := by
  have h1 := isCoarsestStableColoring_coarsestStableColoring (G.adjMatrix ℕ)
  have h2 := G.isGreatest_ker_stableColoring (χ₀ := fun _ : V ↦ ())
  have hker : Setoid.ker (fun _ : V ↦ ()) = (⊤ : Setoid V) := by
    ext x y; simp
  rw [hker] at h2
  have hset :
      { K : Setoid V | K ≤ ⊤ ∧ IsStableColoring (G.adjMatrix ℕ) K } =
        { K : Setoid V | K ≤ ⊤ ∧ G.IsEquitablePartition K } := by
    ext K
    simp only [Set.mem_ofPred_eq, isStableColoring_adjMatrix_iff]
  rw [IsCoarsestStableColoring, IsCoarsestStableColoringRefining, hset] at h1
  exact h1.unique h2

end StableColoring

section QuotientGraph

variable {V : Type*} [Fintype V]

/-- Definition 4 (Quotient Graph, `def:qg`, `eq:sc`, `main.tex:170-176`): given a stable coloring
`H` of `(V, A)`, the aggregated adjacency matrix `A'` on `Quotient H` has entry
`A'_{B, B'} = ∑_{l ∈ B'} A_{i, l}` for any representative `i ∈ B`. -/
noncomputable def quotientMatrix (A : Matrix V V ℕ) (H : Setoid V) (hH : IsStableColoring A H) :
    Matrix (Quotient H) (Quotient H) ℕ :=
  Matrix.of fun b b' ↦ Quotient.liftOn b (fun i ↦ blockWeight A H i b') (fun _ _ hij ↦ hH hij b')

/-- Evaluating `quotientMatrix` on `⟦i⟧` and `b'` recovers `blockWeight A H i b'`. -/
@[simp]
theorem quotientMatrix_apply (A : Matrix V V ℕ) (H : Setoid V) (hH : IsStableColoring A H)
    (i : V) (b' : Quotient H) :
    quotientMatrix A H hH (Quotient.mk H i) b' = blockWeight A H i b' := by
  unfold quotientMatrix
  rfl

/-- Representative-based quotient adjacency matrix defined for an arbitrary partition `H` using
`Quotient.out`. It agrees with `quotientMatrix` whenever `H` is a stable coloring, and preserves
size, edge-count, and row-sum invariants unconditionally. -/
noncomputable def quotientMatrixRep (A : Matrix V V ℕ) (H : Setoid V) :
    Matrix (Quotient H) (Quotient H) ℕ :=
  Matrix.of fun b b' ↦ blockWeight A H b.out b'

/-- On a stable coloring `H`, `quotientMatrixRep` agrees identically with `quotientMatrix`. -/
theorem quotientMatrixRep_eq_quotientMatrix (A : Matrix V V ℕ) (H : Setoid V)
    (hH : IsStableColoring A H) :
    quotientMatrixRep A H = quotientMatrix A H hH := by
  ext b b'
  refine Quotient.inductionOn b fun i ↦ ?_
  change blockWeight A H (Quotient.mk H i).out b' = blockWeight A H i b'
  exact hH (Quotient.exact (Quotient.out_eq (Quotient.mk H i))) b'

/-- Row sums of `quotientMatrixRep A H` equal the row sum of `A` at the block representative
(`main.tex:967`). -/
theorem rowSum_quotientMatrixRep_eq (A : Matrix V V ℕ) (H : Setoid V) [Fintype (Quotient H)]
    (b : Quotient H) :
    ∑ b' : Quotient H, quotientMatrixRep A H b b' = ∑ l : V, A b.out l :=
  sum_blockWeight A H b.out

/-- Row sums of `quotientMatrix A H hH` at `⟦i⟧` equal the row sum of `A` at `i`. -/
theorem rowSum_quotientMatrix_eq (A : Matrix V V ℕ) (H : Setoid V) [Fintype (Quotient H)]
    (hH : IsStableColoring A H) (i : V) :
    ∑ b' : Quotient H, quotientMatrix A H hH (Quotient.mk H i) b' = ∑ l : V, A i l := by
  simp_rw [quotientMatrix_apply]
  exact sum_blockWeight A H i

/-- Number of nonzero entries `m = |{(i, j) | A i j ≠ 0}|` of an adjacency matrix `A`. -/
noncomputable def nonzeroCount (A : Matrix V V ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : V × V ↦ A e.1 e.2 ≠ 0).card

/-- `nonzeroCount` with an explicit decidable instance. -/
theorem nonzeroCount_eq_card_filter (A : Matrix V V ℕ)
    [DecidablePred fun e : V × V ↦ A e.1 e.2 ≠ 0] :
    nonzeroCount A = (Finset.univ.filter fun e : V × V ↦ A e.1 e.2 ≠ 0).card := by
  unfold nonzeroCount
  congr 1
  ext e
  simp

/-- The quotient graph has no more nonzero edges than the original graph. -/
theorem nonzeroCount_quotientMatrixRep_le (A : Matrix V V ℕ) (H : Setoid V)
    [Fintype (Quotient H)] :
    nonzeroCount (quotientMatrixRep A H) ≤ nonzeroCount A := by
  classical
  simp_rw [nonzeroCount_eq_card_filter]
  let S := Finset.univ.filter fun e : Quotient H × Quotient H ↦ quotientMatrixRep A H e.1 e.2 ≠ 0
  let T := Finset.univ.filter fun e : V × V ↦ A e.1 e.2 ≠ 0
  have hex : ∀ e : Quotient H × Quotient H, e ∈ S →
      ∃ l : V, Quotient.mk H l = e.2 ∧ A e.1.out l ≠ 0 := by
    intro e he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, quotientMatrixRep,
      Matrix.of_apply, blockWeight_eq_sum_filter] at he
    obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact ⟨l, (Finset.mem_filter.mp hl).2, hne⟩
  choose pick hpick_blk hpick_ne using hex
  refine Finset.card_le_card_of_injOn
    (fun e ↦ if h : e ∈ S then (e.1.out, pick e h) else (e.1.out, e.2.out)) ?_ ?_
  · intro e he
    have heS : e ∈ S := he
    dsimp only
    simp only [Finset.mem_coe, heS, ↓reduceDIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_ne e heS⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁ ∈ S := he₁
    have h2 : e₂ ∈ S := he₂
    dsimp only at heq
    simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
    ext
    · have := congrArg (Quotient.mk H) heq.1
      simpa only [Quotient.out_eq] using this
    · have := congrArg (Quotient.mk H) heq.2
      rwa [hpick_blk e₁ h1, hpick_blk e₂ h2] at this

/-- Every vertex of `quotientMatrixRep A H` has an outgoing edge if every vertex of `A` does. -/
theorem hasOutEdge_quotientMatrixRep (A : Matrix V V ℕ) (H : Setoid V)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) (b : Quotient H) :
    ∃ b' : Quotient H, quotientMatrixRep A H b b' ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := hout b.out
  refine ⟨Quotient.mk H j, ?_⟩
  change blockWeight A H b.out (Quotient.mk H j) ≠ 0
  rw [blockWeight_eq_sum_filter]
  intro hsum
  have hzero := (Finset.sum_eq_zero_iff.mp hsum) j (by simp)
  exact hj hzero

/-- Quotient preservation (`main.tex:179, 403-405`): for a stable coloring `H` of `(V, A)`, a
partition `K` of `Quotient H` is a stable coloring of the quotient graph `(Quotient H, A')` if
and only if its pullback `pullbackSetoid H K` is a stable coloring of `(V, A)`. -/
theorem isStableColoring_quotientMatrix_iff (A : Matrix V V ℕ) (H : Setoid V)
    [Fintype (Quotient H)] (hH : IsStableColoring A H) (K : Setoid (Quotient H)) :
    IsStableColoring (quotientMatrix A H hH) K ↔ IsStableColoring A (pullbackSetoid H K) := by
  classical
  have hwt : ∀ (i : V) (c : Quotient H),
      blockWeight (quotientMatrix A H hH) K (Quotient.mk H i) (Quotient.mk K c) =
        blockWeight A (pullbackSetoid H K) i (Quotient.mk (pullbackSetoid H K) c.out) := by
    intro i c
    rw [blockWeight_mk_eq_sum_filter, blockWeight_mk_eq_sum_filter]
    have hsum :
        ∑ b ∈ Finset.univ.filter (fun b : Quotient H ↦ K c b),
          quotientMatrix A H hH (Quotient.mk H i) b =
        ∑ b ∈ Finset.univ.filter (fun b : Quotient H ↦ K c b),
          ∑ l ∈ Finset.univ.filter (fun l : V ↦ Quotient.mk H l = b), A i l := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [quotientMatrix_apply, blockWeight_eq_sum_filter]
    rw [hsum, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, hcb, rfl⟩
        change K (Quotient.mk H c.out) (Quotient.mk H l)
        rwa [Quotient.out_eq]
      · intro hl
        refine ⟨Quotient.mk H l, ?_, rfl⟩
        have hl' : K (Quotient.mk H c.out) (Quotient.mk H l) := hl
        rwa [Quotient.out_eq] at hl'
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      exact hl₁.symm.trans hl₂
  constructor
  · intro hK i j hij q
    refine Quotient.inductionOn q fun c ↦ ?_
    have hc : Quotient.mk (pullbackSetoid H K) (Quotient.mk H c).out =
        Quotient.mk (pullbackSetoid H K) c := by
      apply Quotient.sound
      exact le_pullbackSetoid H K (Quotient.exact (Quotient.out_eq (Quotient.mk H c)))
    rw [← hc, ← hwt i (Quotient.mk H c), ← hwt j (Quotient.mk H c)]
    exact hK hij (Quotient.mk K (Quotient.mk H c))
  · intro hP x y hxy q
    refine Quotient.inductionOn₃ x y q
      (motive := fun x y q ↦ K x y →
        blockWeight (quotientMatrix A H hH) K x q = blockWeight (quotientMatrix A H hH) K y q)
      (fun i j c h ↦ ?_) hxy
    rw [hwt i c, hwt j c]
    exact hP h (Quotient.mk (pullbackSetoid H K) c.out)

/-- Quotient preservation of the coarsest stable coloring (`main.tex:179, 418`): for any stable
coloring `H` of `(V, A)`, pulling back the coarsest stable coloring of `(Quotient H, A')` yields
the coarsest stable coloring of `(V, A)`. -/
theorem isCoarsestStableColoring_quotientMatrix_iff (A : Matrix V V ℕ) (H : Setoid V)
    [Fintype (Quotient H)] (hH : IsStableColoring A H) (K : Setoid (Quotient H)) :
    IsCoarsestStableColoring (quotientMatrix A H hH) K ↔
      IsCoarsestStableColoring A (pullbackSetoid H K) := by
  constructor
  · intro hK
    refine ⟨⟨le_top, (isStableColoring_quotientMatrix_iff A H hH K).mp hK.1.2⟩, fun L hL ↦ ?_⟩
    have hjoin : IsStableColoring A (H ⊔ L) := by
      have : H ⊔ L = sSup {H, L} := (sSup_pair (a := H) (b := L)).symm
      rw [this]
      refine isStableColoring_sSup A {H, L} fun M hM ↦ ?_
      rcases hM with rfl | rfl
      · exact hH
      · exact hL.2
    have hq : IsStableColoring (quotientMatrix A H hH) (quotientSetoid (le_sup_left : H ≤ H ⊔ L)) :=
      (isStableColoring_quotientMatrix_iff A H hH _).mpr (by simpa using hjoin)
    have hle : quotientSetoid (le_sup_left : H ≤ H ⊔ L) ≤ K := hK.2 ⟨le_top, hq⟩
    have hpb : H ⊔ L ≤ pullbackSetoid H K := by
      have := (pullbackSetoid_le_iff H _ K).mpr hle
      simpa using this
    exact le_sup_right.trans hpb
  · intro hP
    refine ⟨⟨le_top, (isStableColoring_quotientMatrix_iff A H hH K).mpr hP.1.2⟩, fun M hM ↦ ?_⟩
    have hst : IsStableColoring A (pullbackSetoid H M) :=
      (isStableColoring_quotientMatrix_iff A H hH M).mp hM.2
    exact (pullbackSetoid_le_iff H M K).mp (hP.2 ⟨le_top, hst⟩)

end QuotientGraph

section LinearAlgebraicCharacterization

variable {V : Type*} [Fintype V]

/-- Over any semiring `R`, if `H` is a stable coloring of `(V, A)`, then `A` intertwines
block-constant vectors with `quotientMatrix A H hH`. -/
theorem mulVec_comp_quotientMatrix (R : Type*) [Semiring R] (A : Matrix V V ℕ) (H : Setoid V)
    [Fintype (Quotient H)] (hH : IsStableColoring A H) (v : Quotient H → R) :
    (A.map (Nat.cast : ℕ → R)) *ᵥ (v ∘ Quotient.mk H) =
      (((quotientMatrix A H hH).map (Nat.cast : ℕ → R)) *ᵥ v) ∘ Quotient.mk H := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply]
  calc
    ∑ l : V, (A i l : R) * v (Quotient.mk H l)
        = ∑ b : Quotient H,
            ∑ l ∈ Finset.univ.filter (fun l : V ↦ Quotient.mk H l = b),
              (A i l : R) * v (Quotient.mk H l) :=
          (Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (fun l _ ↦ Finset.mem_univ _) _).symm
    _ = ∑ b : Quotient H, (blockWeight A H i b : R) * v b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [blockWeight_eq_sum_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
    _ = ∑ b : Quotient H, (quotientMatrix A H hH (Quotient.mk H i) b : R) * v b := by
          simp only [quotientMatrix_apply]

/-- Over any semiring `R`, if `H` is a stable coloring of `(V, A)`, then `A` leaves
`blockConstSubspace R H` invariant. -/
theorem mulVec_mem_blockConstSubspace_of_isStableColoring (R : Type*) [Semiring R]
    (A : Matrix V V ℕ) (H : Setoid V) (hH : IsStableColoring A H)
    {x : V → R} (hx : x ∈ blockConstSubspace R H) :
    (A.map (Nat.cast : ℕ → R)) *ᵥ x ∈ blockConstSubspace R H := by
  classical
  let v : Quotient H → R := Quotient.lift x fun _ _ hij ↦ hx hij
  have hxcomp : x = v ∘ Quotient.mk H := by ext i; rfl
  rw [hxcomp, mulVec_comp_quotientMatrix R A H hH v]
  intro i j hij
  simp only [Function.comp_apply, Quotient.sound hij]

/-- Linear-algebraic characterization (`eq:inv`, `main.tex:188-192`): a partition `H` is a stable
coloring of `(V, A)` if and only if `A(U_H) ⊆ U_H` over `ℝ`. -/
theorem isStableColoring_iff_mulVec_invariant_real (A : Matrix V V ℕ) (H : Setoid V) :
    IsStableColoring A H ↔
      ∀ x ∈ blockConstSubspace ℝ H,
        (A.map (Nat.cast : ℕ → ℝ)) *ᵥ x ∈ blockConstSubspace ℝ H := by
  classical
  constructor
  · intro hH x hx
    exact mulVec_mem_blockConstSubspace_of_isStableColoring ℝ A H hH hx
  · intro hinv i j hij b
    let x : V → ℝ := fun l ↦ if Quotient.mk H l = b then 1 else 0
    have hx : x ∈ blockConstSubspace ℝ H := by
      intro u v huv
      simp only [x, Quotient.sound huv]
    have hAx := hinv x hx hij
    have heval : ∀ u : V, ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) u = (blockWeight A H u b : ℝ) := by
      intro u
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x, mul_ite, mul_one, mul_zero,
        ← Finset.sum_filter, blockWeight_eq_sum_filter, Nat.cast_sum]
    rw [heval i, heval j] at hAx
    exact Nat.cast_injective hAx

/-- Under the row-sum bound `∑_l A i l < m`, `A(U_H) ⊆ U_H` over `ZMod m` also characterizes
stable colorings. -/
theorem isStableColoring_iff_mulVec_invariant_zmod (A : Matrix V V ℕ) (H : Setoid V)
    {m : ℕ} (hrow : ∀ i : V, ∑ l : V, A i l < m) :
    IsStableColoring A H ↔
      ∀ x ∈ blockConstSubspace (ZMod m) H,
        (A.map (Nat.cast : ℕ → ZMod m)) *ᵥ x ∈ blockConstSubspace (ZMod m) H := by
  classical
  constructor
  · intro hH x hx
    exact mulVec_mem_blockConstSubspace_of_isStableColoring (ZMod m) A H hH hx
  · intro hinv i j hij b
    let x : V → ZMod m := fun l ↦ if Quotient.mk H l = b then 1 else 0
    have hx : x ∈ blockConstSubspace (ZMod m) H := by
      intro u v huv
      simp only [x, Quotient.sound huv]
    have hAx := hinv x hx hij
    have heval : ∀ u : V,
        ((A.map (Nat.cast : ℕ → ZMod m)) *ᵥ x) u = (blockWeight A H u b : ZMod m) := by
      intro u
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x, mul_ite, mul_one, mul_zero,
        ← Finset.sum_filter, blockWeight_eq_sum_filter, Nat.cast_sum]
    rw [heval i, heval j] at hAx
    have hi : blockWeight A H i b < m := (blockWeight_le_rowSum A H i b).trans_lt (hrow i)
    have hj : blockWeight A H j b < m := (blockWeight_le_rowSum A H j b).trans_lt (hrow j)
    have : NeZero m := ⟨by omega⟩
    have hval := congrArg ZMod.val hAx
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval

end LinearAlgebraicCharacterization

end Papers.arxiv_2607_02603
