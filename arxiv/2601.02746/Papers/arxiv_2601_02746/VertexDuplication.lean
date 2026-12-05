module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric
public import Papers.arxiv_2601_02746.Defs
public import Papers.arxiv_2601_02746.Reformulation
public import Papers.arxiv_2601_02746.PrelimGraphs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Vertex Duplication and Core Graphs Satisfying ACK

This module formalizes Section 6.2 (`secondcore` and Example 6.2 / Figure 10
`fig:nuttocore_example`, lines 1636–1713) of Akansha–Sivakumar (`arXiv:2601.02746v1`), working
inside `namespace Papers.arxiv_2601_02746` on canonical `SimpleGraph.blowup` under standard
Lean axioms.

## Main declarations

- **Vertex duplication (`SimpleGraph.blowup`)**: kernel fiber sum (`dupFiberSum`), uniform
  fiber lifting (`liftDupKer`), difference vectors (`dupDiffVec`), and the exact nullity
  formula `blowup_adjNullity`.
- **Theorem 11 (`secondcore`)**:
  - Part (a): `blowup_isCoreGraph_of_isNutGraph`, `blowup_adjNullity_of_isNutGraph`,
    `secondcore_part_a`.
  - Part (b): `hasAckRowSpaceVec_blowup`, `blowup_hasAckRowSpaceVec_of_isNutGraph`,
    `secondcore_part_b`, and combined `secondcore`.
- **Example 6.2 (`fig:nuttocore_example`)**: `ex62Mult`, `ex62Graph`, `ex62VertexEquiv`,
  `ex62Graph_isCoreGraph`, `ex62Graph_adjNullity`, `ex62KerLift`, `ex62Diff11`, `ex62Diff51`,
  `ex62Diff52`, `ex62KerVecs_mulVec_and_linearIndependent`, `ex62Graph_hasAckRowSpaceVec`, and the
  verified erratum `ex62Graph_adjMatrix_mulVec_paperVec_ne_zero`.

## Source correspondence

Corresponds to `arxivsub.tex` (lines 1636–1713):
- Theorem 11 (`secondcore`, lines 1636–1645): `secondcore_part_a`, `secondcore_part_b`,
  `secondcore` (with complete proofs, omitted in the source preprint).
- Example 6.2 & Figure 10 (`fig:nuttocore_example`, lines 1649–1713): `ex62Graph` obtained by
  duplicating vertices `1` (`some 0`) once and `5` (`some 4`) twice in `nutFig2`.

## Formalization Notes

In Example 6.2 (lines 1658 and 1702–1703), the paper sets
`y = (1, 1, 1, -1, -1, -1, -1, -1, 1, -1)ᵀ` (repeating `x₁` twice and `x₅` three times without
scaling) and asserts `A_F y = 0`. In reality `(A_F y)₂ = -1 ≠ 0` (verified by
`ex62Graph_adjMatrix_mulVec_paperVec_ne_zero`). Dividing each block by its multiplicity yields
the genuine kernel vector `ex62KerLift = (1/2, 1/2, 1, -1, -1, -1/3, -1/3, -1/3, 1, -1)ᵀ`, with
which `{ex62KerLift, d_{1,1}, d_{5,1}, d_{5,2}}` spans the 4-dimensional kernel of `A_F`.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Vertex Duplication / Blowup Helpers -/

/-- Canonical embedding picking copy `0` of each vertex when `∀ v, 1 ≤ mult v`. -/
def dupIncl₀ {V : Type*} (mult : V → ℕ) (hmult : ∀ v : V, 1 ≤ mult v) :
    V ↪ (v : V) × Fin (mult v) where
  toFun v := ⟨v, ⟨0, hmult v⟩⟩
  inj' _ _ h := congrArg Sigma.fst h

/-- Evaluation of `dupIncl₀`. -/
@[simp]
theorem dupIncl₀_apply {V : Type*} (mult : V → ℕ) (hmult : ∀ v : V, 1 ≤ mult v) (v : V) :
    dupIncl₀ mult hmult v = ⟨v, ⟨0, hmult v⟩⟩ := by
  rfl

@[instance_reducible]
private def decidableRelBlowupAdj {V : Type*} (G : SimpleGraph V) (mult : V → ℕ)
    [DecidableRel G.Adj] : DecidableRel (G.blowup mult).Adj :=
  fun a b ↦ decidable_of_iff (G.Adj a.1 b.1) blowup_adj.symm

attribute [local instance] decidableRelBlowupAdj

private lemma mem_blowup_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (mult : V → ℕ) [DecidableRel (G.blowup mult).Adj] (b a : (v : V) × Fin (mult v)) :
    a ∈ (G.blowup mult).neighborFinset b ↔ G.Adj b.1 a.1 := by
  rw [mem_neighborFinset, blowup_adj]

private lemma blowup_adjMatrix_apply {V : Type*} (G : SimpleGraph V) (mult : V → ℕ)
    [DecidableRel G.Adj] [DecidableRel (G.blowup mult).Adj]
    (a b : (v : V) × Fin (mult v)) :
    (G.blowup mult).adjMatrix ℝ a b = G.adjMatrix ℝ a.1 b.1 := by
  simp [adjMatrix_apply]

/-- Multiplicity assignment duplicating each vertex `v ∈ T` exactly `m v` additional times
(giving `m v + 1` copies) and leaving `v ∉ T` with `1` copy. -/
def dupMultOfSubset {V : Type*} [DecidableEq V] (T : Finset V) (m : V → ℕ) (v : V) : ℕ :=
  if v ∈ T then m v + 1 else 1

/-- Definitional expansion of `dupMultOfSubset`. -/
theorem dupMultOfSubset_def {V : Type*} [DecidableEq V] (T : Finset V) (m : V → ℕ) :
    dupMultOfSubset T m = fun v ↦ if v ∈ T then m v + 1 else 1 := by
  rfl

/-- Value of `dupMultOfSubset T m` on a vertex in `T`. -/
@[simp]
theorem dupMultOfSubset_apply_of_mem {V : Type*} [DecidableEq V] {T : Finset V} (m : V → ℕ)
    {v : V} (hv : v ∈ T) :
    dupMultOfSubset T m v = m v + 1 := by
  simp [dupMultOfSubset, hv]

/-- Value of `dupMultOfSubset T m` on a vertex outside `T`. -/
@[simp]
theorem dupMultOfSubset_apply_of_notMem {V : Type*} [DecidableEq V] {T : Finset V} (m : V → ℕ)
    {v : V} (hv : v ∉ T) :
    dupMultOfSubset T m v = 1 := by
  simp [dupMultOfSubset, hv]

/-- Every vertex has multiplicity at least `1` under `dupMultOfSubset T m`. -/
theorem one_le_dupMultOfSubset {V : Type*} [DecidableEq V] (T : Finset V) (m : V → ℕ)
    (v : V) : 1 ≤ dupMultOfSubset T m v := by
  by_cases hv : v ∈ T <;> simp [hv]

/-! ### 2. Kernel Compression, Lifting, Difference Vectors, and Nullity -/

/-- Fiber-sum compression `z̄(v) := ∑ j, z(v, j)` of a vector `z` on `(v : V) × Fin (mult v)`. -/
def dupFiberSum {V : Type*} (mult : V → ℕ) (z : ((v : V) × Fin (mult v)) → ℝ) (v : V) : ℝ :=
  ∑ j : Fin (mult v), z ⟨v, j⟩

/-- Definitional expansion of `dupFiberSum`. -/
theorem dupFiberSum_def {V : Type*} (mult : V → ℕ) (z : ((v : V) × Fin (mult v)) → ℝ) :
    dupFiberSum mult z = fun v ↦ ∑ j : Fin (mult v), z ⟨v, j⟩ := by
  rfl

/-- Evaluation of `dupFiberSum mult z` at `v`. -/
@[simp]
theorem dupFiberSum_apply {V : Type*} (mult : V → ℕ) (z : ((v : V) × Fin (mult v)) → ℝ)
    (v : V) :
    dupFiberSum mult z v = ∑ j : Fin (mult v), z ⟨v, j⟩ := by
  rfl

/-- `dupFiberSum` preserves addition. -/
theorem dupFiberSum_add {V : Type*} (mult : V → ℕ)
    (z₁ z₂ : ((v : V) × Fin (mult v)) → ℝ) :
    dupFiberSum mult (z₁ + z₂) = dupFiberSum mult z₁ + dupFiberSum mult z₂ := by
  ext v
  simp [dupFiberSum_apply, Finset.sum_add_distrib]

/-- `dupFiberSum` preserves scalar multiplication. -/
theorem dupFiberSum_smul {V : Type*} (mult : V → ℕ) (c : ℝ)
    (z : ((v : V) × Fin (mult v)) → ℝ) :
    dupFiberSum mult (c • z) = c • dupFiberSum mult z := by
  ext v
  simp [dupFiberSum_apply, Finset.mul_sum]

/-- Row `⟨v, i⟩` of `(G.blowup mult).adjMatrix ℝ *ᵥ z` equals row `v` of
`G.adjMatrix ℝ *ᵥ dupFiberSum mult z`. -/
theorem blowup_adjMatrix_mulVec_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (mult : V → ℕ) [DecidableRel G.Adj] [DecidableRel (G.blowup mult).Adj]
    (z : ((v : V) × Fin (mult v)) → ℝ) (v : V) (i : Fin (mult v)) :
    ((G.blowup mult).adjMatrix ℝ *ᵥ z) ⟨v, i⟩ =
      (G.adjMatrix ℝ *ᵥ dupFiberSum mult z) v := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, blowup_adjMatrix_apply,
    dupFiberSum_apply, Finset.mul_sum]

/-- If `dupFiberSum mult z` is in `ker (G.adjMatrix ℝ)`, then `z` is in
`ker ((G.blowup mult).adjMatrix ℝ)`. -/
theorem blowup_mulVec_eq_zero_of_fiberSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (mult : V → ℕ) [DecidableRel G.Adj] [DecidableRel (G.blowup mult).Adj]
    {z : ((v : V) × Fin (mult v)) → ℝ} (hz : G.adjMatrix ℝ *ᵥ dupFiberSum mult z = 0) :
    (G.blowup mult).adjMatrix ℝ *ᵥ z = 0 := by
  ext ⟨v, i⟩
  rw [blowup_adjMatrix_mulVec_apply, hz, Pi.zero_apply, Pi.zero_apply]

/-- Kernel compression equivalence: when `∀ v, 1 ≤ mult v`, `z` lies in
`ker ((G.blowup mult).adjMatrix ℝ)` iff `dupFiberSum mult z` lies in `ker (G.adjMatrix ℝ)`. -/
theorem blowup_mulVec_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (mult : V → ℕ) [DecidableRel G.Adj] [DecidableRel (G.blowup mult).Adj]
    (hmult : ∀ v : V, 1 ≤ mult v) (z : ((v : V) × Fin (mult v)) → ℝ) :
    (G.blowup mult).adjMatrix ℝ *ᵥ z = 0 ↔ G.adjMatrix ℝ *ᵥ dupFiberSum mult z = 0 := by
  refine ⟨fun hz ↦ ?_, blowup_mulVec_eq_zero_of_fiberSum G mult⟩
  ext v
  rw [← blowup_adjMatrix_mulVec_apply G mult z v ⟨0, hmult v⟩, hz, Pi.zero_apply,
    Pi.zero_apply]

/-- Uniform fiber lift `⟨v, j⟩ ↦ x v / mult v` of a vector `x : V → ℝ`. -/
noncomputable def liftDupKer {V : Type*} (mult : V → ℕ) (x : V → ℝ)
    (a : (v : V) × Fin (mult v)) : ℝ :=
  x a.1 / (mult a.1 : ℝ)

/-- Definitional expansion of `liftDupKer`. -/
theorem liftDupKer_def {V : Type*} (mult : V → ℕ) (x : V → ℝ) :
    liftDupKer mult x = fun a ↦ x a.1 / (mult a.1 : ℝ) := by
  rfl

/-- Evaluation of `liftDupKer mult x` at `⟨v, j⟩`. -/
@[simp]
theorem liftDupKer_apply {V : Type*} (mult : V → ℕ) (x : V → ℝ) (v : V) (j : Fin (mult v)) :
    liftDupKer mult x ⟨v, j⟩ = x v / (mult v : ℝ) := by
  rfl

/-- Compressing `liftDupKer mult x` recovers `x` when every multiplicity is positive. -/
@[simp]
theorem dupFiberSum_liftDupKer {V : Type*} (mult : V → ℕ) (hmult : ∀ v : V, 1 ≤ mult v)
    (x : V → ℝ) :
    dupFiberSum mult (liftDupKer mult x) = x := by
  ext v
  have hv : (mult v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hmult v; omega)
  rw [dupFiberSum_apply]
  simp only [liftDupKer_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ (x v) hv

/-- Kernel lifting: for `G.adjMatrix ℝ *ᵥ x = 0` and positive multiplicities, `liftDupKer mult x`
lies in `ker ((G.blowup mult).adjMatrix ℝ)`. -/
theorem liftDupKer_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V) (mult : V → ℕ)
    [DecidableRel G.Adj] [DecidableRel (G.blowup mult).Adj]
    (hmult : ∀ v : V, 1 ≤ mult v) {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = 0) :
    (G.blowup mult).adjMatrix ℝ *ᵥ liftDupKer mult x = 0 := by
  rw [blowup_mulVec_eq_zero_iff G mult hmult, dupFiberSum_liftDupKer mult hmult x]
  exact hx

/-- Difference vector `e_{v, j₀} - e_{v, j₁}` supported on two copies of `v`. -/
def dupDiffVec {V : Type*} [DecidableEq V] (mult : V → ℕ) (v : V) (j₀ j₁ : Fin (mult v)) :
    ((v : V) × Fin (mult v)) → ℝ :=
  Pi.single ⟨v, j₀⟩ (1 : ℝ) - Pi.single ⟨v, j₁⟩ (1 : ℝ)

/-- Definitional expansion of `dupDiffVec`. -/
theorem dupDiffVec_def {V : Type*} [DecidableEq V] (mult : V → ℕ) (v : V)
    (j₀ j₁ : Fin (mult v)) :
    dupDiffVec mult v j₀ j₁ = Pi.single ⟨v, j₀⟩ (1 : ℝ) - Pi.single ⟨v, j₁⟩ (1 : ℝ) := by
  rfl

/-- Evaluation of `dupDiffVec` at an arbitrary vertex `a`. -/
@[simp]
theorem dupDiffVec_apply {V : Type*} [DecidableEq V] (mult : V → ℕ) (v : V)
    (j₀ j₁ : Fin (mult v)) (a : (v : V) × Fin (mult v)) :
    dupDiffVec mult v j₀ j₁ a =
      (if a = ⟨v, j₀⟩ then (1 : ℝ) else 0) - (if a = ⟨v, j₁⟩ then (1 : ℝ) else 0) := by
  simp [dupDiffVec, Pi.single_apply]

/-- Every difference vector `dupDiffVec mult v j₀ j₁` has zero fiber sum everywhere. -/
@[simp]
theorem dupFiberSum_dupDiffVec {V : Type*} [DecidableEq V] (mult : V → ℕ) (v : V)
    (j₀ j₁ : Fin (mult v)) :
    dupFiberSum mult (dupDiffVec mult v j₀ j₁) = 0 := by
  ext w
  rw [dupFiberSum_apply, Pi.zero_apply]
  by_cases hw : w = v
  · subst hw
    simp only [dupDiffVec_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  · simp [dupDiffVec_apply, hw]

/-- Every difference vector `dupDiffVec mult v j₀ j₁` lies in
`ker ((G.blowup mult).adjMatrix ℝ)`. -/
theorem dupDiffVec_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (mult : V → ℕ)
    [DecidableRel (G.blowup mult).Adj] (v : V) (j₀ j₁ : Fin (mult v)) :
    (G.blowup mult).adjMatrix ℝ *ᵥ dupDiffVec mult v j₀ j₁ = 0 := by
  classical
  apply blowup_mulVec_eq_zero_of_fiberSum
  rw [dupFiberSum_dupDiffVec, Matrix.mulVec_zero]

/-- If `j₀ ≠ j₁`, then `dupDiffVec mult v j₀ j₁` is nonzero. -/
theorem dupDiffVec_ne_zero {V : Type*} [DecidableEq V] (mult : V → ℕ) (v : V)
    {j₀ j₁ : Fin (mult v)} (hne : j₀ ≠ j₁) :
    dupDiffVec mult v j₀ j₁ ≠ 0 := by
  intro h0
  have hv := congrFun h0 ⟨v, j₀⟩
  simp [dupDiffVec_apply, hne] at hv

private lemma sum_fin_eq_zero_add_tail {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j =
      f ⟨0, hn⟩ + ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  have hcast : n = (n - 1) + 1 := by omega
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hcast.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succ]
  congr 1

/-- Exact nullity formula for vertex duplication with positive multiplicities:
`η(G.blowup mult) = η(G) + ∑ v : V, (mult v - 1)`. -/
theorem blowup_adjNullity {V : Type*} [Fintype V] (G : SimpleGraph V)
    (mult : V → ℕ) (hmult : ∀ v : V, 1 ≤ mult v) :
    (G.blowup mult).adjNullity = G.adjNullity + ∑ v : V, (mult v - 1) := by
  classical
  rw [adjNullity_eq_finrank_ker, adjNullity_eq_finrank_ker]
  let φ : LinearMap.ker ((G.blowup mult).adjMatrix ℝ).mulVecLin →ₗ[ℝ]
      LinearMap.ker (G.adjMatrix ℝ).mulVecLin :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨dupFiberSum mult z,
        (blowup_mulVec_eq_zero_iff G mult hmult z).mp hz⟩
      map_add' := fun _ _ ↦ Subtype.ext (dupFiberSum_add mult _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (dupFiberSum_smul mult _ _) }
  have hrange : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨x, hx⟩
    refine ⟨⟨liftDupKer mult x, liftDupKer_mulVec G mult hmult hx⟩, ?_⟩
    exact Subtype.ext (dupFiberSum_liftDupKer mult hmult x)
  let I := Σ v : V, Fin (mult v - 1)
  let mkFiber : (I → ℝ) → ((v : V) × Fin (mult v)) → ℝ := fun c ⟨v, j⟩ ↦
    if hj : j.1 = 0 then ∑ k : Fin (mult v - 1), c ⟨v, k⟩
    else -c ⟨v, ⟨j.1 - 1, by have := j.isLt; omega⟩⟩
  have hmkFiber_sum : ∀ c : I → ℝ, dupFiberSum mult (mkFiber c) = 0 := by
    intro c
    ext v
    rw [dupFiberSum_apply, sum_fin_eq_zero_add_tail (hmult v), Pi.zero_apply]
    have h0 : mkFiber c ⟨v, ⟨0, hmult v⟩⟩ = ∑ k : Fin (mult v - 1), c ⟨v, k⟩ := by
      simp [mkFiber]
    have htail : ∑ k : Fin (mult v - 1), mkFiber c ⟨v, ⟨k.1 + 1, by omega⟩⟩ =
        ∑ k : Fin (mult v - 1), -c ⟨v, k⟩ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mkFiber]
    rw [h0, htail, Finset.sum_neg_distrib, add_neg_cancel]
  have hmkFiber_ker : ∀ c : I → ℝ,
      ⟨mkFiber c, blowup_mulVec_eq_zero_of_fiberSum G mult
        (by rw [hmkFiber_sum, Matrix.mulVec_zero])⟩ ∈ LinearMap.ker φ := by
    intro c
    rw [LinearMap.mem_ker]
    exact Subtype.ext (hmkFiber_sum c)
  let ψ : (I → ℝ) ≃ₗ[ℝ] LinearMap.ker φ :=
    { toFun := fun c ↦ ⟨⟨mkFiber c, _⟩, hmkFiber_ker c⟩
      invFun := fun z ⟨v, k⟩ ↦ -(z.1.1 ⟨v, ⟨k.1 + 1, by have := k.isLt; omega⟩⟩)
      left_inv := fun c ↦ by
        ext ⟨v, k⟩
        simp [mkFiber]
      right_inv := fun ⟨⟨z, hz⟩, hkerz⟩ ↦ by
        have hsum0 : dupFiberSum mult z = 0 := congrArg Subtype.val hkerz
        apply Subtype.ext
        apply Subtype.ext
        ext ⟨v, j⟩
        by_cases hj : j.1 = 0
        · have hj0 : j = ⟨0, hmult v⟩ := Fin.ext hj
          have hv0 : dupFiberSum mult z v = 0 := congrFun hsum0 v
          rw [dupFiberSum_apply, sum_fin_eq_zero_add_tail (hmult v)] at hv0
          subst hj0
          simp only [mkFiber, ↓reduceDIte, Finset.sum_neg_distrib]
          linarith
        · have hj1 : (⟨(j.1 - 1) + 1, by have := j.isLt; omega⟩ : Fin (mult v)) = j :=
            Fin.ext (by dsimp; omega)
          simp [mkFiber, hj, hj1]
      map_add' := fun c₁ c₂ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        ext ⟨v, j⟩
        by_cases hj : j.1 = 0 <;> simp [mkFiber, hj, Finset.sum_add_distrib]
        ring
      map_smul' := fun r c ↦ by
        apply Subtype.ext
        apply Subtype.ext
        ext ⟨v, j⟩
        by_cases hj : j.1 = 0 <;> simp [mkFiber, hj, Finset.mul_sum] }
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = ∑ v : V, (mult v - 1) := by
    rw [← ψ.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp [I]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, hker_dim] at hrn
  omega

/-! ### 3. Theorem 11 (`secondcore`): Core Property and ACK Preservation -/

/-- **Theorem 11(a) (`secondcore`)**: blowing up every vertex of a nut graph `G` with positive
multiplicity yields a core graph. -/
theorem blowup_isCoreGraph_of_isNutGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsNutGraph) {mult : V → ℕ} (hmult : ∀ v : V, 1 ≤ mult v) :
    (G.blowup mult).IsCoreGraph := by
  classical
  have : Nontrivial V := ((isNutGraph_iff G).mp hG).1
  obtain ⟨x, hx_ker, hx_full⟩ := hG.exists_full_ker
  rw [isCoreGraph_iff_exists_full_ker]
  have hne : Nonempty ((v : V) × Fin (mult v)) :=
    let ⟨v⟩ := (inferInstance : Nonempty V)
    ⟨⟨v, ⟨0, hmult v⟩⟩⟩
  refine ⟨hne, liftDupKer mult x, liftDupKer_mulVec G mult hmult hx_ker, fun ⟨v, j⟩ ↦ ?_⟩
  rw [liftDupKer_apply]
  have hm0 : (mult v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hmult v; omega)
  exact div_ne_zero (hx_full v) hm0

/-- Exact nullity of a positive-multiplicity blowup of a nut graph:
`η(G.blowup mult) = 1 + ∑ v : V, (mult v - 1)`. -/
theorem blowup_adjNullity_of_isNutGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsNutGraph) {mult : V → ℕ} (hmult : ∀ v : V, 1 ≤ mult v) :
    (G.blowup mult).adjNullity = 1 + ∑ v : V, (mult v - 1) := by
  classical
  rw [blowup_adjNullity G mult hmult, ((isNutGraph_iff G).mp hG).2.1]

/-- **Theorem 11(a) (`secondcore`, subset-multiplicity form)**: duplicating each vertex `v ∈ T`
`m v ≥ 1` times in a nut graph `G` yields a core graph of nullity `1 + ∑ v ∈ T, m v ≥ 1 + |T|`. -/
theorem secondcore_part_a {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsNutGraph) (T : Finset V) (m : V → ℕ) (hm : ∀ v ∈ T, 1 ≤ m v) :
    (G.blowup (dupMultOfSubset T m)).IsCoreGraph ∧
      (G.blowup (dupMultOfSubset T m)).adjNullity = 1 + ∑ v ∈ T, m v ∧
      1 + T.card ≤ (G.blowup (dupMultOfSubset T m)).adjNullity := by
  have hmult : ∀ v : V, 1 ≤ dupMultOfSubset T m v := one_le_dupMultOfSubset T m
  have hcore := blowup_isCoreGraph_of_isNutGraph hG hmult
  have hsum : ∑ v : V, (dupMultOfSubset T m v - 1) = ∑ v ∈ T, m v := by
    have hsplit : (∑ v : V, (dupMultOfSubset T m v - 1)) =
        ∑ v ∈ Finset.univ, if v ∈ T then m v else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ T <;> simp [dupMultOfSubset, hv]
    rw [hsplit, ← Finset.sum_filter]
    congr 1
    ext v
    simp
  have hnull : (G.blowup (dupMultOfSubset T m)).adjNullity = 1 + ∑ v ∈ T, m v := by
    rw [blowup_adjNullity_of_isNutGraph hG hmult, hsum]
  have hcard : 1 + T.card ≤ (G.blowup (dupMultOfSubset T m)).adjNullity := by
    rw [hnull, Finset.card_eq_sum_ones]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun v hv ↦ hm v hv) 1
  exact ⟨hcore, hnull, hcard⟩

/-- General ACK preservation under vertex duplication: if `G` satisfies the ACK row-space property
and `∀ v, 1 ≤ mult v`, then `G.blowup mult` also satisfies the ACK row-space property. -/
theorem hasAckRowSpaceVec_blowup {V : Type*} [Finite V] {G : SimpleGraph V}
    (hack : G.HasAckRowSpaceVec) {mult : V → ℕ} (hmult : ∀ v : V, 1 ≤ mult v) :
    (G.blowup mult).HasAckRowSpaceVec := by
  classical
  let _ := Fintype.ofFinite V
  rw [hasAckRowSpaceVec_iff_exists_nondup_orth_ker] at hack ⊢
  obtain ⟨S, hS_ne, hS_nondup, hS_orth⟩ := hack
  rw [isNonDuplicateSubset_iff_ne_neighborFinset] at hS_nondup
  let S' : Finset ((v : V) × Fin (mult v)) := Finset.univ.filter (fun a ↦ a.1 ∈ S)
  refine ⟨S', ?_, ?_, ?_⟩
  · obtain ⟨v₀, hv₀⟩ := hS_ne
    exact ⟨⟨v₀, ⟨0, hmult v₀⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  · rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    intro ⟨u, i⟩ heq
    apply hS_nondup u
    ext w
    rw [mem_neighborFinset]
    have hmem : (⟨w, ⟨0, hmult w⟩⟩ : (v : V) × Fin (mult v)) ∈ S' ↔
        (⟨w, ⟨0, hmult w⟩⟩ : (v : V) × Fin (mult v)) ∈
          (G.blowup mult).neighborFinset ⟨u, i⟩ := by
      rw [heq]
    simpa [S', mem_blowup_neighborFinset] using hmem
  · intro z hz
    rw [charVec_dotProduct]
    have hsum : ∑ a ∈ S', z a = ∑ v ∈ S, dupFiberSum mult z v := by
      have h1 : ∑ a ∈ S', z a =
          ∑ a : (v : V) × Fin (mult v), if a.1 ∈ S then z a else 0 := by
        simp [S', Finset.sum_filter]
      rw [h1, Fintype.sum_sigma]
      have h2 : (∑ v : V, ∑ j : Fin (mult v), if v ∈ S then z ⟨v, j⟩ else 0) =
          ∑ v : V, if v ∈ S then dupFiberSum mult z v else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ S <;> simp [dupFiberSum_apply, hv]
      rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, ← charVec_dotProduct]
    exact hS_orth (dupFiberSum mult z) ((blowup_mulVec_eq_zero_iff G mult hmult z).mp hz)

/-- **Theorem 11(b) (`secondcore`)**: if `G` is a nut graph with nonzero kernel vector `x`,
`∀ v, 1 ≤ mult v`, and `S` is a non-duplicate zero-sum subset relative to `x` consisting only of
un-duplicated vertices (`∀ v ∈ S, mult v = 1`), then `G.blowup mult` satisfies ACK via
`S.map (dupIncl₀ mult hmult)`. -/
theorem blowup_hasAckRowSpaceVec_of_isNutGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNutGraph) {mult : V → ℕ} (hmult : ∀ v : V, 1 ≤ mult v)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0)
    {S : Finset V} (hS_zss : IsZeroSumSubset x S) (hS_nondup : IsNonDuplicateSubset G S)
    (hS_mult : ∀ v ∈ S, mult v = 1) :
    (G.blowup mult).HasAckRowSpaceVec := by
  classical
  rw [isZeroSumSubset_iff] at hS_zss
  have hnull : G.adjNullity = 1 := ((isNutGraph_iff G).mp hG).2.1
  let S' : Finset ((v : V) × Fin (mult v)) := S.map (dupIncl₀ mult hmult)
  rw [hasAckRowSpaceVec_iff_exists_nondup_orth_ker]
  refine ⟨S', hS_zss.1.map, ?_, ?_⟩
  · rw [isNonDuplicateSubset_iff_ne_neighborFinset] at hS_nondup ⊢
    intro ⟨u, i⟩ heq
    apply hS_nondup u
    ext w
    rw [mem_neighborFinset]
    have hmem : dupIncl₀ mult hmult w ∈ S' ↔
        dupIncl₀ mult hmult w ∈ (G.blowup mult).neighborFinset ⟨u, i⟩ := by
      rw [heq]
    simpa [S', mem_blowup_neighborFinset] using hmem
  · intro z hz
    have hzbar_ker : G.adjMatrix ℝ *ᵥ dupFiberSum mult z = 0 :=
      (blowup_mulVec_eq_zero_iff G mult hmult z).mp hz
    obtain ⟨c, hc⟩ := exists_smul_eq_of_adjNullity_eq_one hnull hx_ne hx_ker
      (dupFiberSum mult z) hzbar_ker
    rw [charVec_dotProduct, Finset.sum_map]
    have hsum_eq : (∑ v ∈ S, z (dupIncl₀ mult hmult v)) = ∑ v ∈ S, dupFiberSum mult z v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : mult v = 1 := hS_mult v hv
      rw [dupFiberSum_apply, dupIncl₀_apply]
      have huniq : ∀ j : Fin (mult v), j = ⟨0, hmult v⟩ := fun j ↦ Fin.ext (by omega)
      rw [Finset.sum_eq_single ⟨0, hmult v⟩ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    rw [hsum_eq, hc]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hS_zss.2, mul_zero]

/-- **Theorem 11(b) (`secondcore`, subset-multiplicity form)**: if `G` is a nut graph with nonzero
kernel vector `x`, `S` is a non-duplicate zero-sum subset relative to `x`, and `Disjoint S T`,
then duplicating each vertex `v ∈ T` `m v` times yields a graph satisfying ACK. -/
theorem secondcore_part_b {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNutGraph) (T : Finset V) (m : V → ℕ)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0)
    {S : Finset V} (hS_zss : IsZeroSumSubset x S) (hS_nondup : IsNonDuplicateSubset G S)
    (hdisj : Disjoint S T) :
    (G.blowup (dupMultOfSubset T m)).HasAckRowSpaceVec :=
  blowup_hasAckRowSpaceVec_of_isNutGraph hG (one_le_dupMultOfSubset T m) hx_ne hx_ker
    hS_zss hS_nondup fun _ hv ↦ dupMultOfSubset_apply_of_notMem m (Finset.disjoint_left.mp hdisj hv)

/-- **Theorem 11 (`secondcore`, combined parts (a) and (b))**: duplicating each `v ∈ T`
`m v ≥ 1` times in a nut graph `G` yields a core graph of nullity `1 + ∑ v ∈ T, m v ≥ 1 + |T|`
that satisfies the ACK property whenever a non-duplicate zero-sum subset `S` avoids `T`. -/
theorem secondcore {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNutGraph) (T : Finset V) (m : V → ℕ)
    (hm : ∀ v ∈ T, 1 ≤ m v) {x : V → ℝ} (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0)
    {S : Finset V} (hS_zss : IsZeroSumSubset x S) (hS_nondup : IsNonDuplicateSubset G S)
    (hdisj : Disjoint S T) :
    (G.blowup (dupMultOfSubset T m)).IsCoreGraph ∧
      (G.blowup (dupMultOfSubset T m)).adjNullity = 1 + ∑ v ∈ T, m v ∧
      1 + T.card ≤ (G.blowup (dupMultOfSubset T m)).adjNullity ∧
      (G.blowup (dupMultOfSubset T m)).HasAckRowSpaceVec := by
  have ha := secondcore_part_a hG T m hm
  have hb := secondcore_part_b hG T m hx_ne hx_ker hS_zss hS_nondup hdisj
  exact ⟨ha.1, ha.2.1, ha.2.2, hb⟩

/-! ### 4. Example 6.2 (`fig:nuttocore_example`) and Unscaled-Vector Erratum -/

/-- Duplication multiplicities for Example 6.2 on `nutFig2`: vertex `1` (`some 0`) gets `2`
copies (`1, 1'`), vertex `5` (`some 4`) gets `3` copies (`5, 5', 5''`), and all others get `1`. -/
def ex62Mult : Option (Fin 6) → ℕ
  | some 0 => 2
  | some 4 => 3
  | _ => 1

/-- Definitional expansion of `ex62Mult`. -/
theorem ex62Mult_def :
    ex62Mult = fun v : Option (Fin 6) ↦
      match v with | some 0 => 2 | some 4 => 3 | _ => 1 := by
  ext v
  rcases v with _ | i
  · rfl
  · fin_cases i <;> rfl

/-- Evaluation of `ex62Mult` at `none`. -/
@[simp] theorem ex62Mult_none : ex62Mult none = 1 := by rfl

/-- Evaluation of `ex62Mult` at `some i`. -/
@[simp] theorem ex62Mult_some (i : Fin 6) :
    ex62Mult (some i) = match i with | 0 => 2 | 4 => 3 | _ => 1 := by fin_cases i <;> rfl

/-- Every vertex of `nutFig2` has multiplicity at least `1` in `ex62Mult`. -/
theorem one_le_ex62Mult (v : Option (Fin 6)) : 1 ≤ ex62Mult v := by
  rcases v with _ | i
  · simp
  · fin_cases i <;> simp

/-- `ex62Mult` coincides with `dupMultOfSubset {some 0, some 4}` with `1` duplicate at `some 0`
and `2` duplicates at `some 4`. -/
theorem ex62Mult_eq_dupMultOfSubset :
    ex62Mult =
      dupMultOfSubset ({some 0, some 4} : Finset (Option (Fin 6)))
        (fun v ↦ if v = some 0 then 1 else 2) := by
  ext v
  rcases v with _ | i
  · simp
  · fin_cases i <;> simp

/-- The `10`-vertex core graph `F` of Example 6.2 (`fig:nuttocore_example`). -/
def ex62Graph : SimpleGraph ((v : Option (Fin 6)) × Fin (ex62Mult v)) :=
  nutFig2.blowup ex62Mult

/-- Definitional expansion of `ex62Graph`. -/
theorem ex62Graph_def : ex62Graph = nutFig2.blowup ex62Mult := by rfl

/-- Adjacency characterization for `ex62Graph`. -/
@[simp] theorem ex62Graph_adj (a b : (v : Option (Fin 6)) × Fin (ex62Mult v)) :
    ex62Graph.Adj a b ↔ nutFig2.Adj a.1 b.1 := Iff.rfl

/-- Decidable adjacency instance on `ex62Graph`. -/
instance instDecidableRelEx62GraphAdj : DecidableRel ex62Graph.Adj :=
  fun a b ↦ decidable_of_iff (nutFig2.Adj a.1 b.1) (ex62Graph_adj a b).symm

private lemma ex62Graph_adjMatrix_eq :
    ex62Graph.adjMatrix ℝ = (nutFig2.blowup ex62Mult).adjMatrix ℝ := by
  ext a b; simp [adjMatrix_apply]

/-- Explicit enumeration of the `10` vertices of `ex62Graph` in the paper order
`(1, 1', 2, 3, 4, 5, 5', 5'', 6, 7)`. -/
def ex62VertexEquiv : Fin 10 ≃ (v : Option (Fin 6)) × Fin (ex62Mult v) where
  toFun
    | 0 => ⟨some 0, ⟨0, by simp⟩⟩
    | 1 => ⟨some 0, ⟨1, by simp⟩⟩
    | 2 => ⟨some 1, ⟨0, by simp⟩⟩
    | 3 => ⟨some 2, ⟨0, by simp⟩⟩
    | 4 => ⟨some 3, ⟨0, by simp⟩⟩
    | 5 => ⟨some 4, ⟨0, by simp⟩⟩
    | 6 => ⟨some 4, ⟨1, by simp⟩⟩
    | 7 => ⟨some 4, ⟨2, by simp⟩⟩
    | 8 => ⟨some 5, ⟨0, by simp⟩⟩
    | 9 => ⟨none, ⟨0, by simp⟩⟩
  invFun a :=
    match a.1, a.2.1 with
    | some 0, 0 => 0
    | some 0, 1 => 1
    | some 1, 0 => 2
    | some 2, 0 => 3
    | some 3, 0 => 4
    | some 4, 0 => 5
    | some 4, 1 => 6
    | some 4, 2 => 7
    | some 5, 0 => 8
    | none, 0 => 9
    | _, _ => 9
  left_inv k := by fin_cases k <;> rfl
  right_inv a := by
    rcases a with ⟨_ | i, j⟩
    · have hj := j.isLt; simp at hj; fin_cases j; rfl
    · fin_cases i <;> (have hj := j.isLt; simp at hj; fin_cases j <;> rfl)

/-- `ex62Graph` has `10` vertices. -/
theorem ex62Graph_card :
    Fintype.card ((v : Option (Fin 6)) × Fin (ex62Mult v)) = 10 := by
  rw [← Fintype.card_congr ex62VertexEquiv, Fintype.card_fin]

/-- `ex62Graph` is connected. -/
theorem ex62Graph_connected : ex62Graph.Connected := by
  have : Nontrivial (Option (Fin 6)) := ((isNutGraph_iff nutFig2).mp nutFig2_isNutGraph).1
  rw [ex62Graph_def]
  exact nutFig2_connected.blowup fun v ↦
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_ex62Mult v)

/-- By Theorem 11(a), `ex62Graph` is a core graph. -/
theorem ex62Graph_isCoreGraph : ex62Graph.IsCoreGraph := by
  rw [ex62Graph_def]
  exact blowup_isCoreGraph_of_isNutGraph nutFig2_isNutGraph one_le_ex62Mult

/-- `ex62Graph` has real adjacency nullity `4` (in particular, it is not a nut graph). -/
theorem ex62Graph_adjNullity : ex62Graph.adjNullity = 4 := by
  rw [ex62Graph_def, blowup_adjNullity_of_isNutGraph nutFig2_isNutGraph one_le_ex62Mult]
  decide

/-- `ex62Graph` is not a nut graph. -/
theorem ex62Graph_not_isNutGraph : ¬ ex62Graph.IsNutGraph := by
  intro hnut
  have h1 := ((isNutGraph_iff ex62Graph).mp hnut).2.1
  rw [ex62Graph_adjNullity] at h1
  omega

/-- Repaired lifted kernel vector `(1/2, 1/2, 1, -1, -1, -1/3, -1/3, -1/3, 1, -1)ᵀ` for
`ex62Graph`. -/
noncomputable def ex62KerLift : ((v : Option (Fin 6)) × Fin (ex62Mult v)) → ℝ :=
  liftDupKer ex62Mult nutFig2KerVec

/-- Definitional expansion of `ex62KerLift`. -/
theorem ex62KerLift_def : ex62KerLift = liftDupKer ex62Mult nutFig2KerVec := by rfl

/-- Difference vector `d_{1,1} = (1, -1, 0, 0, 0, 0, 0, 0, 0, 0)ᵀ` between copies of vertex `1`. -/
def ex62Diff11 : ((v : Option (Fin 6)) × Fin (ex62Mult v)) → ℝ :=
  dupDiffVec ex62Mult (some 0) ⟨0, by decide⟩ ⟨1, by decide⟩

/-- Difference vector `d_{5,1} = (0, 0, 0, 0, 0, 1, -1, 0, 0, 0)ᵀ` between copies `5, 5'`. -/
def ex62Diff51 : ((v : Option (Fin 6)) × Fin (ex62Mult v)) → ℝ :=
  dupDiffVec ex62Mult (some 4) ⟨0, by decide⟩ ⟨1, by decide⟩

/-- Difference vector `d_{5,2} = (0, 0, 0, 0, 0, 1, 0, -1, 0, 0)ᵀ` between copies `5, 5''`. -/
def ex62Diff52 : ((v : Option (Fin 6)) × Fin (ex62Mult v)) → ℝ :=
  dupDiffVec ex62Mult (some 4) ⟨0, by decide⟩ ⟨2, by decide⟩

/-- Explicit coordinate tuple of `ex62KerLift` in paper order. -/
theorem ex62KerLift_comp_equiv :
    ex62KerLift ∘ ex62VertexEquiv =
      ![1 / 2, 1 / 2, 1, -1, -1, -1 / 3, -1 / 3, -1 / 3, 1, -1] := by
  ext k
  fin_cases k <;> simp [ex62KerLift_def, ex62VertexEquiv]

/-- Explicit coordinate tuples of `ex62Diff11`, `ex62Diff51`, `ex62Diff52` in paper order. -/
theorem ex62DiffVecs_comp_equiv :
    ex62Diff11 ∘ ex62VertexEquiv = ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      ex62Diff51 ∘ ex62VertexEquiv = ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0] ∧
      ex62Diff52 ∘ ex62VertexEquiv = ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [ex62Diff11, ex62Diff51, ex62Diff52, ex62VertexEquiv]

/-- All four kernel vectors `{ex62KerLift, ex62Diff11, ex62Diff51, ex62Diff52}` lie in
`ker (ex62Graph.adjMatrix ℝ)` and are linearly independent. -/
theorem ex62KerVecs_mulVec_and_linearIndependent :
    ex62Graph.adjMatrix ℝ *ᵥ ex62KerLift = 0 ∧
      ex62Graph.adjMatrix ℝ *ᵥ ex62Diff11 = 0 ∧
      ex62Graph.adjMatrix ℝ *ᵥ ex62Diff51 = 0 ∧
      ex62Graph.adjMatrix ℝ *ᵥ ex62Diff52 = 0 ∧
      LinearIndependent ℝ ![ex62KerLift, ex62Diff11, ex62Diff51, ex62Diff52] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ex62Graph_adjMatrix_eq, ex62KerLift_def]
    exact liftDupKer_mulVec nutFig2 ex62Mult one_le_ex62Mult nutFig2KerVec_mulVec
  · rw [ex62Graph_adjMatrix_eq]
    exact dupDiffVec_mulVec_eq_zero nutFig2 ex62Mult (some 0) ⟨0, by decide⟩ ⟨1, by decide⟩
  · rw [ex62Graph_adjMatrix_eq]
    exact dupDiffVec_mulVec_eq_zero nutFig2 ex62Mult (some 4) ⟨0, by decide⟩ ⟨1, by decide⟩
  · rw [ex62Graph_adjMatrix_eq]
    exact dupDiffVec_mulVec_eq_zero nutFig2 ex62Mult (some 4) ⟨0, by decide⟩ ⟨2, by decide⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc (ex62VertexEquiv 2)
    have h1 := congrFun hc (ex62VertexEquiv 1)
    have h2 := congrFun hc (ex62VertexEquiv 6)
    have h3 := congrFun hc (ex62VertexEquiv 7)
    simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      at h0 h1 h2 h3
    change c 0 * (ex62KerLift ∘ ex62VertexEquiv) 2 + c 1 * (ex62Diff11 ∘ ex62VertexEquiv) 2 +
        c 2 * (ex62Diff51 ∘ ex62VertexEquiv) 2 + c 3 * (ex62Diff52 ∘ ex62VertexEquiv) 2 = 0 at h0
    change c 0 * (ex62KerLift ∘ ex62VertexEquiv) 1 + c 1 * (ex62Diff11 ∘ ex62VertexEquiv) 1 +
        c 2 * (ex62Diff51 ∘ ex62VertexEquiv) 1 + c 3 * (ex62Diff52 ∘ ex62VertexEquiv) 1 = 0 at h1
    change c 0 * (ex62KerLift ∘ ex62VertexEquiv) 6 + c 1 * (ex62Diff11 ∘ ex62VertexEquiv) 6 +
        c 2 * (ex62Diff51 ∘ ex62VertexEquiv) 6 + c 3 * (ex62Diff52 ∘ ex62VertexEquiv) 6 = 0 at h2
    change c 0 * (ex62KerLift ∘ ex62VertexEquiv) 7 + c 1 * (ex62Diff11 ∘ ex62VertexEquiv) 7 +
        c 2 * (ex62Diff51 ∘ ex62VertexEquiv) 7 + c 3 * (ex62Diff52 ∘ ex62VertexEquiv) 7 = 0 at h3
    rw [ex62KerLift_comp_equiv, ex62DiffVecs_comp_equiv.1, ex62DiffVecs_comp_equiv.2.1,
      ex62DiffVecs_comp_equiv.2.2] at h0 h1 h2 h3
    have hc0 : c 0 = 0 := by norm_num at h0; linarith
    have hc1 : c 1 = 0 := by norm_num at h1; linarith
    have hc2 : c 2 = 0 := by norm_num at h2; linarith
    have hc3 : c 3 = 0 := by norm_num at h3; linarith
    fin_cases i <;> assumption

/-- Zero-sum subset `{some 2, some 5}` (paper vertices `{3, 6}`) in `nutFig2`, avoiding
`{some 0, some 4}` (vertices `{1, 5}`). -/
def ex62ZeroSumSubset : Finset (Option (Fin 6)) :=
  {some 2, some 5}

/-- Definitional expansion of `ex62ZeroSumSubset`. -/
theorem ex62ZeroSumSubset_def : ex62ZeroSumSubset = {some 2, some 5} := by rfl

/-- `ex62ZeroSumSubset` is a non-duplicate zero-sum subset of `nutFig2` disjoint from
`{some 0, some 4}`. -/
theorem ex62ZeroSumSubset_props :
    IsZeroSumSubset nutFig2KerVec ex62ZeroSumSubset ∧
      IsNonDuplicateSubset nutFig2 ex62ZeroSumSubset ∧
      Disjoint ex62ZeroSumSubset ({some 0, some 4} : Finset (Option (Fin 6))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isZeroSumSubset_iff]
    refine ⟨⟨some 2, by simp [ex62ZeroSumSubset_def]⟩, ?_⟩
    rw [ex62ZeroSumSubset_def, Finset.sum_pair (by decide : (some 2 : Option (Fin 6)) ≠ some 5)]
    simp
  · rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    rintro (_ | i) heq
    · have hmem : (some 2 : Option (Fin 6)) ∈ nutFig2.neighborFinset none := by
        rw [← heq]; simp [ex62ZeroSumSubset_def]
      simp [mem_neighborFinset, nutFig2_adj_iff] at hmem
    · fin_cases i
      · have hmem : (some 1 : Option (Fin 6)) ∈ nutFig2.neighborFinset (some 0) := by
          simp [mem_neighborFinset, nutFig2_adj_iff, fig2BaseGraph_adj, fig2BaseEdges_def]
        have hmem' : (some 1 : Option (Fin 6)) ∈ ex62ZeroSumSubset := by
          dsimp at heq; rw [heq]; exact hmem
        simp [ex62ZeroSumSubset_def] at hmem'
      · have hmem : (some 2 : Option (Fin 6)) ∈ ex62ZeroSumSubset := by simp [ex62ZeroSumSubset_def]
        dsimp at heq; rw [heq] at hmem
        simp [mem_neighborFinset, nutFig2_adj_iff, fig2BaseGraph_adj, fig2BaseEdges_def] at hmem
      · have hmem : (some 5 : Option (Fin 6)) ∈ ex62ZeroSumSubset := by simp [ex62ZeroSumSubset_def]
        dsimp at heq; rw [heq] at hmem
        simp [mem_neighborFinset, nutFig2_adj_iff, fig2BaseGraph_adj, fig2BaseEdges_def] at hmem
      · have hmem : (some 5 : Option (Fin 6)) ∈ ex62ZeroSumSubset := by simp [ex62ZeroSumSubset_def]
        dsimp at heq; rw [heq] at hmem
        simp [mem_neighborFinset, nutFig2_adj_iff, fig2BaseGraph_adj, fig2BaseEdges_def] at hmem
      · have hmem : (some 2 : Option (Fin 6)) ∈ ex62ZeroSumSubset := by simp [ex62ZeroSumSubset_def]
        dsimp at heq; rw [heq] at hmem
        simp [mem_neighborFinset, nutFig2_adj_iff, fig2BaseGraph_adj, fig2BaseEdges_def] at hmem
      · have hmem : (some 5 : Option (Fin 6)) ∈ ex62ZeroSumSubset := by simp [ex62ZeroSumSubset_def]
        dsimp at heq; rw [heq] at hmem
        simp [mem_neighborFinset] at hmem
  · simp [ex62ZeroSumSubset_def]

/-- By Theorem 11(b), `ex62Graph` satisfies the ACK row-space property. -/
theorem ex62Graph_hasAckRowSpaceVec : ex62Graph.HasAckRowSpaceVec := by
  have hne : nutFig2KerVec ≠ 0 := by
    intro h0
    have := congrFun h0 none
    simp at this
  have hprops := ex62ZeroSumSubset_props
  have hm : ∀ v ∈ ex62ZeroSumSubset, ex62Mult v = 1 := by
    intro v hv
    rw [ex62ZeroSumSubset_def] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  rw [ex62Graph_def]
  exact blowup_hasAckRowSpaceVec_of_isNutGraph nutFig2_isNutGraph one_le_ex62Mult hne
    nutFig2KerVec_mulVec hprops.1 hprops.2.1 hm

/-- Unscaled candidate vector `y = (1, 1, 1, -1, -1, -1, -1, -1, 1, -1)ᵀ` printed in
Example 6.2 (`arxivsub.tex` line 1658). -/
def ex62PaperVec (a : (v : Option (Fin 6)) × Fin (ex62Mult v)) : ℝ :=
  nutFig2KerVec a.1

/-- Definitional expansion of `ex62PaperVec`. -/
theorem ex62PaperVec_def :
    ex62PaperVec = fun a : (v : Option (Fin 6)) × Fin (ex62Mult v) ↦ nutFig2KerVec a.1 := by
  rfl

/-- Evaluation of `ex62PaperVec` at `a`. -/
@[simp] theorem ex62PaperVec_apply (a : (v : Option (Fin 6)) × Fin (ex62Mult v)) :
    ex62PaperVec a = nutFig2KerVec a.1 := by rfl

/-- `ex62PaperVec` matches the printed tuple `(1, 1, 1, -1, -1, -1, -1, -1, 1, -1)ᵀ` under
`ex62VertexEquiv`. -/
theorem ex62PaperVec_comp_equiv :
    ex62PaperVec ∘ ex62VertexEquiv = ![1, 1, 1, -1, -1, -1, -1, -1, 1, -1] := by
  ext k
  fin_cases k <;> simp [ex62VertexEquiv]

/-- **Verified erratum for Example 6.2**: `(A_F y)₂ = -1` at vertex `2` (`⟨some 1, 0⟩`). -/
theorem ex62Graph_adjMatrix_mulVec_paperVec_eval :
    (ex62Graph.adjMatrix ℝ *ᵥ ex62PaperVec) ⟨some 1, ⟨0, by simp⟩⟩ = -1 := by
  rw [ex62Graph_adjMatrix_eq, blowup_adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
  have hnbr : nutFig2.neighborFinset (some 1) = {some 0, some 4} := by
    ext b
    rcases b with _ | j
    · simp [mem_neighborFinset, nutFig2_adj_iff]
    · fin_cases j <;> simp [mem_neighborFinset, nutFig2_adj_iff, fig2BaseGraph_adj,
        fig2BaseEdges_def]
  rw [hnbr, Finset.sum_pair (by decide : (some 0 : Option (Fin 6)) ≠ some 4)]
  simp only [dupFiberSum_apply, ex62PaperVec_apply, nutFig2KerVec_some, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ex62Mult_some, nsmul_eq_mul]
  norm_num

/-- **Verified erratum for Example 6.2**: the unscaled vector `ex62PaperVec` does not lie in
`ker (ex62Graph.adjMatrix ℝ)`. -/
theorem ex62Graph_adjMatrix_mulVec_paperVec_ne_zero :
    ex62Graph.adjMatrix ℝ *ᵥ ex62PaperVec ≠ 0 := by
  intro h0
  have hv := congrFun h0 ⟨some 1, ⟨0, by simp⟩⟩
  rw [ex62Graph_adjMatrix_mulVec_paperVec_eval, Pi.zero_apply] at hv
  norm_num at hv

end Papers.arxiv_2601_02746
