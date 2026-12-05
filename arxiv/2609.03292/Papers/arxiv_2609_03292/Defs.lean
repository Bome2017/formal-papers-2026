module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.Data.Multiset.Sort

/-!
# Hückel Matrices, Ground State Energy, and Free Transitive Graph Actions

This module formalizes the foundational Hückel-theory definitions, ground state energy, and free
transitive actions by graph automorphisms (`f.t.a.`) from George Henderson-Walshe, *The Buckyball
Spectrum* (`arXiv:2609.03292`, `buckyball_collated.tex`,
Sections 1–2 and Equations (2)–(5)). All proofs use only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_03292`:

- **Hückel matrices**:
  - `huckelMatrix`, `huckelMatrix_def`, `huckelMatrix_apply`, `huckelMatrix_map`,
    `transpose_huckelMatrix`, `isHermitian_huckelMatrix`, `isHermitian_huckelMatrix_rclike`.
  - `twoBondHuckelMatrix`, `twoBondHuckelMatrix_def`, `twoBondHuckelMatrix_apply`,
    `twoBondHuckelMatrix_map`, `transpose_twoBondHuckelMatrix`, `isHermitian_twoBondHuckelMatrix`,
    `isHermitian_twoBondHuckelMatrix_rclike`, `huckelMatrix_eq_twoBondHuckelMatrix`.
- **Ground state energy**:
  - `groundStateEnergy`, `groundStateEnergy_def`, `groundStateEnergy_zero`,
    `groundStateEnergy_two_mul`, `groundStateEnergy_eq_two_mul_sum_neg`,
    `groundStateEnergy_two_mul_of_card_neg`.
- **Free, transitive actions by graph automorphisms**:
  - `IsFTAAction`, `IsFTAAction.sup`, `IsFTAAction.basepointEquiv`,
    `IsFTAAction.basepointEquiv_apply`, `IsFTAAction.basepointEquiv_symm_apply_smul`,
    `IsFTAAction.basepointEquiv_symm_smul_basepoint`, `IsFTAAction.basepointEquiv_symm_smul`,
    `IsFTAAction.basepointEquiv_symm_self`, `IsFTAAction.toAutHom`, `IsFTAAction.toAutHom_apply`,
    `IsFTAAction.toAutHom_symm_apply`.
  - `ftaGenSet`, `mem_ftaGenSet_iff`, `instDecidablePredMemFtaGenSet`, `one_notMem_ftaGenSet`,
    `inv_mem_ftaGenSet_iff`, `IsFTAAction.isoMulCayley`, `IsFTAAction.isoMulCayley_apply`,
    `IsFTAAction.isoMulCayley_symm_apply`, `instIsFTAActionMulCayley`.

## Source correspondence

Corresponds to `buckyball_collated.tex`:
- Section 1 (`lines 88–143`):
  - Equations (2)–(3) (`\label{eq:adjacency matrix def}`, `lines 107–116`):
    `huckelMatrix`, `huckelMatrix_apply`, `isHermitian_huckelMatrix`.
  - Equation (5) (`\label{eq:Huckel_matrix}`, `lines 138–140`):
    `twoBondHuckelMatrix`, `huckelMatrix_eq_twoBondHuckelMatrix`.
  - Ground state energy (`line 142`): `groundStateEnergy`, `groundStateEnergy_two_mul`,
    `groundStateEnergy_eq_two_mul_sum_neg`.
- Section 2 (`lines 144–160`):
  - Free, transitive action by graph automorphisms (`f.t.a.`): `IsFTAAction`,
    `IsFTAAction.basepointEquiv`, `IsFTAAction.toAutHom`, `ftaGenSet`,
    `IsFTAAction.isoMulCayley`, `instIsFTAActionMulCayley`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03292

open SimpleGraph Matrix

/-! ### 1. Hückel Matrices -/

section HuckelMatrix

variable {V R : Type*}

/-- The Hückel Hamiltonian matrix `α • I + β • A(X)` of a simple graph `X` over a semiring `R`. -/
def huckelMatrix [DecidableEq V] [Semiring R] (α β : R) (X : SimpleGraph V)
    [DecidableRel X.Adj] : Matrix V V R :=
  α • (1 : Matrix V V R) + β • X.adjMatrix R

/-- Definitional expansion of `huckelMatrix`. -/
theorem huckelMatrix_def [DecidableEq V] [Semiring R] (α β : R) (X : SimpleGraph V)
    [DecidableRel X.Adj] :
    huckelMatrix α β X = α • (1 : Matrix V V R) + β • X.adjMatrix R := by
  rfl

@[simp]
theorem huckelMatrix_apply [DecidableEq V] [Semiring R] (α β : R) (X : SimpleGraph V)
    [DecidableRel X.Adj] (i j : V) :
    huckelMatrix α β X i j = (if i = j then α else 0) + (if X.Adj i j then β else 0) := by
  simp [huckelMatrix, Matrix.one_apply, mul_ite]

/-- Mapping a ring homomorphism entrywise across `huckelMatrix` maps its scalar parameters. -/
theorem huckelMatrix_map {S : Type*} [DecidableEq V] [Semiring R] [Semiring S] (f : R →+* S)
    (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj] :
    (huckelMatrix α β X).map f = huckelMatrix (f α) (f β) X := by
  ext i j
  simp only [Matrix.map_apply, huckelMatrix_apply, map_add]
  congr 1 <;> split_ifs <;> simp

@[simp]
theorem transpose_huckelMatrix [DecidableEq V] [Semiring R] (α β : R) (X : SimpleGraph V)
    [DecidableRel X.Adj] :
    (huckelMatrix α β X)ᵀ = huckelMatrix α β X := by
  ext i j
  simp [adj_comm, eq_comm]

private theorem isHermitian_adjMatrix_star [CommSemiring R] [StarRing R]
    (X : SimpleGraph V) [DecidableRel X.Adj] :
    (X.adjMatrix R).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, adjMatrix_apply, adj_comm]
  split_ifs <;> simp

private theorem isHermitian_huckelMatrix_of_isSelfAdjoint [DecidableEq V] [CommSemiring R]
    [StarRing R] {α β : R} (hα : IsSelfAdjoint α) (hβ : IsSelfAdjoint β)
    (X : SimpleGraph V) [DecidableRel X.Adj] :
    (huckelMatrix α β X).IsHermitian := by
  rw [huckelMatrix_def]
  exact (Matrix.isHermitian_one.smul hα).add ((isHermitian_adjMatrix_star X).smul hβ)

/-- Over `ℝ`, the Hückel matrix `huckelMatrix α β X` is Hermitian (symmetric). -/
theorem isHermitian_huckelMatrix [DecidableEq V] (α β : ℝ) (X : SimpleGraph V)
    [DecidableRel X.Adj] :
    (huckelMatrix α β X).IsHermitian :=
  isHermitian_huckelMatrix_of_isSelfAdjoint (IsSelfAdjoint.all α) (IsSelfAdjoint.all β) X

/-- Over any `RCLike` scalar field `𝕜`, the Hückel matrix with real parameters `α, β : ℝ` is
Hermitian. -/
theorem isHermitian_huckelMatrix_rclike {𝕜 : Type*} [DecidableEq V] [RCLike 𝕜] (α β : ℝ)
    (X : SimpleGraph V) [DecidableRel X.Adj] :
    (huckelMatrix (α : 𝕜) (β : 𝕜) X).IsHermitian :=
  isHermitian_huckelMatrix_of_isSelfAdjoint (RCLike.conj_ofReal α) (RCLike.conj_ofReal β) X

/-- The two-bond Hückel Hamiltonian matrix `α • I + β • A(X₁) + γ • A(X₂)` splitting single and
double bonds into two simple graphs `X₁` and `X₂` on the same vertex set. -/
def twoBondHuckelMatrix [DecidableEq V] [Semiring R] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] : Matrix V V R :=
  α • (1 : Matrix V V R) + β • X₁.adjMatrix R + γ • X₂.adjMatrix R

/-- Definitional expansion of `twoBondHuckelMatrix`. -/
theorem twoBondHuckelMatrix_def [DecidableEq V] [Semiring R] (α β γ : R)
    (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] :
    twoBondHuckelMatrix α β γ X₁ X₂ =
      α • (1 : Matrix V V R) + β • X₁.adjMatrix R + γ • X₂.adjMatrix R := by
  rfl

@[simp]
theorem twoBondHuckelMatrix_apply [DecidableEq V] [Semiring R] (α β γ : R)
    (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] (i j : V) :
    twoBondHuckelMatrix α β γ X₁ X₂ i j =
      (if i = j then α else 0) + (if X₁.Adj i j then β else 0) +
        (if X₂.Adj i j then γ else 0) := by
  simp [twoBondHuckelMatrix, Matrix.one_apply, mul_ite]

/-- Mapping a ring homomorphism entrywise across `twoBondHuckelMatrix` maps its scalar
parameters. -/
theorem twoBondHuckelMatrix_map {S : Type*} [DecidableEq V] [Semiring R] [Semiring S]
    (f : R →+* S) (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] :
    (twoBondHuckelMatrix α β γ X₁ X₂).map f = twoBondHuckelMatrix (f α) (f β) (f γ) X₁ X₂ := by
  ext i j
  simp only [Matrix.map_apply, twoBondHuckelMatrix_apply, map_add]
  congr 1
  · congr 1 <;> split_ifs <;> simp
  · split_ifs <;> simp

@[simp]
theorem transpose_twoBondHuckelMatrix [DecidableEq V] [Semiring R] (α β γ : R)
    (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] :
    (twoBondHuckelMatrix α β γ X₁ X₂)ᵀ = twoBondHuckelMatrix α β γ X₁ X₂ := by
  ext i j
  simp [adj_comm, eq_comm]

private theorem isHermitian_twoBondHuckelMatrix_of_isSelfAdjoint [DecidableEq V] [CommSemiring R]
    [StarRing R] {α β γ : R} (hα : IsSelfAdjoint α) (hβ : IsSelfAdjoint β)
    (hγ : IsSelfAdjoint γ) (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] :
    (twoBondHuckelMatrix α β γ X₁ X₂).IsHermitian := by
  rw [twoBondHuckelMatrix_def]
  exact ((Matrix.isHermitian_one.smul hα).add ((isHermitian_adjMatrix_star X₁).smul hβ)).add
    ((isHermitian_adjMatrix_star X₂).smul hγ)

/-- Over `ℝ`, the two-bond Hückel matrix `twoBondHuckelMatrix α β γ X₁ X₂` is Hermitian
(symmetric). -/
theorem isHermitian_twoBondHuckelMatrix [DecidableEq V] (α β γ : ℝ) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] :
    (twoBondHuckelMatrix α β γ X₁ X₂).IsHermitian :=
  isHermitian_twoBondHuckelMatrix_of_isSelfAdjoint
    (IsSelfAdjoint.all α) (IsSelfAdjoint.all β) (IsSelfAdjoint.all γ) X₁ X₂

/-- Over any `RCLike` scalar field `𝕜`, the two-bond Hückel matrix with real parameters
`α, β, γ : ℝ` is Hermitian. -/
theorem isHermitian_twoBondHuckelMatrix_rclike {𝕜 : Type*} [DecidableEq V] [RCLike 𝕜]
    (α β γ : ℝ) (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] :
    (twoBondHuckelMatrix (α : 𝕜) (β : 𝕜) (γ : 𝕜) X₁ X₂).IsHermitian :=
  isHermitian_twoBondHuckelMatrix_of_isSelfAdjoint
    (RCLike.conj_ofReal α) (RCLike.conj_ofReal β) (RCLike.conj_ofReal γ) X₁ X₂

/-- When `X₁` and `X₂` are edge-disjoint and `β = γ`, the two-bond Hückel matrix reduces to the
single-graph Hückel matrix of the join graph `X₁ ⊔ X₂`. -/
theorem huckelMatrix_eq_twoBondHuckelMatrix [DecidableEq V] [Semiring R] (α : R) {β γ : R}
    (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj]
    (hdisj : ∀ u v, ¬ (X₁.Adj u v ∧ X₂.Adj u v)) (hβγ : β = γ) :
    huckelMatrix α β (X₁ ⊔ X₂) = twoBondHuckelMatrix α β γ X₁ X₂ := by
  subst hβγ
  ext i j
  simp only [huckelMatrix_apply, twoBondHuckelMatrix_apply, sup_adj]
  by_cases h₁ : X₁.Adj i j <;> by_cases h₂ : X₂.Adj i j
  · exact absurd ⟨h₁, h₂⟩ (hdisj i j)
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

end HuckelMatrix

/-! ### 2. Ground State Energy -/

section GroundStateEnergy

/-- The ground state energy of a system with `n` electrons and orbital energy multiset `evals`:
the sum of the `n` lowest eigenvalues when each eigenvalue is counted with multiplicity two by the
Pauli exclusion principle. -/
noncomputable def groundStateEnergy (evals : Multiset ℝ) (n : ℕ) : ℝ :=
  ((2 • evals).sort (· ≤ ·) |>.take n).sum

/-- Definitional expansion of `groundStateEnergy`. -/
theorem groundStateEnergy_def (evals : Multiset ℝ) (n : ℕ) :
    groundStateEnergy evals n = ((2 • evals).sort (· ≤ ·) |>.take n).sum := by
  rfl

@[simp]
theorem groundStateEnergy_zero (evals : Multiset ℝ) : groundStateEnergy evals 0 = 0 := by
  simp [groundStateEnergy]

private def dupSorted (l : List ℝ) : List ℝ :=
  l.flatMap fun x ↦ [x, x]

private lemma dupSorted_coe (l : List ℝ) :
    ((dupSorted l : List ℝ) : Multiset ℝ) = 2 • (l : Multiset ℝ) := by
  induction l with
  | nil => simp [dupSorted]
  | cons x xs ih =>
    change (x ::ₘ x ::ₘ (dupSorted xs : Multiset ℝ)) = 2 • (x ::ₘ (xs : Multiset ℝ))
    rw [ih, two_smul, two_smul]
    simp only [← Multiset.singleton_add]
    ac_rfl

private lemma pairwise_dupSorted {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) :
    (dupSorted l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [dupSorted]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    simp only [dupSorted, List.flatMap_cons, List.cons_append, List.nil_append,
      List.pairwise_cons, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ih hl.2⟩
    · rintro y (rfl | ⟨z, hz, hy⟩)
      · exact le_rfl
      · rcases hy with rfl | rfl <;> exact hl.1 _ hz
    · rintro y ⟨z, hz, hy⟩
      rcases hy with rfl | rfl <;> exact hl.1 _ hz

private lemma sort_two_smul (evals : Multiset ℝ) :
    (2 • evals).sort (· ≤ ·) = dupSorted (evals.sort (· ≤ ·)) := by
  symm
  rw [Multiset.eq_sort_iff]
  refine ⟨pairwise_dupSorted (Multiset.pairwise_sort _ _), ?_⟩
  rw [dupSorted_coe, Multiset.sort_eq]

private lemma sum_take_two_mul_dupSorted (l : List ℝ) (k : ℕ) :
    ((dupSorted l).take (2 * k)).sum = 2 * (l.take k).sum := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [dupSorted]
    | cons x xs =>
      rw [Nat.mul_succ]
      change ((x :: x :: dupSorted xs).take (2 * k + 2)).sum = 2 * ((x :: xs).take (k + 1)).sum
      rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons,
        List.sum_cons, List.sum_cons, List.sum_cons, ih xs]
      ring

/-- For an even electron count `2 * k`, the ground state energy is twice the sum of the `k` lowest
eigenvalues. -/
theorem groundStateEnergy_two_mul (evals : Multiset ℝ) (k : ℕ) :
    groundStateEnergy evals (2 * k) = 2 * (evals.sort (· ≤ ·) |>.take k).sum := by
  rw [groundStateEnergy_def, sort_two_smul, sum_take_two_mul_dupSorted]

/-- If the count `k` lies between the number of strictly negative eigenvalues and the number of
nonpositive eigenvalues in `evals`, then the ground state energy at `2 * k` equals twice the sum
of the negative eigenvalues. -/
theorem groundStateEnergy_eq_two_mul_sum_neg (evals : Multiset ℝ) (k : ℕ)
    (hneg : (evals.filter (· < 0)).card ≤ k)
    (hle : k ≤ (evals.filter (· ≤ 0)).card) :
    groundStateEnergy evals (2 * k) = 2 * (evals.filter (· < 0)).sum := by
  classical
  rw [groundStateEnergy_two_mul]
  congr 1
  let sNeg := evals.filter (· < 0)
  let sZero := evals.filter (· = 0)
  let sLe := evals.filter (· ≤ 0)
  let sPos := evals.filter (0 < ·)
  have hsLe_split : sLe = sNeg + sZero := by
    ext x
    simp only [sLe, sNeg, sZero, Multiset.count_add, Multiset.count_filter]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hle_iff : x ≤ 0 ↔ x < 0 := ⟨fun h ↦ lt_of_le_of_ne h hx0, le_of_lt⟩
      split_ifs <;> simp_all
  have hevals_split : evals = sLe + sPos := by
    ext x
    simp only [sLe, sPos, Multiset.count_add, Multiset.count_filter]
    rcases le_or_gt x 0 with hx | hx
    · have hnot : ¬ (0 < x) := not_lt_of_ge hx
      simp [hx, hnot]
    · have hnot : ¬ (x ≤ 0) := not_le_of_gt hx
      simp [hx, hnot]
  have hsort_le : sLe.sort (· ≤ ·) = sNeg.sort (· ≤ ·) ++ sZero.sort (· ≤ ·) := by
    rw [hsLe_split]
    exact Multiset.sort_add (· ≤ ·) fun a ha b hb ↦ by
      simp only [sNeg, sZero, Multiset.mem_filter] at ha hb
      exact ha.2.le.trans_eq hb.2.symm
  have hsort_all : evals.sort (· ≤ ·) =
      (sNeg.sort (· ≤ ·) ++ sZero.sort (· ≤ ·)) ++ sPos.sort (· ≤ ·) := by
    rw [← hsort_le, hevals_split]
    exact Multiset.sort_add (· ≤ ·) fun a ha b hb ↦ by
      simp only [sLe, sPos, Multiset.mem_filter] at ha hb
      exact ha.2.trans hb.2.le
  have hlen_le : k ≤ (sNeg.sort (· ≤ ·) ++ sZero.sort (· ≤ ·)).length := by
    simpa [← hsort_le, Multiset.length_sort] using hle
  have hlen_neg : (sNeg.sort (· ≤ ·)).length ≤ k := by
    simpa [Multiset.length_sort] using hneg
  rw [hsort_all, List.take_append_of_le_length hlen_le, List.take_append,
    List.take_of_length_le hlen_neg, List.sum_append]
  have hzero_sum : ((sZero.sort (· ≤ ·)).take (k - (sNeg.sort (· ≤ ·)).length)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    have hmem : x ∈ sZero.sort (· ≤ ·) := List.mem_of_mem_take hx
    rw [Multiset.mem_sort] at hmem
    exact (Multiset.mem_filter.mp hmem).2
  have hneg_sum : (sNeg.sort (· ≤ ·)).sum = sNeg.sum := by
    rw [← Multiset.sum_coe, Multiset.sort_eq]
  rw [hneg_sum, hzero_sum, add_zero]

/-- If `evals` has exactly `k` strictly negative eigenvalues, then the ground state energy at
`2 * k` equals twice the sum of the negative eigenvalues. -/
theorem groundStateEnergy_two_mul_of_card_neg (evals : Multiset ℝ) {k : ℕ}
    (hcard : (evals.filter (· < 0)).card = k) :
    groundStateEnergy evals (2 * k) = 2 * (evals.filter (· < 0)).sum := by
  classical
  refine groundStateEnergy_eq_two_mul_sum_neg evals k hcard.le ?_
  rw [← hcard]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_of_lt h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

end GroundStateEnergy

/-! ### 3. Free, Transitive Actions by Graph Automorphisms (`f.t.a.`) -/

section FTAAction

/-- A group action of `G` on the vertices `V` of a simple graph `X` is **free, transitive by
graph automorphisms** (`f.t.a.`) if it is pretransitive, free, and preserves/reflects adjacency. -/
class IsFTAAction (G : Type*) [Group G] {V : Type*} (X : SimpleGraph V) [MulAction G V] :
    Prop where
  /-- The action of `G` on `V` is pretransitive. -/
  isPretransitive : MulAction.IsPretransitive G V
  /-- Only `1 : G` fixes any vertex of `V`. -/
  isFree : ∀ (g : G) (v : V), g • v = v → g = 1
  /-- Every group element acts by a graph automorphism of `X`. -/
  map_adj_iff : ∀ (g : G) (u v : V), X.Adj (g • u) (g • v) ↔ X.Adj u v

/-- If `G` has an `f.t.a.` action on both `X₁` and `X₂`, it also has an `f.t.a.` action on their
edge-union graph `X₁ ⊔ X₂`. -/
theorem IsFTAAction.sup {G : Type*} [Group G] {V : Type*} {X₁ X₂ : SimpleGraph V} [MulAction G V]
    (h₁ : IsFTAAction G X₁) (h₂ : IsFTAAction G X₂) : IsFTAAction G (X₁ ⊔ X₂) where
  isPretransitive := h₁.isPretransitive
  isFree := h₁.isFree
  map_adj_iff g u v := by simp only [sup_adj, h₁.map_adj_iff, h₂.map_adj_iff]

/-- The automorphism group `X ≃g X` of a simple graph `X` under composition. -/
instance instGroupSimpleGraphIso {V : Type*} (X : SimpleGraph V) : Group (X ≃g X) where
  mul f g := g.trans f
  one := RelIso.refl X.Adj
  inv f := f.symm
  mul_assoc f g h := RelIso.ext fun _ ↦ rfl
  one_mul f := RelIso.ext fun _ ↦ rfl
  mul_one f := RelIso.ext fun _ ↦ rfl
  inv_mul_cancel f := RelIso.ext fun x ↦ f.symm_apply_apply x

namespace IsFTAAction

variable (G : Type*) {V : Type*} (X : SimpleGraph V) [Group G] [MulAction G V] [IsFTAAction G X]

/-- Choosing a basepoint `v₀ : V` for an `f.t.a.` action induces a bijection `G ≃ V` sending
`g ↦ g • v₀`. -/
noncomputable def basepointEquiv (v₀ : V) : G ≃ V :=
  Equiv.ofBijective (fun g : G ↦ g • v₀)
    ⟨fun g₁ g₂ h ↦ by
      dsimp only at h
      have hfix : (g₂⁻¹ * g₁) • v₀ = v₀ := by
        rw [mul_smul, h, inv_smul_smul]
      exact (inv_mul_eq_one.mp (IsFTAAction.isFree (X := X) (g₂⁻¹ * g₁) v₀ hfix)).symm,
     fun v ↦ (IsFTAAction.isPretransitive (G := G) (X := X)).exists_smul_eq v₀ v⟩

@[simp]
theorem basepointEquiv_apply (v₀ : V) (g : G) :
    basepointEquiv G X v₀ g = g • v₀ := by
  rfl

@[simp]
theorem basepointEquiv_symm_apply_smul (v₀ v : V) :
    (basepointEquiv G X v₀).symm v • v₀ = v :=
  (basepointEquiv G X v₀).apply_symm_apply v

@[simp]
theorem basepointEquiv_symm_smul_basepoint (v₀ : V) (g : G) :
    (basepointEquiv G X v₀).symm (g • v₀) = g :=
  (basepointEquiv G X v₀).symm_apply_apply g

/-- The inverse of `basepointEquiv` is left `G`-equivariant: translating `v` by `g` multiplies its
group coordinate on the left by `g`. -/
theorem basepointEquiv_symm_smul (v₀ : V) (g : G) (v : V) :
    (basepointEquiv G X v₀).symm (g • v) = g * (basepointEquiv G X v₀).symm v := by
  apply (basepointEquiv G X v₀).injective
  simp [mul_smul]

@[simp]
theorem basepointEquiv_symm_self (v₀ : V) :
    (basepointEquiv G X v₀).symm v₀ = 1 := by
  apply (basepointEquiv G X v₀).injective
  simp

/-- The group homomorphism `G →* (X ≃g X)` sending each group element to the induced graph
automorphism of `X`. -/
def toAutHom : G →* (X ≃g X) where
  toFun g :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' := fun {u v} ↦ IsFTAAction.map_adj_iff (X := X) g u v }
  map_one' := RelIso.ext fun v ↦ one_smul G v
  map_mul' g₁ g₂ := RelIso.ext fun v ↦ mul_smul g₁ g₂ v

@[simp]
theorem toAutHom_apply (g : G) (v : V) : toAutHom G X g v = g • v := by
  rfl

@[simp]
theorem toAutHom_symm_apply (g : G) (v : V) : (toAutHom G X g).symm v = g⁻¹ • v := by
  rfl

end IsFTAAction

/-- The generating set `{h : G | X.Adj v₀ (h • v₀)}` associated to a basepoint `v₀ : V` for a
`G`-action on `X`. -/
def ftaGenSet (G : Type*) {V : Type*} (X : SimpleGraph V) [Group G] [MulAction G V] (v₀ : V) :
    Set G :=
  {h : G | X.Adj v₀ (h • v₀)}

/-- Membership characterization for `ftaGenSet`. -/
@[simp]
theorem mem_ftaGenSet_iff {G V : Type*} {X : SimpleGraph V} [Group G] [MulAction G V]
    {v₀ : V} {h : G} :
    h ∈ ftaGenSet G X v₀ ↔ X.Adj v₀ (h • v₀) := by
  rfl

/-- Computable membership decidability for `ftaGenSet` from decidable adjacency of `X`. -/
instance instDecidablePredMemFtaGenSet (G : Type*) {V : Type*} (X : SimpleGraph V)
    [Group G] [MulAction G V] [DecidableRel X.Adj] (v₀ : V) :
    DecidablePred (· ∈ ftaGenSet G X v₀) :=
  fun h ↦ inferInstanceAs (Decidable (X.Adj v₀ (h • v₀)))

/-- The identity element `1 : G` does not lie in `ftaGenSet G X v₀` because `X` is loopless. -/
theorem one_notMem_ftaGenSet {G V : Type*} (X : SimpleGraph V) [Group G] [MulAction G V]
    (v₀ : V) :
    1 ∉ ftaGenSet G X v₀ := by
  simp

/-- For an `f.t.a.` action, the generating set `ftaGenSet G X v₀` is symmetric under group
inversion. -/
theorem inv_mem_ftaGenSet_iff {G V : Type*} (X : SimpleGraph V) [Group G] [MulAction G V]
    [IsFTAAction G X] {v₀ : V} {h : G} :
    h⁻¹ ∈ ftaGenSet G X v₀ ↔ h ∈ ftaGenSet G X v₀ := by
  rw [mem_ftaGenSet_iff, mem_ftaGenSet_iff, ← IsFTAAction.map_adj_iff (X := X) h v₀ (h⁻¹ • v₀),
    smul_inv_smul, adj_comm]

/-- Any graph `X` admitting an `f.t.a.` action by `G` is isomorphic to the Cayley graph
`SimpleGraph.mulCayley (ftaGenSet G X v₀)`. -/
noncomputable def IsFTAAction.isoMulCayley (G : Type*) {V : Type*} (X : SimpleGraph V)
    [Group G] [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    X ≃g SimpleGraph.mulCayley (ftaGenSet G X v₀) where
  toEquiv := (IsFTAAction.basepointEquiv G X v₀).symm
  map_rel_iff' {u v} := by
    rw [SimpleGraph.mulCayley_adj]
    set g := (IsFTAAction.basepointEquiv G X v₀).symm u
    set h := (IsFTAAction.basepointEquiv G X v₀).symm v
    have hu : g • v₀ = u := IsFTAAction.basepointEquiv_symm_apply_smul G X v₀ u
    have hv : h • v₀ = v := IsFTAAction.basepointEquiv_symm_apply_smul G X v₀ v
    have hgh1 : g⁻¹ * h ∈ ftaGenSet G X v₀ ↔ X.Adj u v := by
      rw [mem_ftaGenSet_iff, ← IsFTAAction.map_adj_iff (X := X) g v₀ ((g⁻¹ * h) • v₀),
        ← mul_smul, mul_inv_cancel_left, hu, hv]
    have hgh2 : h⁻¹ * g ∈ ftaGenSet G X v₀ ↔ X.Adj u v := by
      rw [mem_ftaGenSet_iff, ← IsFTAAction.map_adj_iff (X := X) h v₀ ((h⁻¹ * g) • v₀),
        ← mul_smul, mul_inv_cancel_left, hu, hv, adj_comm]
    constructor
    · rintro ⟨_, hmem | hmem⟩
      · exact hgh1.mp hmem
      · exact hgh2.mp hmem
    · intro huv
      refine ⟨fun heq ↦ huv.ne ?_, Or.inl (hgh1.mpr huv)⟩
      rw [← hu, ← hv, heq]

@[simp]
theorem IsFTAAction.isoMulCayley_apply (G : Type*) {V : Type*} (X : SimpleGraph V)
    [Group G] [MulAction G V] [IsFTAAction G X] (v₀ v : V) :
    IsFTAAction.isoMulCayley G X v₀ v = (IsFTAAction.basepointEquiv G X v₀).symm v := by
  rfl

@[simp]
theorem IsFTAAction.isoMulCayley_symm_apply (G : Type*) {V : Type*} (X : SimpleGraph V)
    [Group G] [MulAction G V] [IsFTAAction G X] (v₀ : V) (g : G) :
    (IsFTAAction.isoMulCayley G X v₀).symm g = g • v₀ := by
  rfl

/-- Left multiplication of `G` on itself is an `f.t.a.` action on any Cayley graph
`SimpleGraph.mulCayley S`. -/
instance instIsFTAActionMulCayley (G : Type*) [Group G] (S : Set G) :
    IsFTAAction G (SimpleGraph.mulCayley S) where
  isPretransitive := ⟨fun x y ↦ ⟨y * x⁻¹, by simp⟩⟩
  isFree g v hv := mul_eq_right.mp hv
  map_adj_iff g u v := by simp [smul_eq_mul]

/-- Unconditional non-vacuity witness for `IsFTAAction` on a finite Cayley graph with `4` vertices
and nontrivial edges. -/
theorem exists_nondegenerate_isFTAAction :
    ∃ (G V : Type) (_ : Group G) (_ : Fintype G) (_ : Fintype V)
      (X : SimpleGraph V) (_ : MulAction G V),
      Nonempty (IsFTAAction G X) ∧ 2 < Fintype.card V ∧ ∃ u v : V, X.Adj u v := by
  refine ⟨Multiplicative (ZMod 4), Multiplicative (ZMod 4), inferInstance, inferInstance,
    inferInstance, SimpleGraph.mulCayley {Multiplicative.ofAdd (1 : ZMod 4),
      (Multiplicative.ofAdd (1 : ZMod 4))⁻¹}, inferInstance,
    ⟨instIsFTAActionMulCayley _ _⟩, by decide, 1, Multiplicative.ofAdd (1 : ZMod 4), ?_⟩
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨by decide, Or.inl (by simp)⟩

end FTAAction

end Papers.arxiv_2609_03292
