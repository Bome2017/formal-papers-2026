module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import Papers.arxiv_2601_02746.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Zero-Sum Subset Reformulation of the ACK Conjecture

This module formalizes Section 3 of Akansha–Sivakumar (`arXiv:2601.02746v1`), working inside
`namespace Papers.arxiv_2601_02746` under standard Lean axioms.

## Main declarations

- **Zero-sum and non-duplicate subsets (`def:zss`)**: `IsZeroSumSubset`, `IsNonDuplicateSubset`,
  `isZeroSumSubset_iff_charVec_dotProduct_eq_zero`, `isNonDuplicateSubset_iff_ne_neighborFinset`,
  `isNonDuplicateSubset_of_forall_card_ne_degree`.
- **Singular connected graphs (`lem:singulargraphzss`)**: `isZeroSumSubset_neighborFinset`,
  `exists_isZeroSumSubset_of_connected_of_adjNullity_pos`.
- **General ACK reformulation (`prop:ackequivgeneral`, `rem:ackequiv`, `cor:zssnqdegree`)**:
  `hasAckRowSpaceVec_iff_exists_nondup_orth_ker`,
  `hasAckRowSpaceVec_iff_exists_not_isParterVertex`,
  `hasAckRowSpaceVec_iff_exists_isZeroSumSubset_of_adjNullity_eq_one`,
  `hasAckRowSpaceVec_of_isZeroSumSubset_of_forall_card_ne_degree`.
- **Remark 3.2 graphs and erratum counterexamples (`fig:custom_graph_labeled_14`)**:
  `rem32MatrixGraph`, `rem32TikzGraph`, `rem32NullVec`, nullity-one and ACK proofs for both
  14-vertex graphs, and explicit counterexamples (`{0}` and `Finset.univ`) to the paper's claim
  that Remark 3.2 admits no zero-sum subset whose cardinality avoids every vertex degree.

## Source correspondence

Corresponds to `arxivsub.tex` (`secreform`, lines 244–391):
- Definition (`def:zss`, lines 247–255): `IsZeroSumSubset`, `IsNonDuplicateSubset`.
- Lemma 2 (`lem:singulargraphzss`, lines 257–263): `isZeroSumSubset_neighborFinset`,
  `exists_isZeroSumSubset_of_connected_of_adjNullity_pos`.
- Proposition 3.1 (`prop:ackequivgeneral`, lines 267–273 and line 200):
  `hasAckRowSpaceVec_iff_exists_nondup_orth_ker`,
  `hasAckRowSpaceVec_iff_exists_not_isParterVertex`.
- Remark 3.1 (`rem:ackequiv`, lines 275–278):
  `hasAckRowSpaceVec_iff_exists_isZeroSumSubset_of_adjNullity_eq_one`.
- Corollary 3.1 (`cor:zssnqdegree`, lines 280–289):
  `hasAckRowSpaceVec_of_isZeroSumSubset_of_forall_card_ne_degree`.
- Remark 3.2 (`fig:custom_graph_labeled_14`, lines 291–391): `rem32MatrixGraph`, `rem32TikzGraph`,
  `rem32NullVec`, and associated theorems.

## Formalization Notes

1. In Remark 3.2, the explicit edge list `E(H)` and matrix `A_G` omit edge `{1, 5}` (giving
   degrees `12` and `3` at vertices `1` and `5`), whereas Figure 3 draws `{1, 5}` (matching its
   caption degree sequence `{2,2,2,2,4,4,4,4,4,4,4,5,6,13}`). Both graphs are formalized.
2. Remark 3.2 claims `G` satisfies ACK without admitting a zero-sum subset of size different
   from any vertex degree, citing `{v₇, v₁₀, v₁₁, v₁₃}` of size `4`. In fact, both `{v₁}` (size
   `1`) and `V` (size `14`) are nonempty zero-sum subsets relative to every nonzero kernel vector,
   with cardinalities outside the degree set of either graph.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Zero-Sum Subsets and Non-Duplicate Subsets (`def:zss`) -/

/-- A finite vertex subset `S` is a **zero-sum subset** relative to `x : V → ℝ` if `S` is
nonempty and the entries of `x` sum to `0` over `S`. -/
def IsZeroSumSubset {V : Type*} (x : V → ℝ) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∑ v ∈ S, x v = 0

/-- Definitional expansion of `IsZeroSumSubset`. -/
theorem isZeroSumSubset_def {V : Type*} (x : V → ℝ) (S : Finset V) :
    IsZeroSumSubset x S = (S.Nonempty ∧ ∑ v ∈ S, x v = 0) := by rfl

/-- Characterization of `IsZeroSumSubset`. -/
@[simp]
theorem isZeroSumSubset_iff {V : Type*} (x : V → ℝ) (S : Finset V) :
    IsZeroSumSubset x S ↔ S.Nonempty ∧ ∑ v ∈ S, x v = 0 := by rfl

/-- Characterization of `IsZeroSumSubset` via the characteristic vector dot product. -/
theorem isZeroSumSubset_iff_charVec_dotProduct_eq_zero {V : Type*} [Fintype V]
    (x : V → ℝ) (S : Finset V) :
    IsZeroSumSubset x S ↔ S.Nonempty ∧ charVec S ⬝ᵥ x = 0 := by
  rw [isZeroSumSubset_iff, charVec_dotProduct]

/-- Characterization of `IsZeroSumSubset` via non-vanishing and orthogonality of `charVec S`. -/
theorem isZeroSumSubset_iff_charVec_ne_zero_and_dotProduct {V : Type*} [Fintype V]
    (x : V → ℝ) (S : Finset V) :
    IsZeroSumSubset x S ↔ charVec S ≠ 0 ∧ charVec S ⬝ᵥ x = 0 := by
  rw [isZeroSumSubset_iff_charVec_dotProduct_eq_zero, charVec_ne_zero_iff]

/-- A finite vertex subset `S` is **non-duplicate** for `G` if `charVec S` does not coincide
with any row of `G.adjMatrix ℝ`. -/
def IsNonDuplicateSubset {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u : V, charVec S ≠ ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) u

/-- Definitional expansion of `IsNonDuplicateSubset`. -/
theorem isNonDuplicateSubset_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsNonDuplicateSubset G S =
      (∀ u : V, charVec S ≠ ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) u) := by rfl

private lemma classical_adjMatrix_eq' {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjMatrix ℝ V G d₁ _ _ = @SimpleGraph.adjMatrix ℝ V G d₂ _ _ := by congr

/-- Characterization of `IsNonDuplicateSubset` for any decidable adjacency relation. -/
@[simp]
theorem isNonDuplicateSubset_iff {V : Type*} (G : SimpleGraph V) [inst : DecidableRel G.Adj]
    (S : Finset V) :
    IsNonDuplicateSubset G S ↔ ∀ u : V, charVec S ≠ G.adjMatrix ℝ u := by
  rw [isNonDuplicateSubset_def, classical_adjMatrix_eq' G _ inst]

/-- On a finite graph, `S` is non-duplicate iff `S` differs from every neighborhood finset. -/
theorem isNonDuplicateSubset_iff_ne_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    IsNonDuplicateSubset G S ↔ ∀ u : V, S ≠ G.neighborFinset u := by
  rw [isNonDuplicateSubset_iff]
  exact forall_congr' fun u ↦ by rw [ne_eq, ne_eq, charVec_eq_adjMatrix_row_iff]

/-- If `S.card` avoids every vertex degree of `G`, then `S` is non-duplicate for `G`. -/
theorem isNonDuplicateSubset_of_forall_card_ne_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hcard : ∀ v : V, S.card ≠ G.degree v) :
    IsNonDuplicateSubset G S := by
  rw [isNonDuplicateSubset_iff_ne_neighborFinset]
  intro u hu
  apply hcard u
  rw [hu, card_neighborFinset_eq_degree]

/-! ### 2. Lemma 2: Connected Singular Graphs Admit Zero-Sum Subsets (`lem:singulargraphzss`) -/

/-- For any kernel vector `x` of a nontrivial connected finite graph `G`, the neighborhood finset
`G.neighborFinset v₀` of any vertex `v₀` is a zero-sum subset relative to `x`. -/
theorem isZeroSumSubset_neighborFinset {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = 0) (v₀ : V) :
    IsZeroSumSubset x (G.neighborFinset v₀) := by
  refine ⟨?_, by simpa [adjMatrix_mulVec_apply] using congrFun hx v₀⟩
  obtain ⟨w, hvw⟩ := hconn.preconnected.exists_adj_of_nontrivial v₀
  exact ⟨w, (mem_neighborFinset G v₀ w).mpr hvw⟩

/-- **Lemma 2 (`lem:singulargraphzss`)**: every nontrivial, connected, singular finite simple
graph has a nonzero kernel vector and a nonempty zero-sum subset relative to it. -/
theorem exists_isZeroSumSubset_of_connected_of_adjNullity_pos {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hsing : 0 < G.adjNullity) :
    ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = 0 ∧ ∃ S : Finset V, IsZeroSumSubset x S := by
  obtain ⟨x, hx_ne, hx_ker⟩ := (adjNullity_pos_iff_exists_mulVec_eq_zero G).mp hsing
  obtain ⟨v₀⟩ := hconn.nonempty
  exact ⟨x, hx_ne, hx_ker, G.neighborFinset v₀, isZeroSumSubset_neighborFinset hconn hx_ker v₀⟩

/-! ### 3. Proposition 3.1, Remark 3.1, and Corollary 3.1 -/

/-- Row-space version of Proposition 3.1: `G` has an ACK row-space vector iff there exists a
nonempty non-duplicate subset `S` with `charVec S ∈ G.adjRowSpace`. -/
theorem hasAckRowSpaceVec_iff_exists_nondup_mem_adjRowSpace {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.HasAckRowSpaceVec ↔
      ∃ S : Finset V, S.Nonempty ∧ IsNonDuplicateSubset G S ∧ charVec S ∈ G.adjRowSpace := by
  classical
  let _ := Fintype.ofFinite V
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  constructor
  · rintro ⟨w, hw_ne, hw01, hw_mem, hw_not_row⟩
    let S : Finset V := Finset.univ.filter (fun v ↦ w v = 1)
    have hchar : charVec S = w := by
      ext v
      simp only [charVec_apply, Finset.mem_filter, Finset.mem_univ, true_and, S]
      rcases hw01 v with h | h <;> simp [h]
    refine ⟨S, by rw [← charVec_ne_zero_iff, hchar]; exact hw_ne, ?_, by rwa [hchar]⟩
    rw [isNonDuplicateSubset_iff]
    exact fun u hu ↦ hw_not_row ⟨u, (hchar.symm.trans hu).symm⟩
  · rintro ⟨S, hS_ne, hS_nondup, hS_mem⟩
    rw [isNonDuplicateSubset_iff] at hS_nondup
    refine ⟨charVec S, (charVec_ne_zero_iff S).mpr hS_ne, charVec_zero_or_one S, hS_mem, ?_⟩
    rintro ⟨u, hu⟩
    exact hS_nondup u hu.symm

/-- **Proposition 3.1 (`prop:ackequivgeneral`)**: a finite graph `G` satisfies the ACK property iff
there exists a nonempty, non-duplicate subset `S ⊆ V` whose characteristic vector `charVec S` lies
in `N(A_G)⊥`. -/
theorem hasAckRowSpaceVec_iff_exists_nondup_orth_ker {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasAckRowSpaceVec ↔
      ∃ S : Finset V, S.Nonempty ∧ IsNonDuplicateSubset G S ∧
        ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec S ⬝ᵥ x = 0 := by
  rw [hasAckRowSpaceVec_iff_exists_nondup_mem_adjRowSpace]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact G.mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero (charVec S)

/-- Parter-vertex form of Proposition 3.1: a finite graph `G` satisfies the ACK property iff there
exists a nonempty, non-duplicate subset `S` whose adjoined vertex is not a Parter vertex of
`addVertex G S`. -/
theorem hasAckRowSpaceVec_iff_exists_not_isParterVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.HasAckRowSpaceVec ↔
      ∃ S : Finset V, S.Nonempty ∧ IsNonDuplicateSubset G S ∧ ¬ IsParterVertex G S := by
  rw [hasAckRowSpaceVec_iff_exists_nondup_mem_adjRowSpace]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact (not_isParterVertex_iff_mem_adjRowSpace G S).symm

/-- Subtraction form of the Parter-vertex equivalence for singular finite graphs. -/
theorem hasAckRowSpaceVec_iff_exists_adjNullity_ne_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hsing : 0 < G.adjNullity) :
    G.HasAckRowSpaceVec ↔
      ∃ S : Finset V, S.Nonempty ∧ IsNonDuplicateSubset G S ∧
        (addVertex G S).adjNullity ≠ G.adjNullity - 1 := by
  rw [hasAckRowSpaceVec_iff_exists_not_isParterVertex]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isParterVertex_iff_eq_sub_one G S hsing]

/-- Global reformulation of `AkbariCameronKhosrovshahiConjecture` via Proposition 3.1. -/
theorem akbariCameronKhosrovshahiConjecture_iff_exists_nondup_orth_ker :
    AkbariCameronKhosrovshahiConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.Nonempty →
        ∃ S : Finset (Fin n), S.Nonempty ∧ IsNonDuplicateSubset G S ∧
          ∀ x : Fin n → ℝ,
            ((by classical exact G.adjMatrix ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = 0 →
              charVec S ⬝ᵥ x = 0 := by
  classical
  rw [akbariCameronKhosrovshahiConjecture_iff]
  exact forall_congr' fun n ↦ forall_congr' fun G ↦
    imp_congr_right fun _ ↦ hasAckRowSpaceVec_iff_exists_nondup_orth_ker G

/-- In a graph of nullity one, every kernel vector is a scalar multiple of any fixed nonzero
kernel vector `x`. -/
theorem exists_smul_eq_of_adjNullity_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnull : G.adjNullity = 1) {x : V → ℝ}
    (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0) :
    ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 → ∃ c : ℝ, y = c • x := by
  intro y hy_ker
  have hx_mem : (⟨x, hx_ker⟩ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≠ 0 :=
    fun h0 ↦ hx_ne (congrArg Subtype.val h0)
  rw [adjNullity_eq_finrank_ker] at hnull
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x, hx_ker⟩ hx_mem).mp hnull ⟨y, hy_ker⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- In a graph of nullity one, membership in `G.adjRowSpace` reduces to orthogonality to a
single nonzero kernel vector `x`. -/
theorem mem_adjRowSpace_iff_dotProduct_eq_zero_of_adjNullity_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnull : G.adjNullity = 1)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0) (w : V → ℝ) :
    w ∈ G.adjRowSpace ↔ w ⬝ᵥ x = 0 := by
  rw [G.mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero]
  refine ⟨fun hw ↦ hw x hx_ker, fun hwx y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_adjNullity_eq_one hnull hx_ne hx_ker y hy
  rw [dotProduct_smul, smul_eq_mul, hwx, mul_zero]

/-- **Remark 3.1 (`rem:ackequiv`)**: for a graph of nullity one with nonzero kernel vector `x`,
`G` satisfies the ACK property iff there exists a non-duplicate zero-sum subset relative to `x`. -/
theorem hasAckRowSpaceVec_iff_exists_isZeroSumSubset_of_adjNullity_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnull : G.adjNullity = 1)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0) :
    G.HasAckRowSpaceVec ↔
      ∃ S : Finset V, IsZeroSumSubset x S ∧ IsNonDuplicateSubset G S := by
  rw [hasAckRowSpaceVec_iff_exists_nondup_mem_adjRowSpace]
  refine exists_congr fun S ↦ ?_
  rw [mem_adjRowSpace_iff_dotProduct_eq_zero_of_adjNullity_eq_one hnull hx_ne hx_ker,
    isZeroSumSubset_iff_charVec_dotProduct_eq_zero]
  tauto

/-- **Remark 3.1 (existential form)**: a graph of nullity one satisfies ACK iff there exist a
nonzero kernel vector `x` and a non-duplicate zero-sum subset relative to `x`. -/
theorem hasAckRowSpaceVec_iff_exists_ker_isZeroSumSubset_of_adjNullity_eq_one {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hnull : G.adjNullity = 1) :
    G.HasAckRowSpaceVec ↔
      ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = 0 ∧
        ∃ S : Finset V, IsZeroSumSubset x S ∧ IsNonDuplicateSubset G S := by
  have hpos : 0 < G.adjNullity := by omega
  obtain ⟨x₀, hx₀_ne, hx₀_ker⟩ := (adjNullity_pos_iff_exists_mulVec_eq_zero G).mp hpos
  refine ⟨fun h ↦ ⟨x₀, hx₀_ne, hx₀_ker, ?_⟩, ?_⟩
  · exact (hasAckRowSpaceVec_iff_exists_isZeroSumSubset_of_adjNullity_eq_one
      hnull hx₀_ne hx₀_ker).mp h
  · rintro ⟨x, hx_ne, hx_ker, S, hS⟩
    exact (hasAckRowSpaceVec_iff_exists_isZeroSumSubset_of_adjNullity_eq_one
      hnull hx_ne hx_ker).mpr ⟨S, hS⟩

/-- **Corollary 3.1 (`cor:zssnqdegree`)**: if `G` has nullity one and admits a zero-sum subset
`S` whose cardinality is distinct from every vertex degree of `G`, then `G` satisfies ACK. -/
theorem hasAckRowSpaceVec_of_isZeroSumSubset_of_forall_card_ne_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnull : G.adjNullity = 1)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0)
    {S : Finset V} (hS : IsZeroSumSubset x S) (hcard : ∀ v : V, S.card ≠ G.degree v) :
    G.HasAckRowSpaceVec :=
  (hasAckRowSpaceVec_iff_exists_isZeroSumSubset_of_adjNullity_eq_one hnull hx_ne hx_ker).mpr
    ⟨S, hS, isNonDuplicateSubset_of_forall_card_ne_degree G hcard⟩

/-! ### 4. Remark 3.2: 14-Vertex Matrix and TikZ Graphs (`fig:custom_graph_labeled_14`) -/

/-- Edge finset `E(H)` of the 14-vertex graph in Remark 3.2 (0-indexed: vertex `k` is `k - 1`),
omitting `{0, 4}` (`{1, 5}`). -/
@[expose] def rem32MatrixEdges : Finset (Sym2 (Fin 14)) :=
  { s(0, 1), s(0, 2), s(0, 3), s(0, 5), s(0, 6), s(0, 7), s(0, 8), s(0, 9),
    s(0, 10), s(0, 11), s(0, 12), s(0, 13), s(1, 2), s(1, 9), s(1, 10),
    s(2, 3), s(2, 4), s(3, 4), s(3, 11), s(4, 5), s(5, 6), s(5, 7), s(5, 12),
    s(6, 7), s(6, 8), s(7, 8), s(7, 9), s(7, 13), s(8, 9) }

/-- The 14-vertex graph defined by the explicit edge list `E(H)` and matrix `A_G` of Remark 3.2. -/
@[expose] def rem32MatrixGraph : SimpleGraph (Fin 14) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ rem32MatrixEdges
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Characterization of adjacency in `rem32MatrixGraph`. -/
@[simp]
theorem rem32MatrixGraph_adj_iff (u v : Fin 14) :
    rem32MatrixGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ∈ rem32MatrixEdges := Iff.rfl

/-- Decidable adjacency for `rem32MatrixGraph`. -/
instance instDecidableRelRem32MatrixGraphAdj : DecidableRel rem32MatrixGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ s(u, v) ∈ rem32MatrixEdges)
    (rem32MatrixGraph_adj_iff u v).symm

/-- `rem32MatrixGraph` coincides with `SimpleGraph.fromEdgeSet (rem32MatrixEdges : Set _)`. -/
theorem rem32MatrixGraph_eq_fromEdgeSet :
    rem32MatrixGraph = SimpleGraph.fromEdgeSet (rem32MatrixEdges : Set (Sym2 (Fin 14))) := by
  ext u v; simp [rem32MatrixGraph_adj_iff, fromEdgeSet_adj, and_comm]

/-- Edge finset of Figure 3 (`fig:custom_graph_labeled_14`), matching the TikZ drawing (dominating
vertex `0`, 9-cycle `1..9`, four outer edges, and four chords). -/
@[expose] def rem32TikzEdges : Finset (Sym2 (Fin 14)) :=
  insert s(0, 4) rem32MatrixEdges

/-- The 14-vertex TikZ graph of Figure 3 (`fig:custom_graph_labeled_14`). -/
@[expose] def rem32TikzGraph : SimpleGraph (Fin 14) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ rem32TikzEdges
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Characterization of adjacency in `rem32TikzGraph`. -/
@[simp]
theorem rem32TikzGraph_adj_iff (u v : Fin 14) :
    rem32TikzGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ∈ rem32TikzEdges := Iff.rfl

/-- Decidable adjacency for `rem32TikzGraph`. -/
instance instDecidableRelRem32TikzGraphAdj : DecidableRel rem32TikzGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ s(u, v) ∈ rem32TikzEdges)
    (rem32TikzGraph_adj_iff u v).symm

/-- `rem32TikzGraph` coincides with `SimpleGraph.fromEdgeSet (rem32TikzEdges : Set _)`. -/
theorem rem32TikzGraph_eq_fromEdgeSet :
    rem32TikzGraph = SimpleGraph.fromEdgeSet (rem32TikzEdges : Set (Sym2 (Fin 14))) := by
  ext u v; simp [rem32TikzGraph_adj_iff, fromEdgeSet_adj, and_comm]

/-- Explicit `14 × 14` integer adjacency matrix printed in Remark 3.2. -/
@[expose] def rem32PaperAdjNat : Matrix (Fin 14) (Fin 14) ℕ :=
  ![![0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0],
    ![1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]

/-- Explicit `14 × 14` real adjacency matrix printed in Remark 3.2. -/
def rem32PaperAdjMatrix : Matrix (Fin 14) (Fin 14) ℝ := rem32PaperAdjNat.map Nat.cast

/-- `rem32TikzGraph` has edge `{0, 4}`, whereas `rem32MatrixGraph` does not. -/
theorem rem32TikzGraph_adj_zero_four_and_not_matrix :
    rem32TikzGraph.Adj 0 4 ∧ ¬ rem32MatrixGraph.Adj 0 4 := by decide

/-- The TikZ graph `rem32TikzGraph` has dominating vertex `0`, 9-cycle `1..9`, four outer
pendant-like `w`-edges, and four chords matching Figure 3. -/
theorem rem32TikzGraph_edges_match_tikz :
    (∀ v : Fin 14, v ≠ 0 → rem32TikzGraph.Adj 0 v) ∧
      (rem32TikzGraph.Adj 1 2 ∧ rem32TikzGraph.Adj 2 3 ∧ rem32TikzGraph.Adj 3 4 ∧
        rem32TikzGraph.Adj 4 5 ∧ rem32TikzGraph.Adj 5 6 ∧ rem32TikzGraph.Adj 6 7 ∧
        rem32TikzGraph.Adj 7 8 ∧ rem32TikzGraph.Adj 8 9 ∧ rem32TikzGraph.Adj 9 1) ∧
      (rem32TikzGraph.Adj 1 10 ∧ rem32TikzGraph.Adj 3 11 ∧
        rem32TikzGraph.Adj 5 12 ∧ rem32TikzGraph.Adj 7 13) ∧
      (rem32TikzGraph.Adj 2 4 ∧ rem32TikzGraph.Adj 5 7 ∧
        rem32TikzGraph.Adj 6 8 ∧ rem32TikzGraph.Adj 7 9) := by decide

/-- Exact degree list of `rem32MatrixGraph`: `[12, 4, 4, 4, 3, 5, 4, 6, 4, 4, 2, 2, 2, 2]`. -/
theorem rem32MatrixGraph_degree_eq (v : Fin 14) :
    rem32MatrixGraph.degree v = ![12, 4, 4, 4, 3, 5, 4, 6, 4, 4, 2, 2, 2, 2] v := by
  revert v; decide

/-- Exact degree list of `rem32TikzGraph`: `[13, 4, 4, 4, 4, 5, 4, 6, 4, 4, 2, 2, 2, 2]`,
matching Figure 3's caption degree sequence `{2,2,2,2, 4,4,4,4,4,4,4, 5,6, 13}`. -/
theorem rem32TikzGraph_degree_eq (v : Fin 14) :
    rem32TikzGraph.degree v = ![13, 4, 4, 4, 4, 5, 4, 6, 4, 4, 2, 2, 2, 2] v := by
  revert v; decide

/-- The kernel vector `x = (0,0,0,0,0,0,1,0,0,-1,1,0,-1,0)ᵀ` from Remark 3.2. -/
def rem32NullVec : Fin 14 → ℝ := ![0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, -1, 0]

/-- Definitional expansion of `rem32NullVec`. -/
theorem rem32NullVec_def :
    rem32NullVec = ![0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, -1, 0] := by rfl

/-- `rem32NullVec` is nonzero. -/
theorem rem32NullVec_ne_zero : rem32NullVec ≠ 0 := by
  intro h0; have h6 := congrFun h0 6; norm_num [rem32NullVec] at h6

/-- `rem32NullVec` is orthogonal to the all-ones vector (`⟨x, e⟩ = 0`). -/
theorem rem32NullVec_sum_eq_zero : ∑ v : Fin 14, rem32NullVec v = 0 := by
  simp [Fin.sum_univ_succ, rem32NullVec]

private def rem32Nbrs (includeZeroFour : Bool) : Fin 14 → Finset (Fin 14) :=
  ![if includeZeroFour then {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
      else {1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13},
    {0, 2, 9, 10}, {0, 1, 3, 4}, {0, 2, 4, 11},
    if includeZeroFour then {0, 2, 3, 5} else {2, 3, 5},
    {0, 4, 6, 7, 12}, {0, 5, 7, 8}, {0, 5, 6, 8, 9, 13}, {0, 6, 7, 9},
    {0, 1, 7, 8}, {0, 1}, {0, 3}, {0, 5}, {0, 7}]

private lemma rem32MatrixGraph_neighborFinset_all (v : Fin 14) :
    rem32MatrixGraph.neighborFinset v = rem32Nbrs false v := by revert v; decide

private lemma rem32TikzGraph_neighborFinset_all (v : Fin 14) :
    rem32TikzGraph.neighborFinset v = rem32Nbrs true v := by revert v; decide

/-- `rem32MatrixGraph.adjMatrix ℝ` equals the printed matrix `rem32PaperAdjMatrix`. -/
theorem rem32MatrixGraph_adjMatrix_eq :
    rem32MatrixGraph.adjMatrix ℝ = rem32PaperAdjMatrix := by
  have h14 : ∀ a b : Fin 14, rem32MatrixGraph.Adj a b ↔ rem32PaperAdjNat a b = 1 := by
    intro a b
    rw [← mem_neighborFinset, rem32MatrixGraph_neighborFinset_all a]
    fin_cases a <;> fin_cases b <;> decide
  have h01 : ∀ a b : Fin 14, rem32PaperAdjNat a b = 0 ∨ rem32PaperAdjNat a b = 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  ext i j
  rw [adjMatrix_apply, rem32PaperAdjMatrix, Matrix.map_apply]
  split_ifs with hadj
  · rw [(h14 i j).mp hadj, Nat.cast_one]
  · rw [(h01 i j).resolve_right (fun h1 ↦ hadj ((h14 i j).mpr h1)), Nat.cast_zero]

private lemma rem32_ker_of_nbrs {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (b : Bool) (hn : ∀ v : Fin 14, G.neighborFinset v = rem32Nbrs b v) (y : Fin 14 → ℝ) :
    G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • rem32NullVec := by
  constructor
  · intro hy
    have row : ∀ k : Fin 14, ∑ w ∈ rem32Nbrs b k, y w = 0 := fun k ↦ by
      simpa [adjMatrix_mulVec_apply, hn k] using congrFun hy k
    have r0 := row 0; have r1 := row 1; have r2 := row 2; have r3 := row 3
    have r4 := row 4; have r5 := row 5; have r6 := row 6; have r7 := row 7
    have r8 := row 8; have r9 := row 9; have r10 := row 10; have r11 := row 11
    have r12 := row 12; have r13 := row 13
    cases b <;>
    · simp only [rem32Nbrs, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq, or_self,
        not_false_eq_true] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
      refine ⟨y 6, ?_⟩; ext i; fin_cases i <;> simp [rem32NullVec] <;> linarith
  · rintro ⟨c, rfl⟩
    ext i; rw [adjMatrix_mulVec_apply, Pi.zero_apply, hn i]
    cases b <;> fin_cases i <;> simp [rem32Nbrs, rem32NullVec]

/-- The real adjacency kernel of `rem32MatrixGraph` is spanned by `rem32NullVec`. -/
theorem rem32MatrixGraph_ker_iff (y : Fin 14 → ℝ) :
    rem32MatrixGraph.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • rem32NullVec :=
  rem32_ker_of_nbrs false rem32MatrixGraph_neighborFinset_all y

/-- The real adjacency kernel of `rem32TikzGraph` is spanned by `rem32NullVec`. -/
theorem rem32TikzGraph_ker_iff (y : Fin 14 → ℝ) :
    rem32TikzGraph.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • rem32NullVec :=
  rem32_ker_of_nbrs true rem32TikzGraph_neighborFinset_all y

/-- `rem32NullVec` lies in the kernel of `rem32MatrixGraph.adjMatrix ℝ`. -/
theorem rem32MatrixGraph_mulVec_nullVec :
    rem32MatrixGraph.adjMatrix ℝ *ᵥ rem32NullVec = 0 :=
  (rem32MatrixGraph_ker_iff rem32NullVec).mpr ⟨1, (one_smul ℝ rem32NullVec).symm⟩

/-- `rem32NullVec` lies in the kernel of `rem32TikzGraph.adjMatrix ℝ`. -/
theorem rem32TikzGraph_mulVec_nullVec :
    rem32TikzGraph.adjMatrix ℝ *ᵥ rem32NullVec = 0 :=
  (rem32TikzGraph_ker_iff rem32NullVec).mpr ⟨1, (one_smul ℝ rem32NullVec).symm⟩

private lemma rem32_row_dependency {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (h6 : ∀ j, G.Adj 6 j ↔ j ∈ ({0, 5, 7, 8} : Finset (Fin 14)))
    (h9 : ∀ j, G.Adj 9 j ↔ j ∈ ({0, 1, 7, 8} : Finset (Fin 14)))
    (h10 : ∀ j, G.Adj 10 j ↔ j ∈ ({0, 1} : Finset (Fin 14)))
    (h12 : ∀ j, G.Adj 12 j ↔ j ∈ ({0, 5} : Finset (Fin 14))) :
    G.adjMatrix ℝ 6 - G.adjMatrix ℝ 9 + G.adjMatrix ℝ 10 - G.adjMatrix ℝ 12 = 0 := by
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, adjMatrix_apply, h6, h9, h10, h12]
  fin_cases j <;> simp

/-- Row dependency `a⁷ - a¹⁰ + a¹¹ - a¹³ = 0` for `rem32MatrixGraph`. -/
theorem rem32MatrixGraph_row_dependency :
    rem32MatrixGraph.adjMatrix ℝ 6 - rem32MatrixGraph.adjMatrix ℝ 9 +
      rem32MatrixGraph.adjMatrix ℝ 10 - rem32MatrixGraph.adjMatrix ℝ 12 = 0 :=
  rem32_row_dependency (by decide) (by decide) (by decide) (by decide)

/-- Row dependency `a⁷ - a¹⁰ + a¹¹ - a¹³ = 0` for `rem32TikzGraph`. -/
theorem rem32TikzGraph_row_dependency :
    rem32TikzGraph.adjMatrix ℝ 6 - rem32TikzGraph.adjMatrix ℝ 9 +
      rem32TikzGraph.adjMatrix ℝ 10 - rem32TikzGraph.adjMatrix ℝ 12 = 0 :=
  rem32_row_dependency (by decide) (by decide) (by decide) (by decide)

private lemma rem32_adjNullity_eq_one {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (hker : ∀ y : Fin 14 → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • rem32NullVec) :
    G.adjNullity = 1 := by
  have hmul : G.adjMatrix ℝ *ᵥ rem32NullVec = 0 :=
    (hker rem32NullVec).mpr ⟨1, (one_smul ℝ rem32NullVec).symm⟩
  have hx_mem : (⟨rem32NullVec, hmul⟩ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≠ 0 :=
    fun h0 ↦ rem32NullVec_ne_zero (congrArg Subtype.val h0)
  rw [adjNullity_eq_finrank_ker, finrank_eq_one_iff_of_ne_zero' ⟨rem32NullVec, hmul⟩ hx_mem]
  rintro ⟨y, hy⟩; obtain ⟨c, hc⟩ := (hker y).mp hy; exact ⟨c, Subtype.ext hc.symm⟩

/-- `rem32MatrixGraph` has real adjacency nullity `1`. -/
theorem rem32MatrixGraph_adjNullity : rem32MatrixGraph.adjNullity = 1 :=
  rem32_adjNullity_eq_one rem32MatrixGraph_ker_iff

/-- `rem32TikzGraph` has real adjacency nullity `1`. -/
theorem rem32TikzGraph_adjNullity : rem32TikzGraph.adjNullity = 1 :=
  rem32_adjNullity_eq_one rem32TikzGraph_ker_iff

private lemma rem32_not_isMainEigenvalue_zero {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (hker : ∀ y : Fin 14 → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • rem32NullVec) :
    ¬ G.IsMainEigenvalue 0 := by
  rw [isMainEigenvalue_zero_iff]; rintro ⟨y, hy_ker, hsum⟩
  obtain ⟨c, rfl⟩ := (hker y).mp hy_ker
  exact hsum (by simp [← Finset.mul_sum, rem32NullVec_sum_eq_zero])

/-- `0` is not a main eigenvalue of `rem32MatrixGraph`. -/
theorem rem32MatrixGraph_not_isMainEigenvalue_zero :
    ¬ rem32MatrixGraph.IsMainEigenvalue 0 :=
  rem32_not_isMainEigenvalue_zero rem32MatrixGraph_ker_iff

/-- `0` is not a main eigenvalue of `rem32TikzGraph`. -/
theorem rem32TikzGraph_not_isMainEigenvalue_zero :
    ¬ rem32TikzGraph.IsMainEigenvalue 0 :=
  rem32_not_isMainEigenvalue_zero rem32TikzGraph_ker_iff

/-- The all-ones vector lies in `rem32MatrixGraph.adjRowSpace`. -/
theorem rem32MatrixGraph_allOnes_mem_adjRowSpace :
    (fun _ : Fin 14 ↦ (1 : ℝ)) ∈ rem32MatrixGraph.adjRowSpace := by
  rw [mem_adjRowSpace_iff_dotProduct_eq_zero_of_adjNullity_eq_one
    rem32MatrixGraph_adjNullity rem32NullVec_ne_zero rem32MatrixGraph_mulVec_nullVec]
  simpa [dotProduct] using rem32NullVec_sum_eq_zero

/-- The all-ones vector lies in `rem32TikzGraph.adjRowSpace`. -/
theorem rem32TikzGraph_allOnes_mem_adjRowSpace :
    (fun _ : Fin 14 ↦ (1 : ℝ)) ∈ rem32TikzGraph.adjRowSpace := by
  rw [mem_adjRowSpace_iff_dotProduct_eq_zero_of_adjNullity_eq_one
    rem32TikzGraph_adjNullity rem32NullVec_ne_zero rem32TikzGraph_mulVec_nullVec]
  simpa [dotProduct] using rem32NullVec_sum_eq_zero

private lemma hasAck_of_allOnes {G : SimpleGraph (Fin 14)}
    (hone : (fun _ : Fin 14 ↦ (1 : ℝ)) ∈ G.adjRowSpace) : G.HasAckRowSpaceVec := by
  classical
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), fun _ ↦ Or.inr rfl, hone, ?_⟩
  rintro ⟨u, hu⟩; have huu := congrFun hu u; simp [adjMatrix_apply] at huu

/-- `rem32MatrixGraph` satisfies the ACK row-space property. -/
theorem rem32MatrixGraph_hasAckRowSpaceVec : rem32MatrixGraph.HasAckRowSpaceVec :=
  hasAck_of_allOnes rem32MatrixGraph_allOnes_mem_adjRowSpace

/-- `rem32TikzGraph` satisfies the ACK row-space property. -/
theorem rem32TikzGraph_hasAckRowSpaceVec : rem32TikzGraph.HasAckRowSpaceVec :=
  hasAck_of_allOnes rem32TikzGraph_allOnes_mem_adjRowSpace

/-- Neither `rem32MatrixGraph` nor `rem32TikzGraph` is a nut graph (cf. Remark 4.2), since every
kernel vector vanishes at vertex `0`. -/
theorem rem32_not_isNutGraph :
    ¬ rem32MatrixGraph.IsNutGraph ∧ ¬ rem32TikzGraph.IsNutGraph := by
  refine ⟨fun hnut ↦ ?_, fun hnut ↦ ?_⟩
  · exact ((isNutGraph_iff rem32MatrixGraph).mp hnut).2.2 rem32NullVec
      rem32MatrixGraph_mulVec_nullVec rem32NullVec_ne_zero 0 (by simp [rem32NullVec])
  · exact ((isNutGraph_iff rem32TikzGraph).mp hnut).2.2 rem32NullVec
      rem32TikzGraph_mulVec_nullVec rem32NullVec_ne_zero 0 (by simp [rem32NullVec])

/-- The subset `S = {v₇, v₁₀, v₁₁, v₁₃}` (0-indexed `{6, 9, 10, 12}`) mentioned in Remark 3.2. -/
def rem32PaperSubset : Finset (Fin 14) := {6, 9, 10, 12}

/-- `rem32PaperSubset` is a zero-sum subset relative to `rem32NullVec` of size `4`, matching
`degree 1 = 4` in both `rem32MatrixGraph` and `rem32TikzGraph`. -/
theorem rem32PaperSubset_props :
    IsZeroSumSubset rem32NullVec rem32PaperSubset ∧
      rem32PaperSubset.card = rem32MatrixGraph.degree 1 ∧
      rem32PaperSubset.card = rem32TikzGraph.degree 1 := by
  refine ⟨⟨⟨6, by simp [rem32PaperSubset]⟩, by simp [rem32PaperSubset, rem32NullVec]⟩, ?_, ?_⟩
  · rw [rem32MatrixGraph_degree_eq 1]; decide
  · rw [rem32TikzGraph_degree_eq 1]; decide

private lemma rem32_erratum_zeroSumSubsets {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (hker : ∀ y : Fin 14 → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • rem32NullVec)
    (hdeg1 : ∀ v : Fin 14, ({0} : Finset (Fin 14)).card ≠ G.degree v)
    (hdeg14 : ∀ v : Fin 14, (Finset.univ : Finset (Fin 14)).card ≠ G.degree v)
    (y : Fin 14 → ℝ) (hy : G.adjMatrix ℝ *ᵥ y = 0) :
    (IsZeroSumSubset y {0} ∧ ∀ v : Fin 14, ({0} : Finset (Fin 14)).card ≠ G.degree v) ∧
    (IsZeroSumSubset y Finset.univ ∧ ∀ v : Fin 14, (Finset.univ : Finset (Fin 14)).card ≠
      G.degree v) := by
  obtain ⟨c, rfl⟩ := (hker y).mp hy
  refine ⟨⟨⟨⟨0, Finset.mem_singleton_self 0⟩, by simp [rem32NullVec]⟩, hdeg1⟩,
    ⟨⟨⟨0, Finset.mem_univ 0⟩, by simp [← Finset.mul_sum, rem32NullVec_sum_eq_zero]⟩, hdeg14⟩⟩

/-- **Erratum counterexamples for `rem32MatrixGraph`**: for every kernel vector `y`, both `{0}`
(size `1`) and `Finset.univ` (size `14`) are nonempty zero-sum subsets whose sizes differ from
every vertex degree of `rem32MatrixGraph`, refuting Remark 3.2's claim that `G` admits no such
zero-sum subset. -/
theorem rem32MatrixGraph_erratum_zeroSumSubsets (y : Fin 14 → ℝ)
    (hy : rem32MatrixGraph.adjMatrix ℝ *ᵥ y = 0) :
    (IsZeroSumSubset y {0} ∧ ∀ v : Fin 14, ({0} : Finset (Fin 14)).card ≠
      rem32MatrixGraph.degree v) ∧
    (IsZeroSumSubset y Finset.univ ∧ ∀ v : Fin 14, (Finset.univ : Finset (Fin 14)).card ≠
      rem32MatrixGraph.degree v) :=
  rem32_erratum_zeroSumSubsets rem32MatrixGraph_ker_iff
    (fun v ↦ by rw [rem32MatrixGraph_degree_eq v]; fin_cases v <;> decide)
    (fun v ↦ by rw [rem32MatrixGraph_degree_eq v]; fin_cases v <;> decide) y hy

/-- **Erratum counterexamples for `rem32TikzGraph`**: for every kernel vector `y`, both `{0}`
(size `1`) and `Finset.univ` (size `14`) are nonempty zero-sum subsets whose sizes differ from
every vertex degree of `rem32TikzGraph`. -/
theorem rem32TikzGraph_erratum_zeroSumSubsets (y : Fin 14 → ℝ)
    (hy : rem32TikzGraph.adjMatrix ℝ *ᵥ y = 0) :
    (IsZeroSumSubset y {0} ∧ ∀ v : Fin 14, ({0} : Finset (Fin 14)).card ≠
      rem32TikzGraph.degree v) ∧
    (IsZeroSumSubset y Finset.univ ∧ ∀ v : Fin 14, (Finset.univ : Finset (Fin 14)).card ≠
      rem32TikzGraph.degree v) :=
  rem32_erratum_zeroSumSubsets rem32TikzGraph_ker_iff
    (fun v ↦ by rw [rem32TikzGraph_degree_eq v]; fin_cases v <;> decide)
    (fun v ↦ by rw [rem32TikzGraph_degree_eq v]; fin_cases v <;> decide) y hy

end Papers.arxiv_2601_02746
