module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.GraphicTutte
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2608_14628.RelatedPolynomials

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Binary Incidence Matroids of Boolean Parity Ising Models

Formalizes Section 5.2.1 of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier, *A formal
framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte polynomial*
(`arXiv:2608.14628v1`):

- `\label{def:linmat}`: `linearMatroid`, `linearMatroid_rk_eq_finrank_range`,
  `linearMatroid_isBinary`.
- Binary incidence matrix & matroid: `incidenceVector`, `incidenceMatrix`,
  `binaryIncidenceMatroid`, `binaryIncidenceMatroid_isBinary`,
  `incidenceVector_eq_ite_of_isLoopless`.
- `\label{prop:parity_rank_equals_matroid}`: `boolParityIsing_countingFunc_eq_two_pow_sub_rk`,
  `boolParityIsing_rankFunc_eq_incidenceMatroid`.
- `\label{rem:gauge}`: `binaryIncidenceMatroid_map_linearEquiv`,
  `binaryIncidenceMatroid_mul_eq_of_isUnit`,
  `boolParityIsing_partitionFunction_eq_of_incidenceMatroid_eq`,
  `boolParityIsing_partitionFunction_gauge_invariant`,
  `boolParityIsing_partitionFunction_gauge_invariant_matrix`.
- `\label{rem:parity_tutte}`: `boolParityIsing_rankGenFunc_eq_multivariateTutte`,
  `boolParityIsing_partitionFunction_eq_multivariateTutte`,
  `binaryIncidenceMatroid_simpleGraph_eq_cycleMatroid`,
  `boolParityIsing_simpleGraph_evalRankPoly_neg_one_eq_chromaticPolynomial`,
  `boolParityIsing_simpleGraph_evalRankPoly_neg_one_eq_charPoly`,
  `boolParityIsing_simpleGraph_rankGenFunc_neg_one_eq_chromaticPolynomial`,
  `cycleMatroid_multivariateTutte_neg_one_eq_chromaticPolynomial`.
-/

public section

open scoped Finset Matrix Matroid

namespace Papers.arxiv_2608_14628

/-! ### 1. Linear Matroids (`def:linmat`) -/

section LinearMatroid

/-- Definition 5.7 (`def:linmat`): Linear matroid on finite ground set `edges : Finset E`
represented by the column vectors of `B : Matrix I E K` over a division ring `K`. -/
def linearMatroid {I E K : Type*} [DivisionRing K] (B : Matrix I E K) (edges : Finset E) :
    Matroid E :=
  Matroid.vectorMatroid K (fun e ↦ B.col e) (edges : Set E)

/-- Definitional unfolding of `linearMatroid`. -/
lemma linearMatroid_def {I E K : Type*} [DivisionRing K] (B : Matrix I E K)
    (edges : Finset E) :
    linearMatroid B edges = Matroid.vectorMatroid K (fun e ↦ B.col e) (edges : Set E) := by rfl

/-- The ground set of `linearMatroid B edges` is `(edges : Set E)`. -/
@[simp] lemma linearMatroid_ground {I E K : Type*} [DivisionRing K] (B : Matrix I E K)
    (edges : Finset E) :
    (linearMatroid B edges).E = (edges : Set E) := by
  rw [linearMatroid_def, Matroid.vectorMatroid_ground]

/-- Every `linearMatroid B edges` has finite ground set. -/
instance linearMatroid_finite {I E K : Type*} [DivisionRing K] (B : Matrix I E K)
    (edges : Finset E) : (linearMatroid B edges).Finite :=
  ⟨edges.finite_toSet.subset (by rw [linearMatroid_ground])⟩

/-- Every `linearMatroid B edges` over `K` is linearly representable over `K`. -/
lemma linearMatroid_isRepresentableOver {I E K : Type*} [DivisionRing K] (B : Matrix I E K)
    (edges : Finset E) : (linearMatroid B edges).IsRepresentableOver K := by
  rw [linearMatroid_def]
  exact Matroid.vectorMatroid_isRepresentableOver K (fun e ↦ B.col e) (edges : Set E)

/-- A linear matroid represented by a matrix over `ZMod 2` is binary. -/
lemma linearMatroid_isBinary {I E : Type*} (B : Matrix I E (ZMod 2)) (edges : Finset E) :
    (linearMatroid B edges).IsBinary :=
  linearMatroid_isRepresentableOver B edges

private lemma range_submatrix_cols_eq_image {I E K : Type*}
    (B : Matrix I E K) (A : Finset E) :
    Set.range (B.submatrix id (Subtype.val : A → E)).col =
      (fun e i ↦ B i e) '' (A : Set E) := by
  ext y
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists]
  exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, h⟩, fun ⟨e, he, h⟩ ↦ ⟨e, he, h⟩⟩

/-- Column-space rank formula for a matrix representation (`def:linmat`): for `B : Matrix I E K`
and `A ⊆ edges`, the rank of `A` in `Matroid.vectorMatroid K (fun e i ↦ B i e) (edges : Set E)`
equals `Module.finrank K (LinearMap.range (Matrix.mulVecLin
(B.submatrix id (Subtype.val : A → E))))`. -/
theorem vectorMatroid_rk_eq_finrank_range {I E K : Type*} [Field K]
    (B : Matrix I E K) {edges A : Finset E} (hA : A ⊆ edges) :
    (Matroid.vectorMatroid K (fun e i ↦ B i e) (edges : Set E)).rk (A : Set E) =
      Module.finrank K
        (LinearMap.range (Matrix.mulVecLin (B.submatrix id (Subtype.val : A → E)))) := by
  let BA : Matrix I A K := B.submatrix id Subtype.val
  have hspan :
      Submodule.span K ((fun e i ↦ B i e) '' ((A : Set E) ∩ (edges : Set E))) =
        LinearMap.range BA.mulVecLin := by
    rw [Set.inter_eq_self_of_subset_left hA, ← range_submatrix_cols_eq_image B A,
      ← Matrix.range_mulVecLin BA]
  have hfin :
      Module.Finite K ↥(Submodule.span K ((fun e i ↦ B i e) '' ((A : Set E) ∩ (edges : Set E))))
        := by
    rw [hspan]; infer_instance
  rw [Matroid.vectorMatroid_rk_eq_finrank K (fun e i ↦ B i e) (edges : Set E) (A : Set E), hspan]

/-- Column-space rank formula for `linearMatroid B edges` (`def:linmat`): for `A ⊆ edges`,
`(linearMatroid B edges).rk A = dim im(B|_A)`. -/
theorem linearMatroid_rk_eq_finrank_range {I E K : Type*} [Field K]
    (B : Matrix I E K) {edges A : Finset E} (hA : A ⊆ edges) :
    (linearMatroid B edges).rk (A : Set E) =
      Module.finrank K
        (LinearMap.range (Matrix.mulVecLin (B.submatrix id (Subtype.val : A → E)))) :=
  vectorMatroid_rk_eq_finrank_range B hA

end LinearMatroid

/-! ### 2. Binary Incidence Matrix and Binary Incidence Matroid -/

section BinaryIncidenceMatroid

/-- Binary incidence vector of `e : E` in `H : MultisetHypergraph V E`, assigning to each
vertex `v : H.verts` the multiplicity `(H.inc e).count v.1` modulo `2`. -/
def incidenceVector {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E)
    (e : E) (v : H.verts) : ZMod 2 :=
  ((H.inc e).count v.1 : ZMod 2)

/-- Definitional unfolding of `incidenceVector`. -/
lemma incidenceVector_def {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E) :
    incidenceVector H = fun e v ↦ ((H.inc e).count v.1 : ZMod 2) := by rfl

/-- Coordinate evaluation of `incidenceVector H`. -/
@[simp] lemma incidenceVector_apply {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E)
    (e : E) (v : H.verts) :
    incidenceVector H e v = ((H.inc e).count v.1 : ZMod 2) := by rfl

/-- For loopless `H`, `incidenceVector H e v` equals `if v.1 ∈ H.inc e then 1 else 0`. -/
lemma incidenceVector_eq_ite_of_isLoopless {V E : Type*} [DecidableEq V]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) (e : E) (v : H.verts) :
    incidenceVector H e v = if v.1 ∈ H.inc e then 1 else 0 := by
  have hnd : (H.inc e).Nodup := by
    by_cases he : e ∈ H.edges
    · exact H.isLoopless_iff.mp hH e he
    · rw [H.inc_eq_zero_of_notMem he]; exact Multiset.nodup_zero
  have hle : (H.inc e).count v.1 ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd v.1
  rw [incidenceVector_apply]
  split_ifs with hv
  · have hpos : 0 < (H.inc e).count v.1 := Multiset.count_pos.mpr hv
    have h1 : (H.inc e).count v.1 = 1 := by omega
    rw [h1]; rfl
  · rw [Multiset.count_eq_zero.mpr hv]; rfl

/-- Binary incidence matrix `B(H) : Matrix H.verts E (ZMod 2)` with `e`-th column
`incidenceVector H e`. -/
def incidenceMatrix {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E) :
    Matrix H.verts E (ZMod 2) :=
  fun v e ↦ incidenceVector H e v

/-- Definitional unfolding of `incidenceMatrix`. -/
lemma incidenceMatrix_def {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E) :
    incidenceMatrix H = fun v e ↦ incidenceVector H e v := by rfl

/-- Entry evaluation of `incidenceMatrix H`. -/
@[simp] lemma incidenceMatrix_apply {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E)
    (v : H.verts) (e : E) :
    incidenceMatrix H v e = incidenceVector H e v := by rfl

/-- The `e`-th column of `incidenceMatrix H` equals `incidenceVector H e`. -/
@[simp] lemma incidenceMatrix_col {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E)
    (e : E) :
    (incidenceMatrix H).col e = incidenceVector H e := by rfl

/-- Binary incidence matroid `M(H)` of `H : MultisetHypergraph V E`, defined as the vector
matroid over `ZMod 2` of `incidenceVector H` on ground set `H.edges`. -/
def binaryIncidenceMatroid {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E) :
    Matroid E :=
  Matroid.vectorMatroid (ZMod 2) (incidenceVector H) (H.edges : Set E)

/-- Definitional unfolding of `binaryIncidenceMatroid`. -/
lemma binaryIncidenceMatroid_def {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E) :
    binaryIncidenceMatroid H =
      Matroid.vectorMatroid (ZMod 2) (incidenceVector H) (H.edges : Set E) := by rfl

/-- `binaryIncidenceMatroid H` coincides with `linearMatroid (incidenceMatrix H) H.edges`. -/
lemma binaryIncidenceMatroid_eq_linearMatroid {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) :
    binaryIncidenceMatroid H = linearMatroid (incidenceMatrix H) H.edges := by rfl

/-- The ground set of `binaryIncidenceMatroid H` is `(H.edges : Set E)`. -/
@[simp] lemma binaryIncidenceMatroid_ground {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) :
    (binaryIncidenceMatroid H).E = (H.edges : Set E) := by
  rw [binaryIncidenceMatroid_def, Matroid.vectorMatroid_ground]

/-- Every `binaryIncidenceMatroid H` is a finite matroid. -/
instance binaryIncidenceMatroid_finite {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) : (binaryIncidenceMatroid H).Finite :=
  ⟨H.edges.finite_toSet.subset (by rw [binaryIncidenceMatroid_ground])⟩

/-- Every `binaryIncidenceMatroid H` is a binary matroid. -/
lemma binaryIncidenceMatroid_isBinary {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) : (binaryIncidenceMatroid H).IsBinary := by
  rw [binaryIncidenceMatroid_eq_linearMatroid]
  exact linearMatroid_isBinary (incidenceMatrix H) H.edges

end BinaryIncidenceMatroid

/-! ### 3. Rank Function of the Boolean Parity Ising Model (`prop:parity_rank_equals_matroid`) -/

section RankEqualsMatroid

private lemma sum_pmap_eq_sum_count_mul {V : Type*} [DecidableEq V] (verts : Finset V)
    (m : Multiset V) (hm : ∀ v ∈ m, v ∈ verts) (s : verts → ZMod 2) :
    (m.pmap (fun v hv ↦ s ⟨v, hv⟩) hm).sum =
      ∑ v : verts, ((m.count v.1 : ZMod 2) * s v) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha : a ∈ verts := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ v ∈ m, v ∈ verts := fun v hv ↦ hm v (Multiset.mem_cons_of_mem hv)
    rw [Multiset.pmap_cons, Multiset.sum_cons, ih hm']
    have hterm : ∀ v : verts,
        (((a ::ₘ m).count v.1 : ZMod 2) * s v) =
          (if v = ⟨a, ha⟩ then s v else 0) + ((m.count v.1 : ZMod 2) * s v) := fun v ↦ by
      by_cases hva : v = ⟨a, ha⟩
      · subst hva; simp [Multiset.count_cons_self, add_mul, add_comm]
      · have hne : v.1 ≠ a := fun h ↦ hva (Subtype.ext h)
        simp [Multiset.count_cons_of_ne hne, hva]
    simp_rw [hterm]
    simp [Finset.sum_add_distrib]

private lemma boolParityIsing_phi_eq_one_iff_sum_mul {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) {e : E} (he : e ∈ H.edges) (s : H.verts → ZMod 2) :
    (boolParityIsingFamily.inducedModel H).phi e s = 1 ↔
      ∑ v : H.verts, incidenceVector H e v * s v = 0 := by
  rw [InteractionFamily.inducedModel_phi_of_mem _ _ he s, boolParityIsingFamily_evalMultiset,
    H.restrictState_def he s, sum_pmap_eq_sum_count_mul H.verts (H.inc e)
      (H.inc_subset_verts he) s]
  simp only [incidenceVector_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

private def boolParityIsingSolutionEquivKer {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    {s : H.verts → ZMod 2 //
        ∀ e ∈ A, e ∈ H.edges → (boolParityIsingFamily.inducedModel H).phi e s = 1} ≃
      LinearMap.ker (((incidenceMatrix H).submatrix id (Subtype.val : A → E))ᵀ.mulVecLin) :=
  let BA : Matrix H.verts A (ZMod 2) := (incidenceMatrix H).submatrix id Subtype.val
  have hmem : ∀ s : H.verts → ZMod 2,
      (∀ e ∈ A, e ∈ H.edges → (boolParityIsingFamily.inducedModel H).phi e s = 1) ↔
        s ∈ LinearMap.ker BAᵀ.mulVecLin := fun s ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply, Subtype.forall]
    exact ⟨fun hs e he ↦ (boolParityIsing_phi_eq_one_iff_sum_mul H (hA he) s).mp (hs e he (hA he)),
      fun hs e he _ ↦ (boolParityIsing_phi_eq_one_iff_sum_mul H (hA he) s).mpr (hs e he)⟩
  Equiv.subtypeEquivRight hmem

private lemma finrank_range_transpose_mulVecLin {m n K : Type*} [Field K]
    [Fintype m] [Fintype n] (M : Matrix m n K) :
    Module.finrank K (LinearMap.range Mᵀ.mulVecLin) =
      Module.finrank K (LinearMap.range M.mulVecLin) := by
  rw [Matrix.range_mulVecLin Mᵀ, Matrix.range_mulVecLin M,
    ← Matrix.rank_eq_finrank_span_cols Mᵀ, ← Matrix.rank_eq_finrank_span_cols M,
    Matrix.rank_transpose M]

/-- Proposition 5.9 (`prop:parity_rank_equals_matroid`, counting form): for any multiset
hypergraph `H` and `A ⊆ H.edges`, the boolean Parity Ising counting function equals
`2 ^ (#H.verts - (binaryIncidenceMatroid H).rk A)`. -/
theorem boolParityIsing_countingFunc_eq_two_pow_sub_rk {V E : Type*} [DecidableEq V]
    [DecidableEq E] (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    (boolParityIsingFamily.inducedModel H).countingFunc A =
      2 ^ (#H.verts - (binaryIncidenceMatroid H).rk (A : Set E)) := by
  let BA : Matrix H.verts A (ZMod 2) := (incidenceMatrix H).submatrix id Subtype.val
  have hcnt : (boolParityIsingFamily.inducedModel H).countingFunc A =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker BAᵀ.mulVecLin) := by
    rw [HypergraphicalModel.countingFunc_def,
      Nat.card_congr (boolParityIsingSolutionEquivKer H hA),
      @Module.natCard_eq_pow_finrank (ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have hrk : (binaryIncidenceMatroid H).rk (A : Set E) =
      Module.finrank (ZMod 2) (LinearMap.range BAᵀ.mulVecLin) := by
    rw [binaryIncidenceMatroid_eq_linearMatroid, linearMatroid_rk_eq_finrank_range _ hA,
      finrank_range_transpose_mulVecLin]
  have hrkNull : Module.finrank (ZMod 2) (LinearMap.range BAᵀ.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.ker BAᵀ.mulVecLin) = #H.verts := by
    have h := LinearMap.finrank_range_add_finrank_ker BAᵀ.mulVecLin
    rwa [Module.finrank_pi, Fintype.card_coe] at h
  have hsub : Module.finrank (ZMod 2) (LinearMap.ker BAᵀ.mulVecLin) =
      #H.verts - (binaryIncidenceMatroid H).rk (A : Set E) := by omega
  rw [hcnt, hsub]

private lemma binaryIncidenceMatroid_rk_le_card_verts {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    (binaryIncidenceMatroid H).rk (A : Set E) ≤ #H.verts := by
  rw [binaryIncidenceMatroid_eq_linearMatroid, linearMatroid_rk_eq_finrank_range _ hA]
  have hfin := Submodule.finrank_le
    (LinearMap.range (Matrix.mulVecLin ((incidenceMatrix H).submatrix id (Subtype.val : A → E))))
  rwa [Module.finrank_pi, Fintype.card_coe] at hfin

/-- Proposition 5.9 (`prop:parity_rank_equals_matroid`): for any multiset hypergraph `H` and
`A ⊆ H.edges`, the rank function of `boolParityIsingFamily.inducedModel H` coincides with the
matroid rank function of `binaryIncidenceMatroid H`. -/
theorem boolParityIsing_rankFunc_eq_incidenceMatroid {V E : Type*} [DecidableEq V]
    [DecidableEq E] (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    (boolParityIsingFamily.inducedModel H).rankFunc A =
      (((binaryIncidenceMatroid H).rk (A : Set E) : ℝ) : WithTop ℝ) := by
  have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hq : 1 < Nat.card (ZMod 2) := by omega
  have hcnt := boolParityIsing_countingFunc_eq_two_pow_sub_rk H hA
  conv_rhs at hcnt => rw [← hcard]
  rw [HypergraphicalModel.rankFunc_eq_of_countingFunc_eq_pow _ hq hcnt]
  congr 1
  rw [Nat.cast_sub (binaryIncidenceMatroid_rk_le_card_verts H hA)]
  ring

/-- Loopless `MultiHypergraph` specialization of `boolParityIsing_rankFunc_eq_incidenceMatroid`. -/
theorem boolParityIsing_rankFunc_eq_incidenceMatroid_of_multiHypergraph {V E : Type*}
    [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E) {A : Finset E}
    (hA : A ⊆ H.edges) :
    (boolParityIsingFamily.inducedLooplessModel H).rankFunc A =
      (((binaryIncidenceMatroid (MultisetHypergraph.ofMultiHypergraph H)).rk (A : Set E) : ℝ) :
        WithTop ℝ) :=
  boolParityIsing_rankFunc_eq_incidenceMatroid (MultisetHypergraph.ofMultiHypergraph H) hA

end RankEqualsMatroid

/-! ### 4. Gauge Invariance and Matroid Representatives (`rem:gauge`) -/

section GaugeInvariance

/-- Left-multiplying the binary incidence vectors of `H` by any `ZMod 2`-linear automorphism
`P : (H.verts → ZMod 2) ≃ₗ[ZMod 2] (H.verts → ZMod 2)` preserves `binaryIncidenceMatroid H`
(`rem:gauge`). -/
theorem binaryIncidenceMatroid_map_linearEquiv {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E)
    (P : (H.verts → ZMod 2) ≃ₗ[ZMod 2] (H.verts → ZMod 2)) :
    Matroid.vectorMatroid (ZMod 2) (fun e ↦ P (incidenceVector H e)) (H.edges : Set E) =
      binaryIncidenceMatroid H := by
  rw [binaryIncidenceMatroid_def]
  exact Matroid.vectorMatroid_comp_of_injective P.toLinearMap P.injective
    (incidenceVector H) (H.edges : Set E)

/-- Left-multiplying `incidenceMatrix H` by any invertible matrix `P` (`IsUnit P`) preserves the
linear matroid `linearMatroid (P * incidenceMatrix H) H.edges = binaryIncidenceMatroid H`
(`rem:gauge`). -/
theorem binaryIncidenceMatroid_mul_eq_of_isUnit {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) {P : Matrix H.verts H.verts (ZMod 2)} (hP : IsUnit P) :
    linearMatroid (P * incidenceMatrix H) H.edges = binaryIncidenceMatroid H := by
  obtain ⟨u, rfl⟩ := hP
  have hcol : (fun e ↦ ((u : Matrix H.verts H.verts (ZMod 2)) * incidenceMatrix H).col e) =
      (u : Matrix H.verts H.verts (ZMod 2)).mulVecLin ∘ incidenceVector H := by
    ext e v; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective (u : Matrix H.verts H.verts (ZMod 2)).mulVecLin := by
    intro x y hxy
    have h1 := congrArg (↑u⁻¹ : Matrix H.verts H.verts (ZMod 2)).mulVecLin hxy
    simpa only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Units.inv_mul,
      Matrix.mulVecLin_one, LinearMap.id_apply] using h1
  rw [linearMatroid_def, binaryIncidenceMatroid_def, hcol]
  exact Matroid.vectorMatroid_comp_of_injective _ hinj (incidenceVector H) (H.edges : Set E)

/-- Remark 5.10 (`rem:gauge`, matroid representative invariance): two hypergraphs `H₁` and `H₂`
with `#H₁.verts = #H₂.verts`, `H₁.edges = H₂.edges`, and `binaryIncidenceMatroid H₁ =
binaryIncidenceMatroid H₂` have identical boolean Parity Ising partition functions. -/
theorem boolParityIsing_partitionFunction_eq_of_incidenceMatroid_eq {V₁ V₂ E : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq E]
    {H₁ : MultisetHypergraph V₁ E} {H₂ : MultisetHypergraph V₂ E}
    (hV : #H₁.verts = #H₂.verts) (hE : H₁.edges = H₂.edges)
    (hM : binaryIncidenceMatroid H₁ = binaryIncidenceMatroid H₂) (g : E → ℂ) :
    (boolParityIsingFamily.inducedModel H₁).partitionFunction g =
      (boolParityIsingFamily.inducedModel H₂).partitionFunction g := by
  let M₁ := boolParityIsingFamily.inducedModel H₁
  let M₂ := boolParityIsingFamily.inducedModel H₂
  have hBool₁ : M₁.IsBoolean := boolParityIsingFamily_isBoolean.inducedModel H₁
  have hBool₂ : M₂.IsBoolean := boolParityIsingFamily_isBoolean.inducedModel H₂
  have hq1 : 1 < Nat.card (ZMod 2) := by rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num
  have hr : ∀ A ⊆ H₁.edges, M₁.rankFunc A = M₂.rankFunc A := fun A hA ↦ by
    rw [boolParityIsing_rankFunc_eq_incidenceMatroid H₁ hA,
      boolParityIsing_rankFunc_eq_incidenceMatroid H₂ (hE ▸ hA), hM]
  have hZ := (HypergraphicalModel.rankFunc_eq_iff_partitionFunction_eq M₁ M₂ hBool₁ hBool₂
    hE rfl hq1).mpr hr g
  have hexp : ((#H₁.verts : ℤ) - (#H₂.verts : ℤ)) = 0 := by omega
  rwa [hexp, zpow_zero, one_mul] at hZ

/-- Remark 5.10 (`rem:gauge`, linear equivalence gauge invariance): if a `ZMod 2`-linear
equivalence `P : (H₁.verts → ZMod 2) ≃ₗ[ZMod 2] (H₂.verts → ZMod 2)` maps `incidenceVector H₁ e`
to `incidenceVector H₂ e` for all `e ∈ H₁.edges` (with `H₁.edges = H₂.edges`), then
`binaryIncidenceMatroid H₁ = binaryIncidenceMatroid H₂` and the boolean Parity Ising partition
functions coincide. -/
theorem boolParityIsing_partitionFunction_gauge_invariant {V₁ V₂ E : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq E]
    {H₁ : MultisetHypergraph V₁ E} {H₂ : MultisetHypergraph V₂ E}
    (P : (H₁.verts → ZMod 2) ≃ₗ[ZMod 2] (H₂.verts → ZMod 2))
    (hE : H₁.edges = H₂.edges)
    (hP : ∀ e ∈ H₁.edges, P (incidenceVector H₁ e) = incidenceVector H₂ e) (g : E → ℂ) :
    binaryIncidenceMatroid H₁ = binaryIncidenceMatroid H₂ ∧
      (boolParityIsingFamily.inducedModel H₁).partitionFunction g =
        (boolParityIsingFamily.inducedModel H₂).partitionFunction g := by
  have hM : binaryIncidenceMatroid H₁ = binaryIncidenceMatroid H₂ := by
    rw [binaryIncidenceMatroid_def, binaryIncidenceMatroid_def,
      ← Matroid.vectorMatroid_comp_of_injective P.toLinearMap P.injective
        (incidenceVector H₁) (H₁.edges : Set E), hE]
    exact Matroid.vectorMatroid_congr fun e he ↦ hP e (hE ▸ he)
  have hV : #H₁.verts = #H₂.verts := by
    have hfr := P.finrank_eq
    simpa only [Module.finrank_pi, Fintype.card_coe] using hfr
  exact ⟨hM, boolParityIsing_partitionFunction_eq_of_incidenceMatroid_eq hV hE hM g⟩

/-- Concrete `GL_{|V|}(ZMod 2)` gauge-transformation corollary (`rem:gauge`): if `H₁` and `H₂`
share vertex and edge sets and `incidenceMatrix H₂ = P * incidenceMatrix H₁` for an invertible
matrix `P` (`IsUnit P`), then `binaryIncidenceMatroid H₁ = binaryIncidenceMatroid H₂` and their
boolean Parity Ising partition functions coincide. -/
theorem boolParityIsing_partitionFunction_gauge_invariant_matrix {V E : Type*}
    [DecidableEq V] [DecidableEq E] {H₁ H₂ : MultisetHypergraph V E}
    (hV : H₁.verts = H₂.verts) (hE : H₁.edges = H₂.edges)
    {P : Matrix H₁.verts H₁.verts (ZMod 2)} (hP : IsUnit P)
    (hmat : ∀ (e : E) (v : H₁.verts),
      incidenceVector H₂ e ⟨v.1, hV ▸ v.2⟩ = (P * incidenceMatrix H₁) v e)
    (g : E → ℂ) :
    binaryIncidenceMatroid H₁ = binaryIncidenceMatroid H₂ ∧
      (boolParityIsingFamily.inducedModel H₁).partitionFunction g =
        (boolParityIsingFamily.inducedModel H₂).partitionFunction g := by
  let eV : H₁.verts ≃ H₂.verts := Equiv.subtypeEquivRight fun x ↦ by rw [hV]
  have hM : binaryIncidenceMatroid H₁ = binaryIncidenceMatroid H₂ := by
    have h1 : binaryIncidenceMatroid H₁ =
        Matroid.vectorMatroid (ZMod 2) (fun e ↦ (P * incidenceMatrix H₁).col e)
          (H₂.edges : Set E) := by
      rw [← hE, ← linearMatroid_def, binaryIncidenceMatroid_mul_eq_of_isUnit H₁ hP]
    rw [h1, binaryIncidenceMatroid_def]
    let f : (H₁.verts → ZMod 2) →ₗ[ZMod 2] (H₂.verts → ZMod 2) :=
      LinearMap.funLeft (ZMod 2) (ZMod 2) eV.symm
    have hinj : Function.Injective f := LinearMap.funLeft_injective_of_surjective _ _
      eV.symm eV.symm.surjective
    rw [← Matroid.vectorMatroid_comp_of_injective f hinj _ (H₂.edges : Set E)]
    refine Matroid.vectorMatroid_congr fun e _ ↦ ?_
    ext v; obtain ⟨w, rfl⟩ := eV.surjective v
    simpa [f, eV] using (hmat e w).symm
  exact ⟨hM, boolParityIsing_partitionFunction_eq_of_incidenceMatroid_eq
    (congrArg Finset.card hV) hE hM g⟩

end GaugeInvariance

/-! ### 5. Connection to the Multivariate Tutte and Chromatic Polynomials (`rem:parity_tutte`) -/

section TutteAndChromatic

/-- Remark 5.11 (`rem:parity_tutte`, rank generating function form): the rank generating function
`Z̃(2, v; r_{M(H; I^{B-Par-Is})})` equals `Z̃_Tutte(2, v; M(H))`. -/
theorem boolParityIsing_rankGenFunc_eq_multivariateTutte {V E : Type*}
    [DecidableEq V] [DecidableEq E] (H : MultisetHypergraph V E) (v : E → ℂ) :
    rankGenFunc 2 v H.edges (boolParityIsingFamily.inducedModel H).rankFunc =
      multivariateTutte (binaryIncidenceMatroid H) 2 v := by
  have hfin : (binaryIncidenceMatroid H).ground_finite.toFinset = H.edges := by
    ext e
    simp
  rw [rankGenFunc_congr (fun _ _ ↦ rfl)
      (fun A hA ↦ boolParityIsing_rankFunc_eq_incidenceMatroid H hA),
    ← hfin, rankGenFunc_eq_multivariateTutte]

/-- Remark 5.11 (`rem:parity_tutte`, partition function form):
`Z(M(H; I^{B-Par-Is}); g) = 2^{|V|} Z̃_Tutte(2, (exp(g_e) - 1)_{e ∈ E}; M(H))`. -/
theorem boolParityIsing_partitionFunction_eq_multivariateTutte {V E : Type*}
    [DecidableEq V] [DecidableEq E] (H : MultisetHypergraph V E) (g : E → ℂ) :
    (boolParityIsingFamily.inducedModel H).partitionFunction g =
      (2 : ℂ) ^ #H.verts *
        multivariateTutte (binaryIncidenceMatroid H) 2 (fun e ↦ Complex.exp (g e) - 1) := by
  have hcard : (Nat.card (ZMod 2) : ℂ) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  have hq : 1 < Nat.card (ZMod 2) := by rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num
  have h := partitionFunction_eq_multivariateTutte_of_matroid
    (boolParityIsingFamily.inducedModel H) (boolParityIsingFamily_isBoolean.inducedModel H)
    hq (binaryIncidenceMatroid H) (binaryIncidenceMatroid_ground H)
    (fun A hA ↦ boolParityIsing_rankFunc_eq_incidenceMatroid H hA) g
  rwa [hcard] at h

private lemma zmod_two_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  exact h x y

private lemma boolParityIsing_graph_phi_pair_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (s : (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)).verts →
      ZMod 2) :
    ((boolParityIsingFamily.inducedModel
        (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G))).phi s(x, y) s =
      1) ↔ s ⟨x, Finset.mem_univ x⟩ = s ⟨y, Finset.mem_univ y⟩ := by
  let H0 := simpleGraphToMultiHypergraph G
  let H := MultisetHypergraph.ofMultiHypergraph H0
  have he : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
  have heH : s(x, y) ∈ H.edges := he
  change (boolParityIsingFamily.inducedModel H).phi s(x, y) s = 1 ↔ _
  rw [boolParityIsing_phi_eq_one_iff_sum_mul H heH s]
  have hloopless : H.IsLoopless := MultisetHypergraph.ofMultiHypergraph_isLoopless H0
  let vx : H.verts := ⟨x, Finset.mem_univ x⟩
  let vy : H.verts := ⟨y, Finset.mem_univ y⟩
  have hvxy : vx ≠ vy := fun h ↦ G.ne_of_adj hxy (Subtype.ext_iff.mp h)
  have hterm : ∀ w : H.verts,
      incidenceVector H s(x, y) w * s w =
        (if w = vx then s w else 0) + (if w = vy then s w else 0) := fun w ↦ by
    rw [incidenceVector_eq_ite_of_isLoopless hloopless s(x, y) w]
    have hmemW : w.1 ∈ H.inc s(x, y) ↔ w = vx ∨ w = vy := by
      rw [MultisetHypergraph.ofMultiHypergraph_inc, simpleGraphToMultiHypergraph_inc_of_mem G he,
        Finset.mem_val, Sym2.mem_toFinset]
      simp [vx, vy, Subtype.ext_iff]
    by_cases hwx : w = vx
    · subst hwx; simp [hmemW.mpr (Or.inl rfl), hvxy]
    · by_cases hwy : w = vy
      · subst hwy; simp [hmemW.mpr (Or.inr rfl), hwx]
      · simp [mt hmemW.mp (not_or.mpr ⟨hwx, hwy⟩), hwx, hwy]
  have hsum : (∑ w : H.verts, incidenceVector H s(x, y) w * s w) = s vx + s vy := by
    simp_rw [hterm]; simp [Finset.sum_add_distrib]
  rw [hsum, zmod_two_add_eq_zero_iff]

private lemma boolParityIsing_graph_phi_eq_deltaPottsTwo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (s : (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)).verts →
      ZMod 2) :
    ((boolParityIsingFamily.inducedModel
        (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G))).phi e s = 1) ↔
      (((deltaPottsFamily 2).inducedLooplessModel
        (simpleGraphToMultiHypergraph G)).phi e s = 1) := by
  let H0 := simpleGraphToMultiHypergraph G
  let H := MultisetHypergraph.ofMultiHypergraph H0
  have heH : e ∈ H.edges := he
  change (boolParityIsingFamily.inducedModel H).phi e s = 1 ↔
    ((deltaPottsFamily 2).inducedModel H).phi e s = 1
  rw [InteractionFamily.inducedModel_phi_of_mem (deltaPottsFamily 2) H heH s,
    deltaPottsFamily_evalMultiset]
  have hmem : ∀ a : ZMod 2,
      a ∈ H.restrictState heH s ↔ ∃ w ∈ H0.inc e, s ⟨w, Finset.mem_univ w⟩ = a := fun a ↦ by
    rw [H.restrictState_def heH s, Multiset.mem_pmap]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h⟩⟩
  induction e using Sym2.ind with
  | _ x y =>
    rw [boolParityIsing_graph_phi_pair_iff G (SimpleGraph.mem_edgeFinset.mp he) s]
    have hInc : H0.inc s(x, y) = {x, y} := by
      rw [simpleGraphToMultiHypergraph_inc_of_mem G he]
      ext w; simp [Sym2.mem_toFinset]
    split_ifs with hp
    · exact iff_of_true (hp _ ((hmem _).mpr ⟨x, by rw [hInc]; simp, rfl⟩)
        _ ((hmem _).mpr ⟨y, by rw [hInc]; simp, rfl⟩)) rfl
    · refine iff_of_false (fun hpair ↦ hp fun a ha b hb ↦ ?_) zero_ne_one
      obtain ⟨u, hu, rfl⟩ := (hmem a).mp ha
      obtain ⟨v, hv, rfl⟩ := (hmem b).mp hb
      rw [hInc] at hu hv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · rfl
      · rw [Finset.mem_singleton.mp hv']; exact hpair
      · rw [Finset.mem_singleton.mp hu']; exact hpair.symm
      · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']

private lemma simpleGraph_deleteEdges_compl_eq_inf {V : Type*} (G : SimpleGraph V)
    (A : Set (Sym2 V)) :
    G.deleteEdges (G.edgeSet \ A) = G ⊓ SimpleGraph.fromEdgeSet A := by
  ext u v
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_sdiff, SimpleGraph.mem_edgeSet, not_and,
    not_not, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun ⟨hG, hA⟩ ↦ ⟨hG, hA hG, G.ne_of_adj hG⟩, fun ⟨hG, hA, _⟩ ↦ ⟨hG, fun _ ↦ hA⟩⟩

/-- Remark 5.11 (`rem:parity_tutte`, cycle matroid coincidence): for any finite simple graph `G`,
the binary incidence matroid `binaryIncidenceMatroid (MultisetHypergraph.ofMultiHypergraph
(simpleGraphToMultiHypergraph G))` coincides with `G.cycleMatroid`. -/
theorem binaryIncidenceMatroid_simpleGraph_eq_cycleMatroid {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    binaryIncidenceMatroid
        (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)) =
      G.cycleMatroid := by
  let H := MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)
  have hE : (binaryIncidenceMatroid H).E = G.cycleMatroid.E := by
    rw [binaryIncidenceMatroid_ground, MultisetHypergraph.ofMultiHypergraph_edges,
      simpleGraphToMultiHypergraph_edges, SimpleGraph.coe_edgeFinset,
      SimpleGraph.cycleMatroid_ground]
  have hrk : ∀ A : Finset (Sym2 V), A ⊆ G.edgeFinset →
      (binaryIncidenceMatroid H).rk (A : Set (Sym2 V)) = G.cycleMatroid.rk (A : Set (Sym2 V)) := by
    intro A hA
    have hcntEq : (boolParityIsingFamily.inducedModel H).countingFunc A =
        ((deltaPottsFamily 2).inducedLooplessModel
          (simpleGraphToMultiHypergraph G)).countingFunc A := by
      rw [HypergraphicalModel.countingFunc_def, HypergraphicalModel.countingFunc_def]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ ?_)
      exact ⟨fun hs e heA heH ↦ (boolParityIsing_graph_phi_eq_deltaPottsTwo G (hA heA) s).mp
        (hs e heA heH),
        fun hs e heA heH ↦ (boolParityIsing_graph_phi_eq_deltaPottsTwo G (hA heA) s).mpr
        (hs e heA heH)⟩
    have hBinRk : (binaryIncidenceMatroid H).rk (A : Set (Sym2 V)) =
        Fintype.card V -
          Nat.card (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := by
      have hpow : 2 ^ (#H.verts - (binaryIncidenceMatroid H).rk (A : Set (Sym2 V))) =
          2 ^ Nat.card (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := by
        rw [← boolParityIsing_countingFunc_eq_two_pow_sub_rk H hA, hcntEq,
          deltaPotts_graph_countingFunc G 2 hA]
      have hexp := Nat.pow_right_injective (by norm_num : 1 < 2) hpow
      have hverts : #H.verts = Fintype.card V := by simp [H]
      have hle : (binaryIncidenceMatroid H).rk (A : Set (Sym2 V)) ≤ Fintype.card V :=
        hverts ▸ binaryIncidenceMatroid_rk_le_card_verts H hA
      omega
    have hset : G.edgeSet \ (G.edgeSet \ (A : Set (Sym2 V))) = (A : Set (Sym2 V)) := by
      ext e; simp only [Set.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ ↦ by_contra fun h3 ↦ h2 ⟨h1, h3⟩,
        fun h1 ↦ ⟨(SimpleGraph.coe_edgeFinset G ▸ Finset.coe_subset.mpr hA) h1,
          fun h2 ↦ h2.2 h1⟩⟩
    have hCycRestrict :
        (G.deleteEdges (G.edgeSet \ (A : Set (Sym2 V)))).cycleMatroid =
          G.cycleMatroid ↾ (A : Set (Sym2 V)) := by
      rw [SimpleGraph.cycleMatroid_deleteEdges, Matroid.delete_eq_restrict,
        SimpleGraph.cycleMatroid_ground, hset]
    have hDelGround :
        (G.deleteEdges (G.edgeSet \ (A : Set (Sym2 V)))).cycleMatroid.E = (A : Set (Sym2 V)) := by
      rw [SimpleGraph.cycleMatroid_ground, SimpleGraph.edgeSet_deleteEdges, hset]
    have hCycRk : G.cycleMatroid.rk (A : Set (Sym2 V)) =
        Fintype.card V -
          Nat.card (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := by
      rw [← G.cycleMatroid.restrict_rk_eq Set.Subset.rfl, ← hCycRestrict]
      nth_rw 2 [← hDelGround]
      rw [Matroid.rk_ground, SimpleGraph.cycleMatroid_rank_eq, simpleGraph_deleteEdges_compl_eq_inf,
        Nat.card_eq_fintype_card]
    exact hBinRk.trans hCycRk.symm
  refine Matroid.ext_indep hE fun I hIE ↦ ?_
  have hIG : I ⊆ G.edgeSet := G.cycleMatroid_ground ▸ hE ▸ hIE
  have hIfin : I.Finite := (Set.toFinite G.edgeSet).subset hIG
  let A := hIfin.toFinset
  have hAI : (A : Set (Sym2 V)) = I := hIfin.coe_toFinset
  have hA : A ⊆ G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (hIG (hAI ▸ Finset.mem_coe.mpr he))
  rw [← hAI, Matroid.indep_iff_eRk_eq_encard_of_finite A.finite_toSet,
    Matroid.indep_iff_eRk_eq_encard_of_finite A.finite_toSet,
    ← Matroid.cast_rk_eq ((binaryIncidenceMatroid H).isRkFinite_of_finite A.finite_toSet),
    ← Matroid.cast_rk_eq (G.cycleMatroid.isRkFinite_of_finite A.finite_toSet), hrk A hA]

private def boolParityIsingZeroGraphEquivColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    {s : (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)).verts → ZMod 2 //
        ∀ e ∈ (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)).edges,
          (boolParityIsingFamily.inducedLooplessModel
            (simpleGraphToMultiHypergraph G)).phi e s = 0} ≃
      G.Coloring (Fin 2) :=
  let H0 := simpleGraphToMultiHypergraph G
  let H := MultisetHypergraph.ofMultiHypergraph H0
  let M := boolParityIsingFamily.inducedLooplessModel H0
  have hBool : M.IsBoolean := boolParityIsingFamily_isBoolean.inducedModel H
  { toFun := fun ⟨s, hs⟩ ↦
      SimpleGraph.Coloring.mk
        (fun v ↦ ⟨(s ⟨v, Finset.mem_univ v⟩).val, ZMod.val_lt _⟩)
        fun {u v} huv hEq ↦ by
          have he : s(u, v) ∈ H.edges := SimpleGraph.mem_edgeFinset.mpr huv
          have h0 : M.phi s(u, v) s = 0 := hs s(u, v) he
          have h1 : M.phi s(u, v) s = 1 :=
            (boolParityIsing_graph_phi_pair_iff G huv s).mpr
              (ZMod.val_injective 2 (Fin.mk.inj hEq))
          exact zero_ne_one (h0.symm.trans h1)
    invFun := fun c ↦
      ⟨fun v ↦ ((c v.1).val : ZMod 2), fun e he ↦ by
        rcases M.isBoolean_iff.mp hBool e he _ with h0 | h1
        · exact h0
        · exfalso
          induction e using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
            have hEqZ := (boolParityIsing_graph_phi_pair_iff G huv _).mp h1
            have hEqVal : (c u).val = (c v).val := by
              have hu := congrArg ZMod.val hEqZ
              rwa [ZMod.val_natCast_of_lt (c u).isLt,
                ZMod.val_natCast_of_lt (c v).isLt] at hu
            exact c.valid huv (Fin.ext hEqVal)⟩
    left_inv := fun ⟨s, _⟩ ↦ by ext v; exact ZMod.natCast_zmod_val (s v)
    right_inv := fun c ↦ by ext v; exact ZMod.val_natCast_of_lt (c v).isLt }

/-- Remark 5.11 (`rem:parity_tutte`, chromatic polynomial evaluation at `q = 2`):
`evalRankPoly (fun _ ↦ -1)` of the boolean Parity Ising model on a simple graph `G` equals
`G.chromaticPolynomial.eval 2`. -/
theorem boolParityIsing_simpleGraph_evalRankPoly_neg_one_eq_chromaticPolynomial
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boolParityIsingFamily.inducedLooplessModel
        (simpleGraphToMultiHypergraph G)).evalRankPoly (fun _ ↦ -1) =
      ((G.chromaticPolynomial.eval 2 : ℤ) : ℂ) := by
  let H0 := simpleGraphToMultiHypergraph G
  let H := MultisetHypergraph.ofMultiHypergraph H0
  let M := boolParityIsingFamily.inducedLooplessModel H0
  rw [HypergraphicalModel.evalRankPoly_neg_one M (boolParityIsingFamily_isBoolean.inducedModel H),
    Nat.card_congr (boolParityIsingZeroGraphEquivColoring G), Nat.card_eq_fintype_card]
  have hchr := SimpleGraph.eval_chromaticPolynomial_natCast G 2
  norm_num at hchr
  exact_mod_cast hchr.symm

/-- Remark 5.11 (`rem:parity_tutte`, characteristic polynomial form at `q = 2`):
`evalRankPoly (fun _ ↦ -1)` on a simple graph `G` equals
`2 ^ κ(G) * (G.cycleMatroid.charPoly.eval 2)`. -/
theorem boolParityIsing_simpleGraph_evalRankPoly_neg_one_eq_charPoly
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boolParityIsingFamily.inducedLooplessModel
        (simpleGraphToMultiHypergraph G)).evalRankPoly (fun _ ↦ -1) =
      (2 : ℂ) ^ Nat.card G.ConnectedComponent *
        ((G.cycleMatroid.charPoly.eval 2 : ℤ) : ℂ) := by
  rw [boolParityIsing_simpleGraph_evalRankPoly_neg_one_eq_chromaticPolynomial,
    SimpleGraph.chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly]
  simp

/-- Remark 5.11 (`rem:parity_tutte`, rank generating function division form):
`Z̃(2, (-1)_{e ∈ E}; r_{M(G; I^{B-Par-Is})}) = P(G; 2) / 2^{|V|}`. -/
theorem boolParityIsing_simpleGraph_rankGenFunc_neg_one_eq_chromaticPolynomial
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    rankGenFunc 2 (fun _ ↦ -1) G.edgeFinset
        (boolParityIsingFamily.inducedLooplessModel
          (simpleGraphToMultiHypergraph G)).rankFunc =
      ((G.chromaticPolynomial.eval 2 : ℤ) : ℂ) / (2 : ℂ) ^ Fintype.card V := by
  let M := boolParityIsingFamily.inducedLooplessModel (simpleGraphToMultiHypergraph G)
  have hq : 1 < Nat.card (ZMod 2) := by rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num
  have hcard : (Nat.card (ZMod 2) : ℂ) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num
  have hev := M.evalRankPoly_eq_rankGenFunc hq (fun _ ↦ -1)
  rw [hcard, boolParityIsing_simpleGraph_evalRankPoly_neg_one_eq_chromaticPolynomial G] at hev
  have hne : (2 : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff hne, mul_comm]
  exact hev.symm

private lemma multivariateTutte_congr_matroid {E : Type*} {M₁ M₂ : Matroid E}
    [M₁.Finite] [M₂.Finite] (h : M₁ = M₂) (q : ℂ) (v : E → ℂ) :
    multivariateTutte M₁ q v = multivariateTutte M₂ q v := by
  subst h
  rfl

/-- Remark 5.11 (`rem:parity_tutte`, multivariate Tutte evaluation on the cycle matroid):
`Z̃_Tutte(2, (-1)_{e ∈ E}; M(G)) = P(G; 2) / 2^{|V|}`. -/
theorem cycleMatroid_multivariateTutte_neg_one_eq_chromaticPolynomial
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    multivariateTutte G.cycleMatroid 2 (fun _ ↦ -1) =
      ((G.chromaticPolynomial.eval 2 : ℤ) : ℂ) / (2 : ℂ) ^ Fintype.card V := by
  classical
  rw [← multivariateTutte_congr_matroid (binaryIncidenceMatroid_simpleGraph_eq_cycleMatroid G),
    ← boolParityIsing_rankGenFunc_eq_multivariateTutte]
  exact boolParityIsing_simpleGraph_rankGenFunc_neg_one_eq_chromaticPolynomial G

end TutteAndChromatic

end Papers.arxiv_2608_14628
