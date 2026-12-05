module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Haotian Zeng, Qingying
   Zhang, "The eigenvector centrality of hypergraphs", arXiv:2604.19466 (v1),
   https://arxiv.org/abs/2604.19466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.NonnegativeTensor.WeaklyIrreducible
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Tensor Preliminaries, Hypergraph LCM Order, and the Hypergraph Adjacency Tensor

Formalizes Section 2 (*Preliminaries*) and the foundational definitions and examples of Section 3
(*Eigenvector centrality of hypergraphs*) of Changjiang Bu, Haotian Zeng, and Qingying Zhang,
*The eigenvector centrality of hypergraphs* (`arXiv:2604.19466v1`), on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`Hypergraph`, `Digraph`, and `Hypermatrix`).

## Main declarations

* `Papers.arxiv_2604_19466.IsWeaklyReducible`,
  `Papers.arxiv_2604_19466.not_isWeaklyReducible_iff_isWeaklyIrreducible`:
  support-based weak reducibility of order-`k` tensors over arbitrary scalars with zero (including
  `ℂ` and `ℝ`) and its equivalence with `Hypermatrix.IsWeaklyIrreducible` on nonnegative real
  tensors.
* `Papers.arxiv_2604_19466.isStronglyConnected_iff_forall_ne_transGen`,
  `Papers.arxiv_2604_19466.not_isWeaklyReducible_iff_isStronglyConnected_digraph`,
  `Papers.arxiv_2604_19466.perron_frobenius_weaklyIrreducible`:
  directed-path characterization of strong connectivity and the two Friedland–Gaubert–Han tensor
  preliminaries (Lemma 2.1 and Lemma 2.2).
* `Papers.arxiv_2604_19466.edgesOfCard`, `Papers.arxiv_2604_19466.incEdgesOfCard`,
  `Papers.arxiv_2604_19466.cardinalitySet`, `Papers.arxiv_2604_19466.lcmOrder`:
  `k`-cardinality hyperedge slices `E_k` and `E_k(i)`, hyperedge cardinality set, and the least
  common multiple order `s(H) = lcm_{l ∈ cardinalitySet(H)} (l - 1)`.
* `Papers.arxiv_2604_19466.edgeComplementProd`,
  `Papers.arxiv_2604_19466.SatisfiesGeomMeanCentralityEq`,
  `Papers.arxiv_2604_19466.SatisfiesLiftedCentralityEq`,
  `Papers.arxiv_2604_19466.lcmOrder_eq_six_of_cardinalitySet_two_three_four`:
  geometric-mean centrality equation (Equation (3.1)), polynomial-lifted equation (Equation (3.3)),
  and the `{2, 3, 4}` cardinality-set specialization (`s(H) = 6`).
* `Papers.arxiv_2604_19466.IsHyperedgeIndexSeq`,
  `Papers.arxiv_2604_19466.adjacencyTensor`:
  the order-`(s(H) + 1)` hypergraph adjacency tensor `𝒜_H` (Definition 3.3) and its multiset
  support and unique-hyperedge recovery API.

## Source correspondence

* `1126.tex`, Section 2 (lines 173–227):
  Lemma 2.1 -> `not_isWeaklyReducible_iff_isStronglyConnected_digraph`,
  `isWeaklyIrreducible_iff_isStronglyConnected_digraph`;
  Lemma 2.2 -> `perron_frobenius_weaklyIrreducible`.
* `1126.tex`, Section 3 (lines 238–296):
  Equation (3.1) -> `SatisfiesGeomMeanCentralityEq`;
  Definition 3.1 (`s(H)`, lines 260–263) -> `cardinalitySet`, `lcmOrder`;
  Equation (3.3) -> `SatisfiesLiftedCentralityEq`;
  Example 3.2 (lines 272–283) -> `lcmOrder_eq_six_of_cardinalitySet_two_three_four`,
  `satisfiesGeomMeanCentralityEq_iff_two_three_four`,
  `satisfiesLiftedCentralityEq_iff_two_three_four`;
  Definition 3.3 -> `IsHyperedgeIndexSeq`, `adjacencyTensor`.
-/

public section

namespace Papers.arxiv_2604_19466

open Finset Hypergraph Hypermatrix Relation

/-! ### Section 2: Weak reducibility, associated digraphs, and Perron–Frobenius preliminaries -/

section TensorPreliminaries

/-- A `k`-th order tensor `A : Hypermatrix k V R` is *weakly reducible* if there exists a nonempty
proper subset `I ⊂ V` such that `A m = 0` whenever the first index `m 0` lies in `I` and at least
one remaining index `m j` (`1 ≤ j`) lies outside `I`. A tensor that is not weakly reducible is
weakly irreducible. -/
def IsWeaklyReducible {k : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix k V R) : Prop :=
  ∃ I : Set V, I.Nonempty ∧ I ≠ Set.univ ∧
    ∀ m : Fin k → V, (∃ h : 0 < k, m ⟨0, h⟩ ∈ I) →
      (∃ j : Fin k, 1 ≤ j.val ∧ m j ∉ I) → A m = 0

lemma isWeaklyReducible_def {k : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix k V R) :
    IsWeaklyReducible A =
      (∃ I : Set V, I.Nonempty ∧ I ≠ Set.univ ∧
        ∀ m : Fin k → V, (∃ h : 0 < k, m ⟨0, h⟩ ∈ I) →
          (∃ j : Fin k, 1 ≤ j.val ∧ m j ∉ I) → A m = 0) := by
  rfl

@[simp, grind =]
theorem isWeaklyReducible_iff {k : ℕ} {V R : Type*} [Zero R] {A : Hypermatrix k V R} :
    IsWeaklyReducible A ↔
      ∃ I : Set V, I.Nonempty ∧ I ≠ Set.univ ∧
        ∀ m : Fin k → V, (∃ h : 0 < k, m ⟨0, h⟩ ∈ I) →
          (∃ j : Fin k, 1 ≤ j.val ∧ m j ∉ I) → A m = 0 := by
  rfl

/-- Negated form of `IsWeaklyReducible`: every nonempty proper index subset `I ⊂ V` admits a
nonzero entry `A m ≠ 0` with head index in `I` and some tail index outside `I`. -/
theorem not_isWeaklyReducible_iff {k : ℕ} {V R : Type*} [Zero R] {A : Hypermatrix k V R} :
    ¬ IsWeaklyReducible A ↔
      ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
        ∃ m : Fin k → V, A m ≠ 0 ∧ (∃ h : 0 < k, m ⟨0, h⟩ ∈ I) ∧
          ∃ j : Fin k, 1 ≤ j.val ∧ m j ∉ I := by
  rw [isWeaklyReducible_iff]
  push Not
  refine forall_congr' fun I ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  refine exists_congr fun m ↦ ?_
  tauto

/-- On entrywise nonnegative tensors over a partial order, `¬ IsWeaklyReducible A` coincides with
`Hypermatrix.IsWeaklyIrreducible A`. -/
theorem not_isWeaklyReducible_iff_isWeaklyIrreducible {k : ℕ} {V R : Type*} [Zero R]
    [PartialOrder R] {A : Hypermatrix k V R} (hA : A.IsNonneg) :
    ¬ IsWeaklyReducible A ↔ A.IsWeaklyIrreducible := by
  rw [not_isWeaklyReducible_iff, Hypermatrix.isWeaklyIrreducible_iff]
  refine forall_congr' fun I ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  refine exists_congr fun m ↦ ?_
  have hpos : A m ≠ 0 ↔ 0 < A m := ⟨fun hne ↦ lt_of_le_of_ne (hA m) hne.symm, ne_of_gt⟩
  rw [hpos]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hh, ⟨j, _, hj⟩⟩ ↦ ⟨hh, ⟨j, hj⟩⟩, ?_⟩
  rintro ⟨⟨hk, hm0⟩, ⟨j, hj⟩⟩
  refine ⟨⟨hk, hm0⟩, ⟨j, ?_, hj⟩⟩
  by_contra hj0
  have hval : j.val = 0 := by omega
  have hjeq : j = ⟨0, hk⟩ := Fin.ext hval
  exact hj (hjeq ▸ hm0)

/-- A directed graph `D` is strongly connected if and only if there is a nonempty directed walk
(`Relation.TransGen D.Adj`) from `i` to `j` for every pair of distinct vertices `i ≠ j`. -/
theorem isStronglyConnected_iff_forall_ne_transGen {V : Type*} (D : Digraph V) :
    D.IsStronglyConnected ↔ ∀ i j : V, i ≠ j → TransGen D.Adj i j := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · rcases reflTransGen_iff_eq_or_transGen.mp (h i j) with rfl | htr
    · exact absurd rfl hij
    · exact htr
  · by_cases hij : i = j
    · exact hij ▸ ReflTransGen.refl
    · exact (h i j hij).to_reflTransGen

/-- **Associated digraph characterization of weak irreducibility** (Lemma 2.1, general
support form): an order-`k` tensor `A` over any scalar type with zero (including `ℝ` and `ℂ`,
without assuming entrywise nonnegativity) is weakly irreducible (`¬ IsWeaklyReducible A`) if and
only if its associated directed graph `A.digraph` is strongly connected. -/
theorem not_isWeaklyReducible_iff_isStronglyConnected_digraph {k : ℕ} {V R : Type*} [Zero R]
    (A : Hypermatrix k V R) :
    ¬ IsWeaklyReducible A ↔ A.digraph.IsStronglyConnected := by
  rw [not_isWeaklyReducible_iff]
  refine ⟨fun h ↦ Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun u v ↦ ?_,
    fun h I hne hnu ↦ ?_⟩
  · by_contra huv
    let I : Set V := {w : V | ReflTransGen A.digraph.Adj u w}
    have hne : I.Nonempty := ⟨u, ReflTransGen.refl⟩
    have hnu : I ≠ Set.univ := fun huniv ↦
      huv (by have hv : v ∈ I := huniv ▸ Set.mem_univ v; exact hv)
    obtain ⟨m, hm_ne, ⟨hk, hm0⟩, j, hj1, hjI⟩ := h I hne hnu
    have hadj : A.digraph.Adj (m ⟨0, hk⟩) (m j) :=
      (Hypermatrix.digraph_adj A _ _).mpr ⟨m, hm_ne, ⟨hk, rfl⟩, j, hj1, rfl⟩
    exact hjI (hm0.tail hadj)
  · obtain ⟨u, hu, v, hv, hadj⟩ := h.exists_adj_mem_notMem hne hnu
    obtain ⟨m, hm_ne, ⟨hk, rfl⟩, j, hj1, rfl⟩ := (Hypermatrix.digraph_adj A u v).mp hadj
    exact ⟨m, hm_ne, ⟨hk, hu⟩, j, hj1, hv⟩

/-- **Associated digraph characterization of weak irreducibility** (Lemma 2.1, nonnegative
form on `Hypermatrix.IsWeaklyIrreducible`): for a nonnegative real tensor `A` of order `2 ≤ k`, `A`
is weakly irreducible if and only if `A.digraph` is strongly connected. -/
theorem isWeaklyIrreducible_iff_isStronglyConnected_digraph {k : ℕ} {V : Type*} (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsNonneg) :
    A.IsWeaklyIrreducible ↔ A.digraph.IsStronglyConnected :=
  (Hypermatrix.isStronglyConnected_digraph_iff_isWeaklyIrreducible hk hA).symm

/-- **Perron–Frobenius theorem for nonnegative weakly irreducible tensors** (Lemma 2.2,
Friedland–Gaubert–Han): for a nonnegative weakly irreducible tensor `A : Hypermatrix k V ℝ` of
order `2 ≤ k` on a finite nonempty index type `V`, the spectral radius `A.spectralRadius` is an
eigenvalue of `A`, and there exists a strictly positive eigenvector `x ∈ posOrthant V`
corresponding to `A.spectralRadius` that is unique up to positive scalar multiples. -/
theorem perron_frobenius_weaklyIrreducible {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    A.IsEigenvalue A.spectralRadius ∧
      ∃ x ∈ posOrthant V, A.IsEigenvector A.spectralRadius x ∧
        ∀ y ∈ posOrthant V,
          (A.IsEigenvector A.spectralRadius y ↔ ∃ c : ℝ, 0 < c ∧ y = c • x) := by
  refine ⟨isEigenvalue_spectralRadius_of_isWeaklyIrreducible hk hA hIrr,
    perronEigenvector hk A, perronEigenvector_mem_posOrthant hk A,
    isEigenvector_perronEigenvector hk hA hIrr, fun y hy_pos ↦ ⟨?_, ?_⟩⟩
  · exact fun hy_eig ↦
      exists_pos_smul_perronEigenvector_of_isEigenvector_of_mem_posOrthant hk hA hIrr hy_pos hy_eig
  · rintro ⟨c, hc_pos, rfl⟩
    exact (isEigenvector_perronEigenvector hk hA hIrr).smul (by omega) hc_pos.ne'

end TensorPreliminaries

/-! ### Edge-complement vertex products `x^{e \ {i}}` -/

section EdgeComplementProd

variable {V : Type*}

/-- The product `x^{e \ {i}} := ∏_{j ∈ e \ {i}} x_j` over all vertices in `e` other than `i`. -/
noncomputable def edgeComplementProd (x : V → ℝ) (e : Finset V) (i : V) : ℝ := by
  classical exact ∏ j ∈ e.erase i, x j

lemma edgeComplementProd_def [DecidableEq V] (x : V → ℝ) (e : Finset V) (i : V) :
    edgeComplementProd x e i = ∏ j ∈ e.erase i, x j := by
  unfold edgeComplementProd
  congr!

theorem edgeComplementProd_nonneg {x : V → ℝ} (hx : ∀ j : V, 0 ≤ x j) (e : Finset V) (i : V) :
    0 ≤ edgeComplementProd x e i := by
  classical
  rw [edgeComplementProd_def]
  exact Finset.prod_nonneg fun j _ ↦ hx j

theorem edgeComplementProd_pos {x : V → ℝ} (hx : ∀ j : V, 0 < x j) (e : Finset V) (i : V) :
    0 < edgeComplementProd x e i := by
  classical
  rw [edgeComplementProd_def]
  exact Finset.prod_pos fun j _ ↦ hx j

theorem edgeComplementProd_pow (x : V → ℝ) (e : Finset V) (i : V) (d : ℕ) :
    edgeComplementProd (powVec d x) e i = (edgeComplementProd x e i) ^ d := by
  classical
  simp [edgeComplementProd_def, Finset.prod_pow]

theorem edgeComplementProd_smul {e : Finset V} {i : V} (hi : i ∈ e) (c : ℝ) (x : V → ℝ) :
    edgeComplementProd (c • x) e i = c ^ (#e - 1) * edgeComplementProd x e i := by
  classical
  rw [edgeComplementProd_def, edgeComplementProd_def]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem hi]

end EdgeComplementProd

/-! ### Section 2 & 3: Hypergraph cardinality slices, LCM order `s(H)`, and centrality equations -/

section HypergraphSlicesAndEquations

variable {V : Type*} [Fintype V]

/-- The finset `E_k` of all hyperedges of `H` having cardinality `k`. -/
noncomputable def edgesOfCard (H : Hypergraph V) (k : ℕ) : Finset (Finset V) :=
  H.edgeFinset.filter fun e ↦ #e = k

lemma edgesOfCard_def (H : Hypergraph V) (k : ℕ) :
    edgesOfCard H k = H.edgeFinset.filter fun e ↦ #e = k := by
  rfl

@[simp, grind =]
theorem mem_edgesOfCard {H : Hypergraph V} {k : ℕ} {e : Finset V} :
    e ∈ edgesOfCard H k ↔ (e : Set V) ∈ E(H) ∧ #e = k := by
  simp [edgesOfCard_def, Hypergraph.mem_edgeFinset]

/-- The finset `E_k(i)` of all `k`-cardinality hyperedges of `H` containing vertex `i`. -/
noncomputable def incEdgesOfCard (H : Hypergraph V) (k : ℕ) (i : V) : Finset (Finset V) :=
  (H.incEdgeFinset i).filter fun e ↦ #e = k

lemma incEdgesOfCard_def (H : Hypergraph V) (k : ℕ) (i : V) :
    incEdgesOfCard H k i = (H.incEdgeFinset i).filter fun e ↦ #e = k := by
  rfl

@[simp, grind =]
theorem mem_incEdgesOfCard {H : Hypergraph V} {k : ℕ} {i : V} {e : Finset V} :
    e ∈ incEdgesOfCard H k i ↔ (e : Set V) ∈ E(H) ∧ i ∈ e ∧ #e = k := by
  simp [incEdgesOfCard_def, Hypergraph.mem_incEdgeFinset, and_assoc]

theorem incEdgesOfCard_eq_filter_edgesOfCard (H : Hypergraph V) (k : ℕ) (i : V) :
    incEdgesOfCard H k i = by classical exact (edgesOfCard H k).filter fun e ↦ i ∈ e := by
  classical
  ext e
  simp only [mem_incEdgesOfCard, Finset.mem_filter, mem_edgesOfCard]
  tauto

theorem card_le_maxRank_of_mem_edgeFinset {H : Hypergraph V} {e : Finset V}
    (he : e ∈ H.edgeFinset) : #e ≤ H.maxRank := by
  have heE : (e : Set V) ∈ E(H) := Hypergraph.mem_edgeFinset.mp he
  have hfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  simpa [Set.ncard_coe_finset] using H.le_maxRank_of_mem hfin heE

/-- Disjoint decomposition of `∑ e ∈ H.incEdgeFinset i` across cardinality slices
`2 ≤ k ≤ H.maxRank` when every hyperedge has cardinality at least `2`. -/
theorem sum_incEdgeFinset_eq_sum_Icc_incEdgesOfCard {M : Type*} [AddCommMonoid M]
    {H : Hypergraph V} (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) (i : V) (f : Finset V → M) :
    ∑ e ∈ H.incEdgeFinset i, f e =
      ∑ k ∈ Finset.Icc 2 H.maxRank, ∑ e ∈ incEdgesOfCard H k i, f e := by
  classical
  have hbi : (Finset.Icc 2 H.maxRank).biUnion (fun k ↦ incEdgesOfCard H k i) =
      H.incEdgeFinset i := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_incEdgesOfCard,
      Hypergraph.mem_incEdgeFinset]
    refine ⟨fun ⟨_, _, ⟨heE, hi, _⟩⟩ ↦ ⟨heE, hi⟩, fun ⟨heE, hi⟩ ↦ ?_⟩
    refine ⟨#e, ⟨?_, ?_⟩, heE, hi, rfl⟩
    · simpa [Set.ncard_coe_finset] using h2 (e : Set V) heE
    · exact card_le_maxRank_of_mem_edgeFinset (Hypergraph.mem_edgeFinset.mpr heE)
  have hdisj : (Finset.Icc 2 H.maxRank : Set ℕ).PairwiseDisjoint
      (fun k ↦ incEdgesOfCard H k i) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (incEdgesOfCard H k₁ i) (incEdgesOfCard H k₂ i)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact hne ((mem_incEdgesOfCard.mp he₁).2.2.symm.trans (mem_incEdgesOfCard.mp he₂).2.2)
  rw [← hbi, Finset.sum_biUnion hdisj]

/-- **Geometric-mean hypergraph centrality equation** (Equation (3.1)):
`x_i = (1 / λ) ∑_{k = 2}^{rank(H)} ∑_{e ∈ E_k(i)} (x^{e \ {i}})^{1 / (k - 1)}` for all `i : V`. -/
def SatisfiesGeomMeanCentralityEq (H : Hypergraph V) (lam : ℝ) (x : V → ℝ) : Prop :=
  ∀ i : V,
    x i = (1 / lam) *
      ∑ k ∈ Finset.Icc 2 H.maxRank,
        ∑ e ∈ incEdgesOfCard H k i, (edgeComplementProd x e i) ^ (1 / ((k - 1 : ℕ) : ℝ))

lemma satisfiesGeomMeanCentralityEq_def (H : Hypergraph V) (lam : ℝ) (x : V → ℝ) :
    SatisfiesGeomMeanCentralityEq H lam x =
      (∀ i : V,
        x i = (1 / lam) *
          ∑ k ∈ Finset.Icc 2 H.maxRank,
            ∑ e ∈ incEdgesOfCard H k i, (edgeComplementProd x e i) ^ (1 / ((k - 1 : ℕ) : ℝ))) := by
  rfl

@[simp]
theorem satisfiesGeomMeanCentralityEq_iff {H : Hypergraph V} {lam : ℝ} {x : V → ℝ} :
    SatisfiesGeomMeanCentralityEq H lam x ↔
      ∀ i : V,
        x i = (1 / lam) *
          ∑ k ∈ Finset.Icc 2 H.maxRank,
            ∑ e ∈ incEdgesOfCard H k i, (edgeComplementProd x e i) ^ (1 / ((k - 1 : ℕ) : ℝ)) := by
  rfl

/-- The *cardinality set* of a hypergraph `H`: the finset of distinct cardinalities `#e` of all
hyperedges `e ∈ E(H)`. -/
noncomputable def cardinalitySet (H : Hypergraph V) : Finset ℕ :=
  H.edgeFinset.image Finset.card

lemma cardinalitySet_def (H : Hypergraph V) :
    cardinalitySet H = H.edgeFinset.image Finset.card := by
  rfl

@[simp, grind =]
theorem mem_cardinalitySet {H : Hypergraph V} {k : ℕ} :
    k ∈ cardinalitySet H ↔ ∃ e ∈ H.edgeFinset, #e = k := by
  simp [cardinalitySet_def]

theorem card_mem_cardinalitySet {H : Hypergraph V} {e : Finset V} (he : e ∈ H.edgeFinset) :
    #e ∈ cardinalitySet H :=
  mem_cardinalitySet.mpr ⟨e, he, rfl⟩

theorem incEdgesOfCard_eq_empty_of_notMem_cardinalitySet {H : Hypergraph V} {k : ℕ}
    (hk : k ∉ cardinalitySet H) (i : V) : incEdgesOfCard H k i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases mem_incEdgesOfCard.mp he with ⟨heE, -, rfl⟩
  exact hk (card_mem_cardinalitySet (Hypergraph.mem_edgeFinset.mpr heE))

@[simp]
theorem cardinalitySet_eq_empty_iff {H : Hypergraph V} :
    cardinalitySet H = ∅ ↔ E(H) = ∅ := by
  rw [cardinalitySet_def, Finset.image_eq_empty, Finset.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h s hs ↦ ?_, fun h e he ↦ h (e : Set V) (Hypergraph.mem_edgeFinset.mp he)⟩
  have hsf : s.Finite := Set.toFinite s
  exact h hsf.toFinset (Hypergraph.mem_edgeFinset.mpr (by simpa using hs))

theorem cardinalitySet_of_isUniform {H : Hypergraph V} {r : ℕ} (hU : H.IsUniform r)
    (hE : E(H).Nonempty) : cardinalitySet H = {r} := by
  ext k
  simp only [mem_cardinalitySet, Finset.mem_singleton]
  refine ⟨fun ⟨e, he, hk⟩ ↦ hk ▸ hU.card_eq_of_mem_edgeFinset he, ?_⟩
  rintro rfl
  obtain ⟨s, hs⟩ := hE
  have hsf : s.Finite := Set.toFinite s
  have hmem : hsf.toFinset ∈ H.edgeFinset := Hypergraph.mem_edgeFinset.mpr (by simpa using hs)
  exact ⟨hsf.toFinset, hmem, hU.card_eq_of_mem_edgeFinset hmem⟩

theorem maxRank_eq_sup_cardinalitySet (H : Hypergraph V) :
    H.maxRank = (cardinalitySet H).sup id := by
  apply le_antisymm
  · rw [Hypergraph.maxRank_def]
    refine csSup_le' ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsf : s.Finite := Set.toFinite s
    have hmem : s.ncard ∈ cardinalitySet H := by
      rw [Set.ncard_eq_toFinset_card s hsf]
      exact card_mem_cardinalitySet (Hypergraph.mem_edgeFinset.mpr (by simpa using hs))
    exact Finset.le_sup (f := id) hmem
  · refine Finset.sup_le fun k hk ↦ ?_
    obtain ⟨e, he, rfl⟩ := mem_cardinalitySet.mp hk
    exact card_le_maxRank_of_mem_edgeFinset he

/-- **LCM exponent `s(H)`** (Section 3, Definition 3.1): for a hypergraph `H` with cardinality set
`{l_1, …, l_r}`, `s(H) = lcm(l_1 - 1, …, l_r - 1)`. -/
noncomputable def lcmOrder (H : Hypergraph V) : ℕ :=
  (cardinalitySet H).lcm fun l ↦ l - 1

lemma lcmOrder_def (H : Hypergraph V) :
    lcmOrder H = (cardinalitySet H).lcm fun l ↦ l - 1 := by
  rfl

theorem dvd_lcmOrder_of_mem_cardinalitySet {H : Hypergraph V} {k : ℕ}
    (hk : k ∈ cardinalitySet H) : k - 1 ∣ lcmOrder H :=
  Finset.dvd_lcm hk

theorem dvd_lcmOrder_of_mem_edgeFinset {H : Hypergraph V} {e : Finset V}
    (he : e ∈ H.edgeFinset) : #e - 1 ∣ lcmOrder H :=
  dvd_lcmOrder_of_mem_cardinalitySet (card_mem_cardinalitySet he)

/-- Whenever every hyperedge of `H` has cardinality at least `2`, `1 ≤ lcmOrder H` (including when
`E(H) = ∅`, where `Finset.lcm ∅ _ = 1`). -/
theorem one_le_lcmOrder {H : Hypergraph V} (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    1 ≤ lcmOrder H := by
  have hne : lcmOrder H ≠ 0 := by
    rw [lcmOrder_def, Finset.lcm_ne_zero_iff]
    intro k hk
    obtain ⟨e, he, rfl⟩ := mem_cardinalitySet.mp hk
    have hcard : 2 ≤ #e := by
      simpa [Set.ncard_coe_finset] using h2 (e : Set V) (Hypergraph.mem_edgeFinset.mp he)
    omega
  omega

/-- Hence the adjacency tensor order `lcmOrder H + 1` is at least `2` whenever all hyperedges have
size at least `2`. -/
theorem two_le_lcmOrder_succ {H : Hypergraph V} (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    2 ≤ lcmOrder H + 1 := by
  have h1 := one_le_lcmOrder h2
  omega

/-- For an `r`-uniform hypergraph `H` with `E(H).Nonempty`, `s(H) = r - 1`. -/
theorem lcmOrder_of_isUniform {H : Hypergraph V} {r : ℕ} (hU : H.IsUniform r)
    (hE : E(H).Nonempty) : lcmOrder H = r - 1 := by
  rw [lcmOrder_def, cardinalitySet_of_isUniform hU hE, Finset.lcm_singleton, normalize_eq]

/-- For any `2`-uniform hypergraph `H` (possibly edgeless), `s(H) = 1`. -/
theorem lcmOrder_of_isUniform_two {H : Hypergraph V} (hU : H.IsUniform 2) :
    lcmOrder H = 1 := by
  rcases E(H).eq_empty_or_nonempty with hemp | hne
  · rw [lcmOrder_def, cardinalitySet_eq_empty_iff.mpr hemp, Finset.lcm_empty]
  · simpa using lcmOrder_of_isUniform hU hne

/-- **Polynomial-lifted hypergraph centrality equation** (Equation (3.3)): setting `s = s(H)` and
`y_i = x_i^{1 / s}`,
`y_i^s = (1 / λ) ∑_{k = 2}^{rank(H)} ∑_{e ∈ E_k(i)} (y^{e \ {i}})^{s / (k - 1)}`. -/
def SatisfiesLiftedCentralityEq (H : Hypergraph V) (lam : ℝ) (y : V → ℝ) : Prop :=
  ∀ i : V,
    y i ^ lcmOrder H = (1 / lam) *
      ∑ k ∈ Finset.Icc 2 H.maxRank,
        ∑ e ∈ incEdgesOfCard H k i,
          (edgeComplementProd y e i) ^ (lcmOrder H / (k - 1))

lemma satisfiesLiftedCentralityEq_def (H : Hypergraph V) (lam : ℝ) (y : V → ℝ) :
    SatisfiesLiftedCentralityEq H lam y =
      (∀ i : V,
        y i ^ lcmOrder H = (1 / lam) *
          ∑ k ∈ Finset.Icc 2 H.maxRank,
            ∑ e ∈ incEdgesOfCard H k i,
              (edgeComplementProd y e i) ^ (lcmOrder H / (k - 1))) := by
  rfl

@[simp]
theorem satisfiesLiftedCentralityEq_iff {H : Hypergraph V} {lam : ℝ} {y : V → ℝ} :
    SatisfiesLiftedCentralityEq H lam y ↔
      ∀ i : V,
        y i ^ lcmOrder H = (1 / lam) *
          ∑ k ∈ Finset.Icc 2 H.maxRank,
            ∑ e ∈ incEdgesOfCard H k i,
              (edgeComplementProd y e i) ^ (lcmOrder H / (k - 1)) := by
  rfl

/-- **Example 3.2 (`s(H) = 6`)**: for any hypergraph `H` with cardinality set `{2, 3, 4}`, we have
`H.maxRank = 4` and `s(H) = lcm(1, 2, 3) = 6`. -/
theorem lcmOrder_eq_six_of_cardinalitySet_two_three_four {H : Hypergraph V}
    (hcard : cardinalitySet H = {2, 3, 4}) :
    H.maxRank = 4 ∧ lcmOrder H = 6 := by
  refine ⟨?_, ?_⟩
  · rw [maxRank_eq_sup_cardinalitySet, hcard]
    decide
  · rw [lcmOrder_def, hcard]
    decide

/-- **Example 3.2 (Equation (3.1) specialization)**: when `cardinalitySet H = {2, 3, 4}`,
Equation (3.1) expands into the `E_2(i)`, `E_3(i)`, and `E_4(i)` sums with exponents `1`,
`1/2` (`√·`), and `1/3` (`∛·`). -/
theorem satisfiesGeomMeanCentralityEq_iff_two_three_four {H : Hypergraph V}
    (hcard : cardinalitySet H = {2, 3, 4}) (lam : ℝ) (x : V → ℝ) :
    SatisfiesGeomMeanCentralityEq H lam x ↔
      ∀ i : V,
        x i =
          (1 / lam) * (∑ e ∈ incEdgesOfCard H 2 i, edgeComplementProd x e i) +
          (1 / lam) * (∑ e ∈ incEdgesOfCard H 3 i, Real.sqrt (edgeComplementProd x e i)) +
          (1 / lam) * (∑ e ∈ incEdgesOfCard H 4 i, (edgeComplementProd x e i) ^ ((1 : ℝ) / 3)) := by
  have hm : H.maxRank = 4 := (lcmOrder_eq_six_of_cardinalitySet_two_three_four hcard).1
  have hIcc : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
  rw [satisfiesGeomMeanCentralityEq_iff, hm, hIcc]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h2 : ∀ e ∈ incEdgesOfCard H 2 i,
      (edgeComplementProd x e i) ^ (1 / ((2 - 1 : ℕ) : ℝ)) = edgeComplementProd x e i := by
    intro e _; norm_num
  have h3 : ∀ e ∈ incEdgesOfCard H 3 i,
      (edgeComplementProd x e i) ^ (1 / ((3 - 1 : ℕ) : ℝ)) =
        Real.sqrt (edgeComplementProd x e i) := by
    intro e _
    rw [Real.sqrt_eq_rpow]
    norm_num
  have h4 : ∀ e ∈ incEdgesOfCard H 4 i,
      (edgeComplementProd x e i) ^ (1 / ((4 - 1 : ℕ) : ℝ)) =
        (edgeComplementProd x e i) ^ ((1 : ℝ) / 3) := by
    intro e _; norm_num
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_congr rfl h4]
  ring_nf

/-- **Example 3.2 (Equation (3.3) specialization)**: when `cardinalitySet H = {2, 3, 4}`,
Equation (3.3) expands into `y_i^6` equal to `(1 / λ)` times the `E_2(i)`, `E_3(i)`, and
`E_4(i)` sums with integer exponents `6`, `3`, and `2`. -/
theorem satisfiesLiftedCentralityEq_iff_two_three_four {H : Hypergraph V}
    (hcard : cardinalitySet H = {2, 3, 4}) (lam : ℝ) (y : V → ℝ) :
    SatisfiesLiftedCentralityEq H lam y ↔
      ∀ i : V,
        y i ^ 6 =
          (1 / lam) * (∑ e ∈ incEdgesOfCard H 2 i, (edgeComplementProd y e i) ^ 6) +
          (1 / lam) * (∑ e ∈ incEdgesOfCard H 3 i, (edgeComplementProd y e i) ^ 3) +
          (1 / lam) * (∑ e ∈ incEdgesOfCard H 4 i, (edgeComplementProd y e i) ^ 2) := by
  obtain ⟨hm, hs⟩ := lcmOrder_eq_six_of_cardinalitySet_two_three_four hcard
  have hIcc : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
  rw [satisfiesLiftedCentralityEq_iff, hm, hs, hIcc]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  ring_nf

end HypergraphSlicesAndEquations

/-! ### Section 3: Hypergraph adjacency tensor `𝒜_H` (Definition 3.3) -/

section AdjacencyTensor

variable {V : Type*} [Fintype V]

/-- Index-sequence incidence condition in Definition 3.3: `e` is a hyperedge of `H` of
cardinality `#e ≥ 2`, `m 0 ∈ e`, and the tail multiset `{m 1, …, m s}` contains every vertex of
`e \ {m 0}` with multiplicity `s(H) / (#e - 1)` (and no other vertices). -/
def IsHyperedgeIndexSeq (H : Hypergraph V) (e : Finset V)
    (m : Fin (lcmOrder H + 1) → V) : Prop := by
  classical
  exact e ∈ H.edgeFinset ∧ 2 ≤ #e ∧ m 0 ∈ e ∧
    Finset.univ.val.map (Fin.tail m) = (lcmOrder H / (#e - 1)) • (e.erase (m 0)).val

lemma isHyperedgeIndexSeq_def [DecidableEq V] (H : Hypergraph V) (e : Finset V)
    (m : Fin (lcmOrder H + 1) → V) :
    IsHyperedgeIndexSeq H e m ↔
      e ∈ H.edgeFinset ∧ 2 ≤ #e ∧ m 0 ∈ e ∧
        Finset.univ.val.map (Fin.tail m) = (lcmOrder H / (#e - 1)) • (e.erase (m 0)).val := by
  unfold IsHyperedgeIndexSeq
  congr!

/-- Whenever `1 ≤ lcmOrder H`, any hyperedge `e` witnessing `IsHyperedgeIndexSeq H e m` is uniquely
determined by `m` as the image finset of `m`. -/
theorem eq_image_of_isHyperedgeIndexSeq [DecidableEq V] {H : Hypergraph V}
    (hs : 1 ≤ lcmOrder H) {e : Finset V} {m : Fin (lcmOrder H + 1) → V}
    (hm : IsHyperedgeIndexSeq H e m) : e = Finset.univ.image m := by
  rcases (isHyperedgeIndexSeq_def H e m).mp hm with ⟨he, h2, hm0, hms⟩
  have hdvd : #e - 1 ∣ lcmOrder H := dvd_lcmOrder_of_mem_edgeFinset he
  have hq : 1 ≤ lcmOrder H / (#e - 1) := by
    have hpos : 0 < lcmOrder H / (#e - 1) :=
      Nat.div_pos (Nat.le_of_dvd hs hdvd) (by omega)
    omega
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hv
    by_cases hvm0 : v = m 0
    · exact ⟨0, hvm0.symm⟩
    · have hver : v ∈ (e.erase (m 0)).val := Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨hvm0, hv⟩)
      have hmem_nsmul : v ∈ (lcmOrder H / (#e - 1)) • (e.erase (m 0)).val :=
        Multiset.mem_nsmul.mpr ⟨by omega, hver⟩
      rw [← hms, Multiset.mem_map] at hmem_nsmul
      obtain ⟨j, -, rfl⟩ := hmem_nsmul
      exact ⟨j.succ, rfl⟩
  · rintro ⟨idx, rfl⟩
    refine Fin.cases hm0 (fun j ↦ ?_) idx
    have hmem : Fin.tail m j ∈ Finset.univ.val.map (Fin.tail m) :=
      Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [hms, Multiset.mem_nsmul] at hmem
    exact Finset.erase_subset (m 0) e (Finset.mem_val.mp hmem.2)

/-- **Adjacency tensor `𝒜_H` of a general hypergraph** (Definition 3.3): an order
`s(H) + 1` tensor on `V` whose entry at `m = (i_1, …, i_{s+1})` equals
`((s / (k - 1))!)^{k - 1} / s!` when `m` satisfies `IsHyperedgeIndexSeq H e m` for a hyperedge `e`
of cardinality `k = #e`, and `0` otherwise. -/
noncomputable def adjacencyTensor (H : Hypergraph V) : Hypermatrix (lcmOrder H + 1) V ℝ :=
  fun m ↦ by
    classical
    let e : Finset V := Finset.univ.image m
    exact if IsHyperedgeIndexSeq H e m then
      (((lcmOrder H / (#e - 1)).factorial : ℝ) ^ (#e - 1)) / ((lcmOrder H).factorial : ℝ)
    else 0

lemma adjacencyTensor_def (H : Hypergraph V) (m : Fin (lcmOrder H + 1) → V) :
    adjacencyTensor H m =
      by
        classical
        let e : Finset V := Finset.univ.image m
        exact if IsHyperedgeIndexSeq H e m then
          (((lcmOrder H / (#e - 1)).factorial : ℝ) ^ (#e - 1)) / ((lcmOrder H).factorial : ℝ)
        else 0 := by
  rfl

/-- Entry value of `adjacencyTensor H` on an index sequence witnessing
`IsHyperedgeIndexSeq H e m`. -/
theorem adjacencyTensor_eq_of_isHyperedgeIndexSeq {H : Hypergraph V}
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) {e : Finset V} {m : Fin (lcmOrder H + 1) → V}
    (hm : IsHyperedgeIndexSeq H e m) :
    adjacencyTensor H m =
      (((lcmOrder H / (#e - 1)).factorial : ℝ) ^ (#e - 1)) / ((lcmOrder H).factorial : ℝ) := by
  classical
  have heq : e = Finset.univ.image m := eq_image_of_isHyperedgeIndexSeq (one_le_lcmOrder h2) hm
  subst heq
  simp [adjacencyTensor_def, hm]

/-- Entry value of `adjacencyTensor H` is `0` when no hyperedge witnesses `IsHyperedgeIndexSeq`. -/
theorem adjacencyTensor_eq_zero_of_not_exists {H : Hypergraph V} {m : Fin (lcmOrder H + 1) → V}
    (hm : ¬ ∃ e : Finset V, IsHyperedgeIndexSeq H e m) : adjacencyTensor H m = 0 := by
  classical
  have hnot : ¬ IsHyperedgeIndexSeq H (Finset.univ.image m) m := fun h ↦ hm ⟨_, h⟩
  simp [adjacencyTensor_def, hnot]

/-- Every entry of `adjacencyTensor H` is nonnegative. -/
theorem isNonneg_adjacencyTensor (H : Hypergraph V) : (adjacencyTensor H).IsNonneg := by
  classical
  intro m
  rw [adjacencyTensor_def]
  by_cases h : IsHyperedgeIndexSeq H (Finset.univ.image m) m
  · simp only [h, ↓reduceIte]
    positivity
  · simp [h]

/-- Strict positivity characterization of `adjacencyTensor H m` when all hyperedges have size at
least `2`. -/
theorem adjacencyTensor_pos_iff {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    (m : Fin (lcmOrder H + 1) → V) :
    0 < adjacencyTensor H m ↔ ∃ e : Finset V, IsHyperedgeIndexSeq H e m := by
  refine ⟨fun hpos ↦ ?_, fun ⟨e, hm⟩ ↦ ?_⟩
  · by_contra hno
    rw [adjacencyTensor_eq_zero_of_not_exists hno] at hpos
    exact lt_irrefl 0 hpos
  · rw [adjacencyTensor_eq_of_isHyperedgeIndexSeq h2 hm]
    positivity

theorem adjacencyTensor_ne_zero_iff {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    (m : Fin (lcmOrder H + 1) → V) :
    adjacencyTensor H m ≠ 0 ↔ ∃ e : Finset V, IsHyperedgeIndexSeq H e m := by
  rw [← adjacencyTensor_pos_iff h2]
  exact ⟨fun hne ↦ lt_of_le_of_ne (isNonneg_adjacencyTensor H m) hne.symm, ne_of_gt⟩

end AdjacencyTensor

end Papers.arxiv_2604_19466
