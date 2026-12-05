module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Brown, Istvan Miklos,
   "Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality", arXiv:2606.08523 (v1),
   https://arxiv.org/abs/2606.08523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Papers.arxiv_2606_08523.Defs

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card

/-!
# Hyperedge Types, Factor Subhypergraphs, and Degree-Class Spectra

This module formalizes hyperedge types relative to compressed degree classes, factor
decompositions, spectrum vectors, degree-class incidence sums, and type capacities under standard
Lean axioms:

1. **Hyperedge types and type count**: defines `edgeTypes k t`, `EdgeType k t`, and
   `edgeType classes e`, proves entrywise upper bounds (`le_of_mem_edgeTypes`), proves the
   stars-and-bars count `card_edgeTypes_eq_choose` (`#(edgeTypes k t) = (t + k - 1).choose (k - 1)`
   for `1 ≤ k`) together with `card_edgeTypes_zero_left`, and proves `sum_edgeType_eq_card` and
   `edgeType_mem_edgeTypes`.
2. **Factor subhypergraphs and spectrum vector**: defines `factor classes H x` and
   `spectrum classes H x`, proves pairwise disjointness across distinct types and the factor
   decomposition `biUnion_factor_edges`, and proves `sum_spectrum_eq_card_edges`.
3. **Degree-class incidence identity**: proves `sum_edgeType_mul_spectrum_eq_sum_degree` by
   double-counting incidences between `H.edges` and `degreeClassFinset classes i`, and derives
   the prescribed-degree specialization `sum_edgeType_mul_spectrum_eq_mul_of_degree_eq`.
4. **Type capacities and feasible single-type realizations**: defines `typeCapacity` and
   `allEdgesOfType`, proves `#(allEdgesOfType classes x) = typeCapacity classes x` via an
   explicit slice bijection with `Fintype.piFinset`, deduces `spectrum_le_typeCapacity`, and
   proves `exists_uniformHypergraph_of_type_card` (along with its `ℤ` variant
   `exists_uniformHypergraph_of_type_card_int`).

## Main declarations

- `Papers.arxiv_2606_08523.edgeTypes`, `EdgeType`, `card_edgeTypes_eq_choose`, `edgeType`
- `Papers.arxiv_2606_08523.factor`, `biUnion_factor_edges`
- `Papers.arxiv_2606_08523.spectrum`, `sum_spectrum_eq_card_edges`
- `Papers.arxiv_2606_08523.sum_edgeType_mul_spectrum_eq_sum_degree`,
  `sum_edgeType_mul_spectrum_eq_mul_of_degree_eq`
- `Papers.arxiv_2606_08523.typeCapacity`, `allEdgesOfType`, `card_allEdgesOfType`,
  `spectrum_le_typeCapacity`, `exists_uniformHypergraph_of_type_card`,
  `exists_uniformHypergraph_of_type_card_int`

## Source correspondence

- `sn-article.tex` (`arXiv:2606.08523v1`, Section 3,
  lines 370–444):
  - Definition 7 & type count (`sn-article.tex:377–387`): `edgeTypes`, `EdgeType`,
    `card_edgeTypes_eq_choose`, `edgeType`, `sum_edgeType_eq_card`, `edgeType_mem_edgeTypes`.
  - Definition 8 (`sn-article.tex:389–393`): `factor`, `disjoint_factor_edges`,
    `biUnion_factor_edges`.
  - Definition 9 (`sn-article.tex:396–402`): `spectrum`, `sum_spectrum_eq_card_edges`.
  - Proposition 2 & equation (`\label{prop:spectrum_degrees}`,
    `sn-article.tex:406–423`): `sum_edgeType_mul_spectrum_eq_sum_degree`,
    `sum_edgeType_mul_spectrum_eq_mul_of_degree_eq`.
  - Lemma 3 (`\label{lem:feasible_sizes}`, `sn-article.tex:427–443`): `typeCapacity`,
    `allEdgesOfType`, `card_allEdgesOfType`, `spectrum_le_typeCapacity`,
    `exists_uniformHypergraph_of_type_card`, `exists_uniformHypergraph_of_type_card_int`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08523

open Finset

/-! ### Hyperedge types and stars-and-bars cardinality -/

/-- Finset `𝒯` of all `k`-class hyperedge types of uniformity `t`, modeled as finitely supported
vectors `x : Fin k →₀ ℕ` whose entries sum to `t`. -/
def edgeTypes (k t : ℕ) : Finset (Fin k →₀ ℕ) :=
  (Finset.univ : Finset (Fin k)).finsuppAntidiag t

/-- Definitional unfolding of `edgeTypes`. -/
theorem edgeTypes_def (k t : ℕ) :
    edgeTypes k t = (Finset.univ : Finset (Fin k)).finsuppAntidiag t := by rfl

@[simp, grind =]
theorem mem_edgeTypes_iff {k t : ℕ} {x : Fin k →₀ ℕ} :
    x ∈ edgeTypes k t ↔ ∑ i : Fin k, x i = t := by
  rw [edgeTypes_def, Finset.mem_finsuppAntidiag]
  simp

/-- Subtype of `k`-class hyperedge types of uniformity `t`. -/
abbrev EdgeType (k t : ℕ) : Type :=
  {x : Fin k →₀ ℕ // x ∈ edgeTypes k t}

/-- Every coordinate of a hyperedge type `x ∈ edgeTypes k t` is bounded above by `t`. -/
theorem le_of_mem_edgeTypes {k t : ℕ} {x : Fin k →₀ ℕ} (hx : x ∈ edgeTypes k t) :
    ∀ i : Fin k, x i ≤ t := by
  intro i
  rw [← mem_edgeTypes_iff.mp hx]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- For `1 ≤ k`, the number of hyperedge types in `edgeTypes k t` equals
`(t + k - 1).choose (k - 1)`. -/
theorem card_edgeTypes_eq_choose {k t : ℕ} (hk : 1 ≤ k) :
    #(edgeTypes k t) = (t + k - 1).choose (k - 1) := by
  have hsym : Fintype.card (EdgeType k t) = Fintype.card (Sym (Fin k) t) := by
    let e₁ : EdgeType k t ≃ Sym (Finset.univ : Finset (Fin k)) t :=
      (Finset.univ : Finset (Fin k)).finsuppAntidiagEquiv t
    let e₂ : {i : Fin k // i ∈ (Finset.univ : Finset (Fin k))} ≃ Fin k :=
      ⟨Subtype.val, fun i ↦ ⟨i, mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Fintype.card_congr (e₁.trans (Sym.equivCongr e₂))
  have hcard : #(edgeTypes k t) = Fintype.card (Sym (Fin k) t) := by
    rwa [Fintype.card_coe] at hsym
  rw [hcard, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hadd1 : k + t - 1 = t + (k - 1) := by omega
  have hadd2 : t + k - 1 = t + (k - 1) := by omega
  rw [hadd1, hadd2]
  exact Nat.choose_symm_add

/-- Boundary case `k = 0`: `edgeTypes 0 t` has cardinality `1` when `t = 0` and `0` otherwise. -/
theorem card_edgeTypes_zero_left (t : ℕ) :
    #(edgeTypes 0 t) = if t = 0 then 1 else 0 := by
  rw [edgeTypes_def, univ_eq_empty, Finset.finsuppAntidiag_empty]
  split_ifs <;> simp

/-- Type vector `x = (|e ∩ V₁|, ..., |e ∩ Vₖ|)` of a vertex subset `e ⊆ ClassVertex classes`
with respect to the degree classes `degreeClassFinset classes i`. -/
noncomputable def edgeType (classes : List (ℕ × ℕ)) (e : Finset (ClassVertex classes)) :
    Fin classes.length →₀ ℕ :=
  Finsupp.onFinset Finset.univ
    (fun i ↦ #(e ∩ degreeClassFinset classes i))
    (fun i _ ↦ mem_univ i)

/-- Definitional unfolding of `edgeType`. -/
theorem edgeType_def (classes : List (ℕ × ℕ)) (e : Finset (ClassVertex classes)) :
    edgeType classes e =
      Finsupp.onFinset Finset.univ
        (fun i ↦ #(e ∩ degreeClassFinset classes i))
        (fun i _ ↦ mem_univ i) := by rfl

@[simp, grind =]
theorem edgeType_apply (classes : List (ℕ × ℕ)) (e : Finset (ClassVertex classes))
    (i : Fin classes.length) :
    edgeType classes e i = #(e ∩ degreeClassFinset classes i) := by
  rw [edgeType_def, Finsupp.onFinset_apply]

private lemma biUnion_inter_degreeClassFinset (classes : List (ℕ × ℕ))
    (e : Finset (ClassVertex classes)) :
    (Finset.univ : Finset (Fin classes.length)).biUnion
      (fun i ↦ e ∩ degreeClassFinset classes i) = e := by
  ext v
  simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_degreeClassFinset_iff]
  exact ⟨fun ⟨_, hve, _⟩ ↦ hve, fun hve ↦ ⟨v.1, hve, rfl⟩⟩

private lemma pairwiseDisjoint_inter_degreeClassFinset (classes : List (ℕ × ℕ))
    (e : Finset (ClassVertex classes)) :
    (↑(Finset.univ : Finset (Fin classes.length)) : Set (Fin classes.length)).PairwiseDisjoint
      (fun i ↦ e ∩ degreeClassFinset classes i) := by
  intro i _ j _ hij
  exact (disjoint_degreeClassFinset hij).mono inter_subset_right inter_subset_right

/-- The coordinates of `edgeType classes e` sum to `#e`. -/
theorem sum_edgeType_eq_card (classes : List (ℕ × ℕ)) (e : Finset (ClassVertex classes)) :
    ∑ i : Fin classes.length, edgeType classes e i = #e := by
  simp only [edgeType_apply]
  rw [← card_biUnion (pairwiseDisjoint_inter_degreeClassFinset classes e),
    biUnion_inter_degreeClassFinset]

/-- Every hyperedge `e ∈ H.edges` of a `t`-uniform hypergraph `H` on `ClassVertex classes` has
type `edgeType classes e ∈ edgeTypes classes.length t`. -/
theorem edgeType_mem_edgeTypes {t : ℕ} {classes : List (ℕ × ℕ)}
    {H : TauCeti.UniformHypergraph t (ClassVertex classes)}
    {e : Finset (ClassVertex classes)} (he : e ∈ H.edges) :
    edgeType classes e ∈ edgeTypes classes.length t := by
  rw [mem_edgeTypes_iff, sum_edgeType_eq_card]
  exact H.edge_card e he

/-! ### Factor subhypergraphs and spectrum vector -/

/-- The `t`-uniform factor subhypergraph of `H` consisting of all hyperedges of `H` having type
`x`. -/
noncomputable def factor {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (x : Fin classes.length →₀ ℕ) :
    TauCeti.UniformHypergraph t (ClassVertex classes) where
  edges := H.edges.filter (fun e ↦ edgeType classes e = x)
  edge_card e he := H.edge_card e (mem_filter.mp he).1

/-- Definitional unfolding of `factor`. -/
theorem factor_def {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (x : Fin classes.length →₀ ℕ) :
    factor classes H x =
      ⟨H.edges.filter (fun e ↦ edgeType classes e = x),
        fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩ := by rfl

/-- The hyperedge finset of `factor classes H x` is `H.edges.filter (edgeType classes · = x)`. -/
theorem edges_factor {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (x : Fin classes.length →₀ ℕ) :
    (factor classes H x).edges = H.edges.filter (fun e ↦ edgeType classes e = x) := by rfl

@[simp, grind =]
theorem mem_factor_edges_iff {t : ℕ} {classes : List (ℕ × ℕ)}
    {H : TauCeti.UniformHypergraph t (ClassVertex classes)}
    {x : Fin classes.length →₀ ℕ} {e : Finset (ClassVertex classes)} :
    e ∈ (factor classes H x).edges ↔ e ∈ H.edges ∧ edgeType classes e = x := by
  rw [edges_factor, mem_filter]

/-- Factor subhypergraphs associated to distinct types have disjoint hyperedge sets. -/
theorem disjoint_factor_edges {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    {x x' : Fin classes.length →₀ ℕ} (hxx' : x ≠ x') :
    Disjoint (factor classes H x).edges (factor classes H x').edges := by
  rw [disjoint_left]
  intro e hx hx'
  exact hxx' ((mem_factor_edges_iff.mp hx).2.symm.trans (mem_factor_edges_iff.mp hx').2)

/-- Pairwise disjointness of `(factor classes H x).edges` across `edgeTypes classes.length t`. -/
theorem pairwiseDisjoint_factor_edges {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes)) :
    (↑(edgeTypes classes.length t) : Set (Fin classes.length →₀ ℕ)).PairwiseDisjoint
      (fun x ↦ (factor classes H x).edges) :=
  fun _ _ _ _ hne ↦ disjoint_factor_edges classes H hne

/-- The hyperedge sets of `factor classes H x` for `x ∈ edgeTypes classes.length t` partition
`H.edges`. -/
theorem biUnion_factor_edges {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes)) :
    (edgeTypes classes.length t).biUnion (fun x ↦ (factor classes H x).edges) = H.edges := by
  ext e
  simp only [mem_biUnion, mem_factor_edges_iff]
  exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨edgeType classes e, edgeType_mem_edgeTypes he, he, rfl⟩⟩

/-- Spectrum vector `y_x = #(factor classes H x).edges` counting hyperedges of `H` of each type
`x`. -/
noncomputable def spectrum {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (x : Fin classes.length →₀ ℕ) : ℕ :=
  #(factor classes H x).edges

/-- Unapplied definitional unfolding of `spectrum`. -/
theorem spectrum_def {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes)) :
    spectrum classes H = fun x ↦ #(factor classes H x).edges := by rfl

@[simp, grind =]
theorem spectrum_apply {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (x : Fin classes.length →₀ ℕ) :
    spectrum classes H x = #(factor classes H x).edges := by rfl

/-- Summing `spectrum classes H x` over `edgeTypes classes.length t` recovers `#H.edges`. -/
theorem sum_spectrum_eq_card_edges {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes)) :
    ∑ x ∈ edgeTypes classes.length t, spectrum classes H x = #H.edges := by
  rw [← biUnion_factor_edges classes H, card_biUnion (pairwiseDisjoint_factor_edges classes H)]
  rfl

/-! ### Degree-class incidence identity -/

private lemma sum_card_inter_edges_eq_sum_degree {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (S : Finset V) :
    ∑ e ∈ H.edges, #(e ∩ S) = ∑ v ∈ S, H.degree v := by
  have hinter : ∀ e : Finset V, #(e ∩ S) = ∑ v ∈ S, if v ∈ e then 1 else 0 := by
    intro e
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  simp_rw [hinter, degree_eq_card_filter_edges, card_filter]
  exact sum_comm

/-- Incidence-sum formula relating the spectrum vector to total vertex degree inside each class:
`∑_{x ∈ 𝒯} xᵢ y_x = ∑_{v ∈ Vᵢ} d_H(v)`. -/
theorem sum_edgeType_mul_spectrum_eq_sum_degree {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (i : Fin classes.length) :
    ∑ x ∈ edgeTypes classes.length t, x i * spectrum classes H x =
      ∑ v ∈ degreeClassFinset classes i, H.degree v := by
  rw [← sum_card_inter_edges_eq_sum_degree H (degreeClassFinset classes i),
    ← biUnion_factor_edges classes H, sum_biUnion (pairwiseDisjoint_factor_edges classes H)]
  refine sum_congr rfl fun x _ ↦ ?_
  have hconst :
      ∑ e ∈ (factor classes H x).edges, #(e ∩ degreeClassFinset classes i) =
        ∑ _e ∈ (factor classes H x).edges, x i := by
    refine sum_congr rfl fun e he ↦ ?_
    have htype := (mem_factor_edges_iff.mp he).2
    rw [← edgeType_apply, htype]
  rw [hconst, sum_const, smul_eq_mul, mul_comm, spectrum_apply]

/-- Degree-constraint specialization: if `H` realizes `prescribedDegree classes`, then for each
class `i`, `∑_{x ∈ 𝒯} xᵢ y_x = nᵢ δᵢ`. -/
theorem sum_edgeType_mul_spectrum_eq_mul_of_degree_eq {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (hdeg : ∀ v, H.degree v = prescribedDegree classes v)
    (i : Fin classes.length) :
    ∑ x ∈ edgeTypes classes.length t, x i * spectrum classes H x =
      (classes[i]).2 * (classes[i]).1 := by
  rw [sum_edgeType_mul_spectrum_eq_sum_degree]
  calc ∑ v ∈ degreeClassFinset classes i, H.degree v
      = ∑ v ∈ degreeClassFinset classes i, prescribedDegree classes v :=
        sum_congr rfl fun v _ ↦ hdeg v
    _ = (classes[i]).2 * (classes[i]).1 := sum_prescribedDegree_degreeClassFinset classes i

/-! ### Type capacities and feasible single-type hypergraphs -/

/-- Capacity `M_x = ∏ᵢ nᵢ.choose xᵢ` giving the total number of distinct vertex subsets of
`ClassVertex classes` having type `x`. -/
def typeCapacity (classes : List (ℕ × ℕ)) (x : Fin classes.length →₀ ℕ) : ℕ :=
  ∏ i : Fin classes.length, ((classes[i]).2).choose (x i)

/-- Unapplied definitional unfolding of `typeCapacity`. -/
theorem typeCapacity_def (classes : List (ℕ × ℕ)) :
    typeCapacity classes = fun x ↦ ∏ i : Fin classes.length, ((classes[i]).2).choose (x i) := by
  rfl

@[simp, grind =]
theorem typeCapacity_apply (classes : List (ℕ × ℕ)) (x : Fin classes.length →₀ ℕ) :
    typeCapacity classes x = ∏ i : Fin classes.length, ((classes[i]).2).choose (x i) := by rfl

/-- Expression of `typeCapacity classes x` in terms of `#(degreeClassFinset classes i)`. -/
theorem typeCapacity_eq_prod_card_degreeClassFinset (classes : List (ℕ × ℕ))
    (x : Fin classes.length →₀ ℕ) :
    typeCapacity classes x =
      ∏ i : Fin classes.length, (#(degreeClassFinset classes i)).choose (x i) := by
  simp [typeCapacity_apply]

/-- Finset of all vertex subsets `e ⊆ ClassVertex classes` whose type vector equals `x`. -/
noncomputable def allEdgesOfType (classes : List (ℕ × ℕ)) (x : Fin classes.length →₀ ℕ) :
    Finset (Finset (ClassVertex classes)) :=
  (Finset.univ : Finset (Finset (ClassVertex classes))).filter (fun e ↦ edgeType classes e = x)

/-- Definitional unfolding of `allEdgesOfType`. -/
theorem allEdgesOfType_def (classes : List (ℕ × ℕ)) (x : Fin classes.length →₀ ℕ) :
    allEdgesOfType classes x =
      (Finset.univ : Finset (Finset (ClassVertex classes))).filter
        (fun e ↦ edgeType classes e = x) := by rfl

@[simp, grind =]
theorem mem_allEdgesOfType_iff {classes : List (ℕ × ℕ)} {x : Fin classes.length →₀ ℕ}
    {e : Finset (ClassVertex classes)} :
    e ∈ allEdgesOfType classes x ↔ edgeType classes e = x := by
  rw [allEdgesOfType_def, mem_filter]
  simp

/-- Every `e ∈ allEdgesOfType classes x` has cardinality `∑ i, x i`. -/
theorem card_of_mem_allEdgesOfType {classes : List (ℕ × ℕ)} {x : Fin classes.length →₀ ℕ}
    {e : Finset (ClassVertex classes)} (he : e ∈ allEdgesOfType classes x) :
    #e = ∑ i : Fin classes.length, x i := by
  rw [← sum_edgeType_eq_card classes e, mem_allEdgesOfType_iff.mp he]

/-- When `x ∈ edgeTypes classes.length t`, every `e ∈ allEdgesOfType classes x` has cardinality
`t`. -/
theorem card_of_mem_allEdgesOfType_of_mem_edgeTypes {t : ℕ} {classes : List (ℕ × ℕ)}
    {x : Fin classes.length →₀ ℕ} (hx : x ∈ edgeTypes classes.length t)
    {e : Finset (ClassVertex classes)} (he : e ∈ allEdgesOfType classes x) :
    #e = t := by
  rw [card_of_mem_allEdgesOfType he, mem_edgeTypes_iff.mp hx]

private lemma biUnion_inter_degreeClassFinset_eq_apply {classes : List (ℕ × ℕ)}
    {f : Fin classes.length → Finset (ClassVertex classes)}
    (hf : ∀ i, f i ⊆ degreeClassFinset classes i) (i : Fin classes.length) :
    ((Finset.univ : Finset (Fin classes.length)).biUnion f) ∩ degreeClassFinset classes i =
      f i := by
  ext v
  simp only [mem_inter, mem_biUnion, mem_univ, true_and]
  refine ⟨fun ⟨⟨j, hvj⟩, hvi⟩ ↦ ?_, fun hvi ↦ ⟨⟨i, hvi⟩, hf i hvi⟩⟩
  have hvj_cl : v ∈ degreeClassFinset classes j := hf j hvj
  have hij : j = i := (mem_degreeClassFinset_iff.mp hvj_cl).symm.trans
    (mem_degreeClassFinset_iff.mp hvi)
  exact hij ▸ hvj

/-- There are exactly `typeCapacity classes x` distinct finsets in `ClassVertex classes` of type
`x`, established by bijection with `Fintype.piFinset` of `powersetCard` slices. -/
@[simp, grind =]
theorem card_allEdgesOfType (classes : List (ℕ × ℕ)) (x : Fin classes.length →₀ ℕ) :
    #(allEdgesOfType classes x) = typeCapacity classes x := by
  let S := Fintype.piFinset fun i : Fin classes.length ↦
    (degreeClassFinset classes i).powersetCard (x i)
  have hbij : #(allEdgesOfType classes x) = #S := by
    symm
    refine card_bij (fun (f : Fin classes.length → Finset (ClassVertex classes)) _ ↦
        (Finset.univ : Finset (Fin classes.length)).biUnion f)
      (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun e he ↦ ?_)
    · rw [Fintype.mem_piFinset] at hf
      have hf_sub : ∀ i, f i ⊆ degreeClassFinset classes i :=
        fun i ↦ (mem_powersetCard.mp (hf i)).1
      rw [mem_allEdgesOfType_iff]
      ext i
      rw [edgeType_apply, biUnion_inter_degreeClassFinset_eq_apply hf_sub i,
        (mem_powersetCard.mp (hf i)).2]
    · rw [Fintype.mem_piFinset] at hf₁ hf₂
      have hf₁_sub : ∀ i, f₁ i ⊆ degreeClassFinset classes i :=
        fun i ↦ (mem_powersetCard.mp (hf₁ i)).1
      have hf₂_sub : ∀ i, f₂ i ⊆ degreeClassFinset classes i :=
        fun i ↦ (mem_powersetCard.mp (hf₂ i)).1
      funext i
      rw [← biUnion_inter_degreeClassFinset_eq_apply hf₁_sub i, heq,
        biUnion_inter_degreeClassFinset_eq_apply hf₂_sub i]
    · have htype := mem_allEdgesOfType_iff.mp he
      refine ⟨fun i ↦ e ∩ degreeClassFinset classes i, ?_,
        biUnion_inter_degreeClassFinset classes e⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [mem_powersetCard]
      exact ⟨inter_subset_right, by rw [← edgeType_apply, htype]⟩
  rw [hbij, Fintype.card_piFinset, typeCapacity_eq_prod_card_degreeClassFinset]
  exact prod_congr rfl fun i _ ↦ card_powersetCard (x i) (degreeClassFinset classes i)

/-- In any `t`-uniform hypergraph `H` on `ClassVertex classes`, the number of hyperedges of type
`x` is bounded above by `typeCapacity classes x`. -/
theorem spectrum_le_typeCapacity {t : ℕ} (classes : List (ℕ × ℕ))
    (H : TauCeti.UniformHypergraph t (ClassVertex classes))
    (x : Fin classes.length →₀ ℕ) :
    spectrum classes H x ≤ typeCapacity classes x := by
  rw [spectrum_apply, ← card_allEdgesOfType classes x]
  refine card_le_card fun e he ↦ ?_
  exact mem_allEdgesOfType_iff.mpr (mem_factor_edges_iff.mp he).2

/-- If all hyperedges of `H` have type `x`, then `spectrum classes H x = #H.edges`. -/
theorem spectrum_self_of_forall_edgeType_eq {t : ℕ} {classes : List (ℕ × ℕ)}
    {H : TauCeti.UniformHypergraph t (ClassVertex classes)}
    {x : Fin classes.length →₀ ℕ} (h : ∀ e ∈ H.edges, edgeType classes e = x) :
    spectrum classes H x = #H.edges := by
  rw [spectrum_apply, edges_factor, filter_true_of_mem h]

/-- If all hyperedges of `H` have type `x`, then `spectrum classes H x' = 0` for every `x' ≠ x`. -/
theorem spectrum_eq_zero_of_forall_edgeType_eq_of_ne {t : ℕ} {classes : List (ℕ × ℕ)}
    {H : TauCeti.UniformHypergraph t (ClassVertex classes)}
    {x x' : Fin classes.length →₀ ℕ} (h : ∀ e ∈ H.edges, edgeType classes e = x)
    (hne : x' ≠ x) :
    spectrum classes H x' = 0 := by
  rw [spectrum_apply, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  rcases mem_factor_edges_iff.mp he with ⟨heH, htype⟩
  exact hne (htype.symm.trans (h e heH))

/-- Feasible single-type sizes: for any `x ∈ edgeTypes classes.length t` and
`m ≤ typeCapacity classes x`, there exists a `t`-uniform hypergraph on `ClassVertex classes`
consisting exclusively of hyperedges of type `x` with `#H.edges = m`. -/
theorem exists_uniformHypergraph_of_type_card {t : ℕ} {classes : List (ℕ × ℕ)}
    {x : Fin classes.length →₀ ℕ} (hx : x ∈ edgeTypes classes.length t) {m : ℕ}
    (hm : m ≤ typeCapacity classes x) :
    ∃ H : TauCeti.UniformHypergraph t (ClassVertex classes),
      (∀ e ∈ H.edges, edgeType classes e = x) ∧ #H.edges = m := by
  rw [← card_allEdgesOfType classes x] at hm
  rcases exists_subset_card_eq hm with ⟨E, hE_sub, hE_card⟩
  refine ⟨⟨E, fun e he ↦ card_of_mem_allEdgesOfType_of_mem_edgeTypes hx (hE_sub he)⟩,
    fun e he ↦ mem_allEdgesOfType_iff.mp (hE_sub he), hE_card⟩

/-- Integer-valued formulation of `exists_uniformHypergraph_of_type_card` for `m : ℤ` satisfying
`0 ≤ m` and `m ≤ typeCapacity classes x`. -/
theorem exists_uniformHypergraph_of_type_card_int {t : ℕ} {classes : List (ℕ × ℕ)}
    {x : Fin classes.length →₀ ℕ} (hx : x ∈ edgeTypes classes.length t) {m : ℤ}
    (hm0 : 0 ≤ m) (hm : m ≤ (typeCapacity classes x : ℤ)) :
    ∃ H : TauCeti.UniformHypergraph t (ClassVertex classes),
      (∀ e ∈ H.edges, edgeType classes e = x) ∧ (#H.edges : ℤ) = m := by
  have hmnat : m.toNat ≤ typeCapacity classes x := by omega
  rcases exists_uniformHypergraph_of_type_card hx hmnat with ⟨H, htype, hcard⟩
  exact ⟨H, htype, by omega⟩

end Papers.arxiv_2606_08523
