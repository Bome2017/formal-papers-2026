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

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preliminaries: $t$-Uniform Hypergraphicality and Compressed Degree Representations

This module formalizes the preliminary definitions and input encodings for the fixed-parameter
tractability of $t$-uniform hypergraphicality under standard Lean axioms:

1. **Hypergraphs, vertex degrees, and $t$-hypergraphicality**: reuses the canonical uniform
   hypergraph carrier `TauCeti.UniformHypergraph t V` and degree functional
   `TauCeti.UniformHypergraph.degree`, defines `IsHypergraphical t d`, proves invariance under
   vertex bijections (`isHypergraphical_comp_equiv_iff`), and proves the finite-vertex-set
   characterization (`isHypergraphical_fin_iff_exists_fintype`).
2. **Compressed degree classes and partitioned vertex carrier**: models compressed degree-class
   lists `classes : List (ℕ × ℕ)` of pairs `(δᵢ, nᵢ)` with class count `numDegreeClasses`, total
   vertex count `totalVertices`, partitioned vertex type `ClassVertex`, class finsets
   `degreeClassFinset`, prescribed degree maps `prescribedDegree` and `prescribedDegreeSeq`, and
   standing-convention predicates `HasDistinctDegrees` and `HasPosCounts`.
3. **Binary input encoding, bit length, and parameterized decision problem**: defines the
   prefix-free binary encodings `encodeCompressedPairs` and `encodeHypergraphicalityInst`, input
   bit size `compressedInputBitSize` with logarithmic upper bound `compressedInputBitSize_le`,
   parameter map `hypergraphicalityParam` encoding `(k, t)` via `Nat.pair`, and decision language
   `compressedHypergraphicalityLanguage`.

## Source correspondence

- `sn-article.tex` (`arXiv:2606.08523v1`, Section 2, lines 225–269):
  - Definition 1 (`sn-article.tex:229–231`): `TauCeti.UniformHypergraph`,
    `TauCeti.UniformHypergraph.degree`, `degree_eq_card_filter_edges`.
  - Definition 2 (`sn-article.tex:233–235`): `IsHypergraphical`, `isHypergraphical_comp_equiv_iff`,
    `isHypergraphical_fin_iff_exists_fintype`.
  - Compressed representation (`sn-article.tex:239–247`): `numDegreeClasses`, `totalVertices`,
    `ClassVertex`, `degreeClassFinset`, `prescribedDegree`, `prescribedDegreeSeq`,
    `HasDistinctDegrees`, `HasPosCounts`.
  - Definition 3 & bit-size bound (`sn-article.tex:249–256`): `flattenCompressedPairs`,
    `encodeCompressedPairs`, `compressedInputBitSize`, `compressedInputBitSize_le`.
  - Definition 4 & parameterized problem (`sn-article.tex:260–269`): `Computability.InFPT`,
    `encodeHypergraphicalityInst`, `hypergraphicalityParam`,
    `compressedHypergraphicalityLanguage`.
-/

public section

namespace Papers.arxiv_2606_08523

open Finset

/-! ### Uniform hypergraphs, vertex degrees, and $t$-hypergraphicality -/

/-- The degree of a vertex `v` in a `t`-uniform hypergraph `H` equals the cardinality of the
filtered finset of hyperedges containing `v`. -/
theorem degree_eq_card_filter_edges {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (v : V) :
    H.degree v = #(H.edges.filter (v ∈ ·)) := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]

/-- Every vertex degree in a `t`-uniform hypergraph is bounded above by `#H.edges`. -/
theorem degree_le_card_edges {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (v : V) :
    H.degree v ≤ #H.edges := by
  rw [degree_eq_card_filter_edges]
  exact card_filter_le H.edges (v ∈ ·)

/-- If some vertex of a `t`-uniform hypergraph has positive degree, then `1 ≤ t`. -/
theorem one_le_of_pos_degree {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {v : V} (hv : 0 < H.degree v) : 1 ≤ t := by
  rw [degree_eq_card_filter_edges, card_pos] at hv
  rcases hv with ⟨e, he⟩
  rcases mem_filter.mp he with ⟨heH, hve⟩
  rw [← H.edge_card e heH]
  exact card_pos.mpr ⟨v, hve⟩

/-- Pushing a `t`-uniform hypergraph forward along a vertex equivalence `φ : U ≃ V` preserves
degrees: `(H.mapEquiv φ).degree (φ u) = H.degree u`. -/
theorem degree_mapEquiv {t : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (H : TauCeti.UniformHypergraph t U) (u : U) :
    (H.mapEquiv φ).degree (φ u) = H.degree u := by
  simpa using (H.isoMapEquiv φ).degree_eq u

/-- Evaluating the degree of `v : V` in `H.mapEquiv φ` pulls back along `φ.symm`. -/
theorem degree_mapEquiv_apply {t : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (H : TauCeti.UniformHypergraph t U) (v : V) :
    (H.mapEquiv φ).degree v = H.degree (φ.symm v) := by
  simpa using degree_mapEquiv φ H (φ.symm v)

/-- A nonnegative integer degree assignment `d : V → ℕ` on a finite vertex type `V` is
`t`-hypergraphical if there exists a `t`-uniform hypergraph `H` on `V` whose vertex degrees equal
`d`. -/
def IsHypergraphical {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (d : V → ℕ) : Prop :=
  ∃ H : TauCeti.UniformHypergraph t V, ∀ v ∈ (Finset.univ : Finset V), H.degree v = d v

/-- Definitional unfolding of `IsHypergraphical`. -/
theorem isHypergraphical_def {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (d : V → ℕ) :
    IsHypergraphical t d =
      (∃ H : TauCeti.UniformHypergraph t V,
        ∀ v ∈ (Finset.univ : Finset V), H.degree v = d v) := by rfl

/-- Equivalence characterization of `IsHypergraphical`. -/
@[simp, grind =]
theorem isHypergraphical_iff {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {d : V → ℕ} :
    IsHypergraphical t d ↔
      ∃ H : TauCeti.UniformHypergraph t V, ∀ v : V, H.degree v = d v := by
  simp [isHypergraphical_def]

/-- The identically zero degree assignment is `t`-hypergraphical on every finite vertex type,
realized by the empty `t`-uniform hypergraph. -/
theorem isHypergraphical_zero {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) :
    IsHypergraphical t (fun _ : V ↦ 0) :=
  isHypergraphical_iff.mpr
    ⟨TauCeti.UniformHypergraph.empty t V, fun v ↦ TauCeti.UniformHypergraph.degree_empty v⟩

/-- Handshaking divisibility condition: if `d : V → ℕ` is `t`-hypergraphical, then `t` divides the
sum of all prescribed degrees. -/
theorem dvd_sum_of_isHypergraphical {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {d : V → ℕ}
    (hd : IsHypergraphical t d) : t ∣ ∑ v : V, d v := by
  rcases isHypergraphical_iff.mp hd with ⟨H, hH⟩
  refine ⟨#H.edges, ?_⟩
  calc ∑ v : V, d v
      = ∑ v : V, H.degree v := sum_congr rfl fun v _ ↦ (hH v).symm
    _ = t * #H.edges := H.sum_degree_eq_mul_card_edges

/-- Reindexing a degree assignment along a bijection `e : U ≃ V` preserves `t`-hypergraphicality. -/
theorem isHypergraphical_comp_equiv_iff {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (e : U ≃ V) (t : ℕ) (d : V → ℕ) :
    IsHypergraphical t (d ∘ e) ↔ IsHypergraphical t d := by
  rw [isHypergraphical_iff, isHypergraphical_iff]
  refine ⟨fun ⟨H, hH⟩ ↦ ⟨H.mapEquiv e, fun v ↦ ?_⟩, fun ⟨H, hH⟩ ↦ ⟨H.mapEquiv e.symm, fun u ↦ ?_⟩⟩
  · rw [degree_mapEquiv_apply, hH (e.symm v), Function.comp_apply, e.apply_symm_apply]
  · rw [degree_mapEquiv_apply, Equiv.symm_symm, hH (e u), Function.comp_apply]

/-- Sequence characterization of `t`-hypergraphicality on `Fin n`: `d : Fin n → ℕ` is
`t`-hypergraphical if and only if there exist a finite decidable vertex type `V`, a vertex
enumeration `v : Fin n ≃ V`, and a `t`-uniform hypergraph `H` on `V` with `H.degree (v i) = d i`
for all `i : Fin n`. -/
theorem isHypergraphical_fin_iff_exists_fintype {t n : ℕ} (d : Fin n → ℕ) :
    IsHypergraphical t d ↔
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (v : Fin n ≃ V)
        (H : TauCeti.UniformHypergraph t V), ∀ i : Fin n, H.degree (v i) = d i := by
  rw [isHypergraphical_iff]
  refine ⟨fun ⟨H, hH⟩ ↦ ⟨Fin n, inferInstance, inferInstance, Equiv.refl (Fin n), H, hH⟩, ?_⟩
  rintro ⟨V, hFin, hDec, v, H, hH⟩
  have hV : @IsHypergraphical V hFin hDec t H.degree :=
    (@isHypergraphical_iff V hFin hDec t H.degree).mpr ⟨H, fun _ ↦ rfl⟩
  have hcomp : IsHypergraphical t (H.degree ∘ v) :=
    (@isHypergraphical_comp_equiv_iff (Fin n) V _ _ hFin hDec v t H.degree).mpr hV
  rw [show H.degree ∘ v = d from funext hH] at hcomp
  exact isHypergraphical_iff.mp hcomp

/-! ### Compressed degree classes and partitioned vertex carrier -/

/-- Number of compressed degree classes `k` in `classes : List (ℕ × ℕ)`. -/
def numDegreeClasses (classes : List (ℕ × ℕ)) : ℕ := classes.length

/-- Unapplied definitional unfolding of `numDegreeClasses`. -/
theorem numDegreeClasses_def : numDegreeClasses = List.length := by rfl

/-- Evaluating `numDegreeClasses classes` returns `classes.length`. -/
@[simp, grind =]
theorem numDegreeClasses_apply (classes : List (ℕ × ℕ)) :
    numDegreeClasses classes = classes.length := by rfl

/-- The empty class list has `0` degree classes. -/
theorem numDegreeClasses_nil : numDegreeClasses [] = 0 := by rfl

/-- Consing a degree-multiplicity pair increments `numDegreeClasses` by `1`. -/
theorem numDegreeClasses_cons (p : ℕ × ℕ) (classes : List (ℕ × ℕ)) :
    numDegreeClasses (p :: classes) = numDegreeClasses classes + 1 := by rfl

/-- Total number of vertices `n = ∑ᵢ nᵢ` represented by compressed degree classes `classes`, where
each entry `(δᵢ, nᵢ)` records degree `δᵢ` and vertex multiplicity `nᵢ`. -/
def totalVertices (classes : List (ℕ × ℕ)) : ℕ := (classes.map Prod.snd).sum

/-- Definitional unfolding of `totalVertices`. -/
theorem totalVertices_def (classes : List (ℕ × ℕ)) :
    totalVertices classes = (classes.map Prod.snd).sum := by rfl

/-- An empty degree-class list has `0` total vertices. -/
@[simp, grind =]
theorem totalVertices_nil : totalVertices [] = 0 := by rfl

/-- Consing `(δ, m)` adds `m` to `totalVertices`. -/
@[simp, grind =]
theorem totalVertices_cons (p : ℕ × ℕ) (classes : List (ℕ × ℕ)) :
    totalVertices (p :: classes) = p.2 + totalVertices classes := by
  simp [totalVertices_def]

/-- `totalVertices` is additive over list concatenation. -/
@[simp]
theorem totalVertices_append (c₁ c₂ : List (ℕ × ℕ)) :
    totalVertices (c₁ ++ c₂) = totalVertices c₁ + totalVertices c₂ := by
  simp [totalVertices_def]

/-- Summation formula for `totalVertices classes` indexed over `Fin classes.length`. -/
theorem totalVertices_eq_sum_fin (classes : List (ℕ × ℕ)) :
    totalVertices classes = ∑ i : Fin classes.length, (classes[i]).2 := by
  induction classes with
  | nil => simp
  | cons p cs ih =>
    rw [totalVertices_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (cs.length + 1) ↦ (p :: cs)[i].2).symm

/-- Canonical partitioned finite vertex carrier `Σ i : Fin classes.length, Fin (classes[i]).2`
for a compressed degree-class list `classes`, placing `(classes[i]).2` vertices in class `i`. -/
abbrev ClassVertex (classes : List (ℕ × ℕ)) : Type :=
  Σ i : Fin classes.length, Fin (classes[i]).2

/-- The cardinality of `ClassVertex classes` equals `totalVertices classes`. -/
theorem card_classVertex (classes : List (ℕ × ℕ)) :
    Fintype.card (ClassVertex classes) = totalVertices classes := by
  rw [Fintype.card_sigma, totalVertices_eq_sum_fin]
  exact sum_congr rfl fun i _ ↦ Fintype.card_fin (classes[i]).2

/-- Canonical bijection between the partitioned vertex carrier `ClassVertex classes` and
`Fin (totalVertices classes)`. -/
noncomputable def classVertexEquivFin (classes : List (ℕ × ℕ)) :
    ClassVertex classes ≃ Fin (totalVertices classes) :=
  Fintype.equivFinOfCardEq (card_classVertex classes)

/-- Definitional unfolding of `classVertexEquivFin`. -/
theorem classVertexEquivFin_def (classes : List (ℕ × ℕ)) :
    classVertexEquivFin classes = Fintype.equivFinOfCardEq (card_classVertex classes) := by rfl

/-- The `i`-th vertex class `Vᵢ ⊆ ClassVertex classes`, consisting of all pairs `⟨i, j⟩` with
`j : Fin (classes[i]).2`. -/
def degreeClassFinset (classes : List (ℕ × ℕ)) (i : Fin classes.length) :
    Finset (ClassVertex classes) :=
  Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩

/-- Definitional unfolding of `degreeClassFinset`. -/
theorem degreeClassFinset_def (classes : List (ℕ × ℕ)) (i : Fin classes.length) :
    degreeClassFinset classes i = Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩ := by rfl

/-- A vertex `v : ClassVertex classes` belongs to `degreeClassFinset classes i` if and only if its
class index `v.1` equals `i`. -/
@[simp, grind =]
theorem mem_degreeClassFinset_iff {classes : List (ℕ × ℕ)} {i : Fin classes.length}
    {v : ClassVertex classes} :
    v ∈ degreeClassFinset classes i ↔ v.1 = i := by
  rcases v with ⟨i', j'⟩
  rw [degreeClassFinset_def, mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, _, hj⟩
    exact (congrArg Sigma.fst hj).symm
  · rintro (rfl : i' = i)
    exact ⟨j', mem_univ j', rfl⟩

/-- The `i`-th vertex class `degreeClassFinset classes i` has cardinality `(classes[i]).2`. -/
@[simp, grind =]
theorem card_degreeClassFinset (classes : List (ℕ × ℕ)) (i : Fin classes.length) :
    #(degreeClassFinset classes i) = (classes[i]).2 := by
  rw [degreeClassFinset_def, card_map, card_univ, Fintype.card_fin]

/-- Distinct class indices determine disjoint vertex-class finsets. -/
theorem disjoint_degreeClassFinset {classes : List (ℕ × ℕ)} {i j : Fin classes.length}
    (hij : i ≠ j) : Disjoint (degreeClassFinset classes i) (degreeClassFinset classes j) := by
  rw [disjoint_left]
  intro v hvi hvj
  rw [mem_degreeClassFinset_iff] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- The family `degreeClassFinset classes` is pairwise disjoint across all class indices. -/
theorem pairwise_disjoint_degreeClassFinset (classes : List (ℕ × ℕ)) :
    Pairwise fun i j ↦ Disjoint (degreeClassFinset classes i) (degreeClassFinset classes j) :=
  fun _ _ hij ↦ disjoint_degreeClassFinset hij

/-- `Set.PairwiseDisjoint` form of `pairwise_disjoint_degreeClassFinset` on `Finset.univ`. -/
theorem pairwiseDisjoint_degreeClassFinset (classes : List (ℕ × ℕ)) :
    (↑(Finset.univ : Finset (Fin classes.length)) : Set (Fin classes.length)).PairwiseDisjoint
      (degreeClassFinset classes) :=
  fun _ _ _ _ hij ↦ disjoint_degreeClassFinset hij

/-- The vertex-class finsets `degreeClassFinset classes i` partition `ClassVertex classes`. -/
@[simp]
theorem biUnion_degreeClassFinset_eq_univ (classes : List (ℕ × ℕ)) :
    (Finset.univ : Finset (Fin classes.length)).biUnion (degreeClassFinset classes) =
      Finset.univ := by
  ext v
  simp

/-- Summing over all `v : ClassVertex classes` decomposes into summing over each vertex class
`degreeClassFinset classes i`. -/
theorem sum_classVertex_eq_sum_degreeClassFinset {M : Type*} [AddCommMonoid M]
    (classes : List (ℕ × ℕ)) (f : ClassVertex classes → M) :
    ∑ v : ClassVertex classes, f v =
      ∑ i : Fin classes.length, ∑ v ∈ degreeClassFinset classes i, f v := by
  rw [← biUnion_degreeClassFinset_eq_univ classes,
    sum_biUnion (pairwiseDisjoint_degreeClassFinset classes)]

/-- Prescribed degree assignment on `ClassVertex classes`, assigning degree `(classes[v.1]).1` to
every vertex `v` in class `v.1`. -/
def prescribedDegree (classes : List (ℕ × ℕ)) (v : ClassVertex classes) : ℕ :=
  (classes[v.1]).1

/-- Unapplied definitional unfolding of `prescribedDegree`. -/
theorem prescribedDegree_def (classes : List (ℕ × ℕ)) :
    prescribedDegree classes = fun v ↦ (classes[v.1]).1 := by rfl

/-- Evaluating `prescribedDegree classes v` returns `(classes[v.1]).1`. -/
theorem prescribedDegree_apply (classes : List (ℕ × ℕ)) (v : ClassVertex classes) :
    prescribedDegree classes v = (classes[v.1]).1 := by rfl

/-- Every vertex `⟨i, j⟩` in class `i` has prescribed degree `(classes[i]).1`. -/
@[simp, grind =]
theorem prescribedDegree_mk (classes : List (ℕ × ℕ)) (i : Fin classes.length)
    (j : Fin (classes[i]).2) :
    prescribedDegree classes ⟨i, j⟩ = (classes[i]).1 := by rfl

/-- Every vertex belonging to `degreeClassFinset classes i` has prescribed degree
`(classes[i]).1`. -/
theorem prescribedDegree_of_mem_degreeClassFinset {classes : List (ℕ × ℕ)}
    {i : Fin classes.length} {v : ClassVertex classes} (hv : v ∈ degreeClassFinset classes i) :
    prescribedDegree classes v = (classes[i]).1 := by
  rcases v with ⟨i', j'⟩
  obtain rfl : i' = i := mem_degreeClassFinset_iff.mp hv
  rw [prescribedDegree_mk]

/-- The total prescribed degree inside class `i` is `(classes[i]).2 * (classes[i]).1`. -/
@[simp]
theorem sum_prescribedDegree_degreeClassFinset (classes : List (ℕ × ℕ)) (i : Fin classes.length) :
    ∑ v ∈ degreeClassFinset classes i, prescribedDegree classes v =
      (classes[i]).2 * (classes[i]).1 := by
  calc ∑ v ∈ degreeClassFinset classes i, prescribedDegree classes v
      = ∑ _v ∈ degreeClassFinset classes i, (classes[i]).1 :=
        sum_congr rfl fun v hv ↦ prescribedDegree_of_mem_degreeClassFinset hv
    _ = (classes[i]).2 * (classes[i]).1 := by
        rw [sum_const, card_degreeClassFinset, smul_eq_mul]

/-- Indexed sequence form `Fin (totalVertices classes) → ℕ` of the prescribed degrees obtained by
transporting `prescribedDegree classes` along `(classVertexEquivFin classes).symm`. -/
noncomputable def prescribedDegreeSeq (classes : List (ℕ × ℕ)) :
    Fin (totalVertices classes) → ℕ :=
  prescribedDegree classes ∘ (classVertexEquivFin classes).symm

/-- Unapplied definitional unfolding of `prescribedDegreeSeq`. -/
theorem prescribedDegreeSeq_def (classes : List (ℕ × ℕ)) :
    prescribedDegreeSeq classes =
      prescribedDegree classes ∘ (classVertexEquivFin classes).symm := by rfl

/-- Evaluating `prescribedDegreeSeq classes m` applies `prescribedDegree classes` to
`(classVertexEquivFin classes).symm m`. -/
@[simp, grind =]
theorem prescribedDegreeSeq_apply (classes : List (ℕ × ℕ)) (m : Fin (totalVertices classes)) :
    prescribedDegreeSeq classes m =
      prescribedDegree classes ((classVertexEquivFin classes).symm m) := by rfl

/-- `prescribedDegreeSeq classes` is `t`-hypergraphical on `Fin (totalVertices classes)` if and
only if `prescribedDegree classes` is `t`-hypergraphical on `ClassVertex classes`. -/
@[grind =]
theorem isHypergraphical_prescribedDegreeSeq_iff (t : ℕ) (classes : List (ℕ × ℕ)) :
    IsHypergraphical t (prescribedDegreeSeq classes) ↔
      IsHypergraphical t (prescribedDegree classes) := by
  rw [prescribedDegreeSeq_def]
  exact isHypergraphical_comp_equiv_iff (classVertexEquivFin classes).symm t
    (prescribedDegree classes)

/-- Predicate asserting that the compressed degree values `δ₁, ..., δₖ` are pairwise distinct. -/
def HasDistinctDegrees (classes : List (ℕ × ℕ)) : Prop :=
  (classes.map Prod.fst).Nodup

/-- Definitional unfolding of `HasDistinctDegrees`. -/
theorem hasDistinctDegrees_def (classes : List (ℕ × ℕ)) :
    HasDistinctDegrees classes = (classes.map Prod.fst).Nodup := by rfl

/-- Equivalence characterization of `HasDistinctDegrees`. -/
@[simp, grind =]
theorem hasDistinctDegrees_iff {classes : List (ℕ × ℕ)} :
    HasDistinctDegrees classes ↔ (classes.map Prod.fst).Nodup := by rfl

/-- Predicate asserting that every compressed degree class `(δᵢ, nᵢ)` has positive vertex
multiplicity `0 < nᵢ`. -/
def HasPosCounts (classes : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ classes, 0 < p.2

/-- Definitional unfolding of `HasPosCounts`. -/
theorem hasPosCounts_def (classes : List (ℕ × ℕ)) :
    HasPosCounts classes = (∀ p ∈ classes, 0 < p.2) := by rfl

/-- Equivalence characterization of `HasPosCounts`. -/
@[simp, grind =]
theorem hasPosCounts_iff {classes : List (ℕ × ℕ)} :
    HasPosCounts classes ↔ ∀ p ∈ classes, 0 < p.2 := by rfl

/-! ### Binary input encoding, bit size, and parameterized decision language -/

/-- Flattens a list of degree-multiplicity pairs `[(δ₁, n₁), ..., (δₖ, nₖ)]` into the flat natural
number list `[δ₁, n₁, ..., δₖ, nₖ]`. -/
def flattenCompressedPairs (classes : List (ℕ × ℕ)) : List ℕ :=
  classes.flatMap fun p ↦ [p.1, p.2]

/-- Definitional unfolding of `flattenCompressedPairs`. -/
theorem flattenCompressedPairs_def (classes : List (ℕ × ℕ)) :
    flattenCompressedPairs classes = classes.flatMap (fun p ↦ [p.1, p.2]) := by rfl

/-- Flattening the empty pair list yields `[]`. -/
@[simp, grind =]
theorem flattenCompressedPairs_nil : flattenCompressedPairs [] = [] := by rfl

/-- Flattening `p :: classes` prepends `p.1` and `p.2`. -/
@[simp, grind =]
theorem flattenCompressedPairs_cons (p : ℕ × ℕ) (classes : List (ℕ × ℕ)) :
    flattenCompressedPairs (p :: classes) = p.1 :: p.2 :: flattenCompressedPairs classes := by rfl

/-- `flattenCompressedPairs classes` has length `2 * classes.length`. -/
@[simp]
theorem length_flattenCompressedPairs (classes : List (ℕ × ℕ)) :
    (flattenCompressedPairs classes).length = 2 * classes.length := by
  induction classes with
  | nil => simp
  | cons _ cs ih =>
    simp only [flattenCompressedPairs_cons, List.length_cons, ih]
    omega

/-- `flattenCompressedPairs` is injective on `List (ℕ × ℕ)`. -/
theorem flattenCompressedPairs_injective : Function.Injective flattenCompressedPairs := by
  intro c₁ c₂ h
  induction c₁ generalizing c₂ with
  | nil =>
    cases c₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p₁ cs₁ ih =>
    cases c₂ with
    | nil => simp at h
    | cons p₂ cs₂ =>
      simp only [flattenCompressedPairs_cons, List.cons.injEq] at h
      rcases h with ⟨h1, h2, hrest⟩
      exact List.cons_eq_cons.mpr ⟨Prod.ext h1 h2, ih hrest⟩

private lemma length_flatMap_two_bits (bs : List Bool) :
    (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

/-- Exact bit length of `Computability.encodeBinaryNatList (d :: ds)`. -/
theorem length_encodeBinaryNatList_cons (d : ℕ) (ds : List ℕ) :
    (Computability.encodeBinaryNatList (d :: ds)).length =
      2 * (Computability.encodeBinaryNat d).length + 2 +
        (Computability.encodeBinaryNatList ds).length := by
  rw [Computability.encodeBinaryNatList_cons, List.length_append, List.length_append,
    length_flatMap_two_bits]
  rfl

/-- Prefix-free binary encoding of compressed degree-multiplicity pairs
`(δ₁, n₁), ..., (δₖ, nₖ)`. -/
def encodeCompressedPairs (classes : List (ℕ × ℕ)) : List Bool :=
  Computability.encodeBinaryNatList (flattenCompressedPairs classes)

/-- Definitional unfolding of `encodeCompressedPairs`. -/
theorem encodeCompressedPairs_def (classes : List (ℕ × ℕ)) :
    encodeCompressedPairs classes =
      Computability.encodeBinaryNatList (flattenCompressedPairs classes) := by rfl

/-- Encoding the empty list of compressed pairs yields `[]`. -/
@[simp, grind =]
theorem encodeCompressedPairs_nil : encodeCompressedPairs [] = [] := by
  simp [encodeCompressedPairs_def]

/-- `encodeCompressedPairs` is injective. -/
theorem encodeCompressedPairs_injective : Function.Injective encodeCompressedPairs :=
  Computability.encodeBinaryNatList_injective.comp flattenCompressedPairs_injective

/-- Total bit length `L` required to encode the compressed degree-multiplicity pairs `classes`. -/
def compressedInputBitSize (classes : List (ℕ × ℕ)) : ℕ :=
  (encodeCompressedPairs classes).length

/-- Definitional unfolding of `compressedInputBitSize`. -/
theorem compressedInputBitSize_def (classes : List (ℕ × ℕ)) :
    compressedInputBitSize classes = (encodeCompressedPairs classes).length := by rfl

/-- The empty class list has bit size `0`. -/
@[simp, grind =]
theorem compressedInputBitSize_nil : compressedInputBitSize [] = 0 := by
  simp [compressedInputBitSize_def]

/-- Consing a pair `p = (δ, m)` increases `compressedInputBitSize` by
`2 * (encodeBinaryNat δ).length + 2 * (encodeBinaryNat m).length + 4`. -/
theorem compressedInputBitSize_cons (p : ℕ × ℕ) (classes : List (ℕ × ℕ)) :
    compressedInputBitSize (p :: classes) =
      (2 * (Computability.encodeBinaryNat p.1).length +
        2 * (Computability.encodeBinaryNat p.2).length + 4) +
        compressedInputBitSize classes := by
  rw [compressedInputBitSize_def, encodeCompressedPairs_def, flattenCompressedPairs_cons,
    length_encodeBinaryNatList_cons, length_encodeBinaryNatList_cons, ← encodeCompressedPairs_def,
    ← compressedInputBitSize_def]
  omega

/-- Exact summation formula for `compressedInputBitSize classes` over `Fin classes.length`. -/
theorem compressedInputBitSize_eq_sum_fin (classes : List (ℕ × ℕ)) :
    compressedInputBitSize classes =
      ∑ i : Fin classes.length,
        (2 * (Computability.encodeBinaryNat (classes[i]).1).length +
          2 * (Computability.encodeBinaryNat (classes[i]).2).length + 4) := by
  induction classes with
  | nil => simp
  | cons p cs ih =>
    rw [compressedInputBitSize_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (cs.length + 1) ↦
      2 * (Computability.encodeBinaryNat (p :: cs)[i].1).length +
        2 * (Computability.encodeBinaryNat (p :: cs)[i].2).length + 4).symm

/-- Logarithmic upper bound `L = O(∑ᵢ (log δᵢ + log nᵢ))` on the compressed input bit size. -/
theorem compressedInputBitSize_le (classes : List (ℕ × ℕ)) :
    compressedInputBitSize classes ≤
      ∑ i : Fin classes.length,
        (2 * Nat.log 2 (classes[i]).1 + 2 * Nat.log 2 (classes[i]).2 + 8) := by
  rw [compressedInputBitSize_eq_sum_fin]
  refine sum_le_sum fun i _ ↦ ?_
  have h1 := Computability.length_encodeBinaryNat_le (classes[i]).1
  have h2 := Computability.length_encodeBinaryNat_le (classes[i]).2
  omega

/-- Each compressed pair contributes at least `4` delimiter bits to `compressedInputBitSize`. -/
theorem four_mul_length_le_compressedInputBitSize (classes : List (ℕ × ℕ)) :
    4 * classes.length ≤ compressedInputBitSize classes := by
  induction classes with
  | nil => simp
  | cons p cs ih =>
    rw [compressedInputBitSize_cons, List.length_cons]
    omega

/-- Prefix-free binary encoding of a full compressed $t$-uniform hypergraphicality instance
`q = (t, classes)`, encoding `t` followed by the flattened pairs of `classes`. -/
def encodeHypergraphicalityInst (q : ℕ × List (ℕ × ℕ)) : List Bool :=
  Computability.encodeBinaryNatList (q.1 :: flattenCompressedPairs q.2)

/-- Definitional unfolding of `encodeHypergraphicalityInst`. -/
theorem encodeHypergraphicalityInst_def (q : ℕ × List (ℕ × ℕ)) :
    encodeHypergraphicalityInst q =
      Computability.encodeBinaryNatList (q.1 :: flattenCompressedPairs q.2) := by rfl

/-- `encodeHypergraphicalityInst` is injective on `ℕ × List (ℕ × ℕ)`. -/
theorem encodeHypergraphicalityInst_injective : Function.Injective encodeHypergraphicalityInst := by
  intro q₁ q₂ h
  have hlist := Computability.encodeBinaryNatList_injective h
  rw [List.cons.injEq] at hlist
  exact Prod.ext hlist.1 (flattenCompressedPairs_injective hlist.2)

/-- Exact bit length of `encodeHypergraphicalityInst q` in terms of the binary length of `q.1 = t`
and `compressedInputBitSize q.2`. -/
@[simp, grind =]
theorem length_encodeHypergraphicalityInst_eq (q : ℕ × List (ℕ × ℕ)) :
    (encodeHypergraphicalityInst q).length =
      2 * (Computability.encodeBinaryNat q.1).length + 2 + compressedInputBitSize q.2 := by
  rw [encodeHypergraphicalityInst_def, length_encodeBinaryNatList_cons,
    ← encodeCompressedPairs_def, ← compressedInputBitSize_def]

/-- Parameter map `Nat.pair k t` for compressed $t$-uniform hypergraphicality, sending
`q = (t, classes)` to `Nat.pair (numDegreeClasses classes) t`. -/
def hypergraphicalityParam (q : ℕ × List (ℕ × ℕ)) : ℕ :=
  Nat.pair (numDegreeClasses q.2) q.1

/-- Unapplied definitional unfolding of `hypergraphicalityParam`. -/
theorem hypergraphicalityParam_def :
    hypergraphicalityParam = fun q ↦ Nat.pair (numDegreeClasses q.2) q.1 := by rfl

/-- Evaluating `hypergraphicalityParam q` returns `Nat.pair (numDegreeClasses q.2) q.1`. -/
@[simp, grind =]
theorem hypergraphicalityParam_apply (q : ℕ × List (ℕ × ℕ)) :
    hypergraphicalityParam q = Nat.pair (numDegreeClasses q.2) q.1 := by rfl

/-- Decision language for compressed $t$-uniform hypergraphicality: the set of instances
`q = (t, classes)` whose prescribed degree assignment `prescribedDegree q.2` is realized by a
`t`-uniform hypergraph on `ClassVertex q.2`. -/
def compressedHypergraphicalityLanguage : Set (ℕ × List (ℕ × ℕ)) :=
  {q | IsHypergraphical q.1 (prescribedDegree q.2)}

/-- Definitional unfolding of `compressedHypergraphicalityLanguage`. -/
theorem compressedHypergraphicalityLanguage_def :
    compressedHypergraphicalityLanguage = {q | IsHypergraphical q.1 (prescribedDegree q.2)} := by
  rfl

/-- Membership characterization for `compressedHypergraphicalityLanguage`. -/
@[simp, grind =]
theorem mem_compressedHypergraphicalityLanguage_iff {q : ℕ × List (ℕ × ℕ)} :
    q ∈ compressedHypergraphicalityLanguage ↔ IsHypergraphical q.1 (prescribedDegree q.2) := by
  rfl

end Papers.arxiv_2606_08523
