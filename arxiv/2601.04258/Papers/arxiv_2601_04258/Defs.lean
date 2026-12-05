module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Maniyar, "Enumeration of $n$-plexes",
   arXiv:2601.04258v1, https://arxiv.org/abs/2601.04258. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Combinatorics.Enumerative.CycleIndex.Basic
public import PaperLib.Combinatorics.Enumerative.CycleIndex.Polya
public import PaperLib.Combinatorics.Hypergraph.Uniform

/-!
# Simplicial $n$-Plexes, Graph and Hypergraph Bridges, and Permutation $r$-Groups

This module formalizes the foundational definitions, structural equivalences, and permutation
$r$-group identities from Section 1 of Arjun Maniyar, *Enumeration of $n$-plexes*
(`arXiv:2601.04258v1`), under standard Lean axioms:

1. **Simplicial $n$-plexes**: `IsMaximalSimplex`, `IsNPlex` (abstract simplicial complexes of
   dimension at most `n` in which every maximal simplex has dimension `n` or `0`), the bundled
   carrier `NPlex n V`, `NPlex.nSimplices`, `NPlex.numNSimplices`, bijection pushforwards
   `NPlex.mapEquiv`, bundled isomorphisms `NPlex.Iso`, `NPlex.IsIso`, and `NPlex.isIsoSetoid`.
2. **Hypergraph and simple-graph bridges**: `nPlexEquivUniformHypergraph` identifying `n`-plexes
   (`1 ≤ n`) with `(n + 1)`-uniform hypergraphs while preserving simplex/hyperedge counts and
   isomorphisms (`nPlex_isIso_iff_uniformHypergraph_isIso`, `nPlexIsoQuotientEquiv`), together
   with `nPlexOneEquivSimpleGraph`, `nPlexOneIsoEquivSimpleGraphIso`, and
   `nPlexOne_isIso_iff_simpleGraph_iso` identifying `1`-plexes and their isomorphisms with simple
   graphs and graph isomorphisms.
3. **Induced subset permutations and $r$-groups**: `inducedPerm` ($\alpha'$), `rGroup` ($A^{(r)}$),
   `symRGroup` ($S_p^{(r)}$), subset-carrier nonemptiness (`nonempty_powersetCard_iff`),
   cycle-index invariance between $A$ and $A^{(r)}$ (`cycleIndex_rGroup_eq`,
   `cycleIndexSubst_rGroup_eq`, `cycleIndex_symRGroup_eq`, `cycleIndexSubst_symRGroup_eq`), the
   complement group isomorphism `rGroupComplMulEquiv` ($A^{(r)} \simeq^* A^{(|X|-r)}$)
   intertwining subset complementation, and complement invariance of cycle indices
   (`cycleIndex_rGroup_compl`, `cycleIndex_symRGroup_compl`).

## Main declarations

- `Papers.arxiv_2601_04258.IsMaximalSimplex`, `IsNPlex`, `NPlex`, `NPlex.nSimplices`,
  `NPlex.numNSimplices`, `NPlex.mapEquiv`, `NPlex.Iso`, `NPlex.IsIso`, `NPlex.isIsoSetoid`
- `Papers.arxiv_2601_04258.nPlexEquivUniformHypergraph`,
  `nPlex_isIso_iff_uniformHypergraph_isIso`, `nPlexIsoQuotientEquiv`
- `Papers.arxiv_2601_04258.nPlexOneEquivSimpleGraph`, `nPlexOneIsoEquivSimpleGraphIso`,
  `nPlexOne_isIso_iff_simpleGraph_iso`
- `Papers.arxiv_2601_04258.inducedPerm`, `coe_inducedPerm_apply`, `rGroup`, `symRGroup`,
  `nonempty_powersetCard_iff`, `cycleIndex_rGroup_eq`, `cycleIndexSubst_rGroup_eq`,
  `cycleIndex_symRGroup_eq`, `cycleIndexSubst_symRGroup_eq`
- `Papers.arxiv_2601_04258.rGroupComplMulEquiv`, `symRGroupComplMulEquiv`,
  `powersetCardComplEquiv_smul_rGroup`, `cycleIndex_rGroup_compl`, `cycleIndex_symRGroup_compl`,
  `cycleIndexSubst_rGroup_compl`, `cycleIndexSubst_symRGroup_compl`

## Source correspondence

Source file: `main.tex` (`arXiv:2601.04258v1`):

- `main.tex:65` ($n$-plexes, maximal simplices, $1$-plexes as simple graphs, equivalence with
  $(n+1)$-uniform hypergraphs for $1 \le n$): `IsMaximalSimplex`, `IsNPlex`, `NPlex`,
  `nPlexEquivUniformHypergraph`, `nPlex_isIso_iff_uniformHypergraph_isIso`,
  `nPlexIsoQuotientEquiv`, `nPlexOneEquivSimpleGraph`, `nPlexOneIsoEquivSimpleGraphIso`,
  `nPlexOne_isIso_iff_simpleGraph_iso`.
- `main.tex:79–82`, Equation (1): `inducedPerm`, `inducedPerm_def`,
  `coe_inducedPerm_apply`, `inducedPerm_pow`, `rGroup`, `symRGroup`.
- `main.tex:84` (nonemptiness of $X^{(r)}$ when $r \le p$): `nonempty_powersetCard_iff`.
- `main.tex:84–87`, Equation (2):
  `powersetCardComplEquiv`, `rGroupMulEquivOfAddEq`, `rGroupComplMulEquiv`,
  `symRGroupComplMulEquiv`, `powersetCardComplEquiv_smul_rGroup`, `cycleIndex_rGroup_compl`,
  `cycleIndex_symRGroup_compl`.

## Formalization notes

- In `main.tex:65`, identifying $n$-plexes on $p$ points with $(n + 1)$-uniform hypergraphs on $p$
  vertices requires $1 \le n$: every abstract simplicial complex contains all singletons $\{v\}$,
  so for $n = 0$ every vertex is forced to be a $0$-simplex whereas a $1$-uniform hypergraph may
  omit vertices (reflected in the `1 ≤ n` hypothesis of `nPlexEquivUniformHypergraph`).
-/

public section

namespace Papers.arxiv_2601_04258

open scoped Pointwise

/-! ### 1. Simplicial $n$-plexes -/

section SimplicialNPlex

variable {V : Type*}

/-- A finite vertex subset `s` is a **maximal simplex** of an abstract simplicial complex `K` if
`s ∈ K` and no strictly larger face of `K` contains `s`. -/
def IsMaximalSimplex (K : AbstractSimplicialComplex V) (s : Finset V) : Prop :=
  s ∈ K ∧ ∀ t ∈ K, s ⊆ t → t = s

/-- Definitional unfolding of `IsMaximalSimplex K s`. -/
theorem isMaximalSimplex_def (K : AbstractSimplicialComplex V) (s : Finset V) :
    IsMaximalSimplex K s = (s ∈ K ∧ ∀ t ∈ K, s ⊆ t → t = s) := by rfl

/-- Characterization of `IsMaximalSimplex K s`. -/
@[simp, grind =]
theorem isMaximalSimplex_iff {K : AbstractSimplicialComplex V} {s : Finset V} :
    IsMaximalSimplex K s ↔ s ∈ K ∧ ∀ t ∈ K, s ⊆ t → t = s := Iff.rfl

/-- A maximal simplex belongs to the complex. -/
theorem IsMaximalSimplex.mem {K : AbstractSimplicialComplex V} {s : Finset V}
    (hs : IsMaximalSimplex K s) : s ∈ K := hs.1

/-- No face of `K` properly contains a maximal simplex `s`. -/
theorem IsMaximalSimplex.eq_of_subset {K : AbstractSimplicialComplex V} {s t : Finset V}
    (hs : IsMaximalSimplex K s) (ht : t ∈ K) (hst : s ⊆ t) : t = s := hs.2 t ht hst

/-- An abstract simplicial complex `K` is an **`n`-plex** (`IsNPlex n K`) if every face has
cardinality at most `n + 1` (dimension at most `n`) and every maximal simplex has cardinality
`n + 1` or `1` (dimension `n` or `0`). -/
def IsNPlex (n : ℕ) (K : AbstractSimplicialComplex V) : Prop :=
  (∀ s ∈ K, s.card ≤ n + 1) ∧
    ∀ s : Finset V, IsMaximalSimplex K s → s.card = n + 1 ∨ s.card = 1

/-- Definitional unfolding of `IsNPlex n K`. -/
theorem isNPlex_def (n : ℕ) (K : AbstractSimplicialComplex V) :
    IsNPlex n K = ((∀ s ∈ K, s.card ≤ n + 1) ∧
      ∀ s : Finset V, IsMaximalSimplex K s → s.card = n + 1 ∨ s.card = 1) := by rfl

/-- Characterization of `IsNPlex n K`. -/
@[simp, grind =]
theorem isNPlex_iff {n : ℕ} {K : AbstractSimplicialComplex V} :
    IsNPlex n K ↔ (∀ s ∈ K, s.card ≤ n + 1) ∧
      ∀ s : Finset V, IsMaximalSimplex K s → s.card = n + 1 ∨ s.card = 1 := Iff.rfl

/-- Every face of an `n`-plex has cardinality at most `n + 1`. -/
theorem IsNPlex.card_le {n : ℕ} {K : AbstractSimplicialComplex V} (hK : IsNPlex n K)
    {s : Finset V} (hs : s ∈ K) : s.card ≤ n + 1 := hK.1 s hs

/-- Every maximal simplex of an `n`-plex has cardinality `n + 1` or `1`. -/
theorem IsNPlex.maximal_card {n : ℕ} {K : AbstractSimplicialComplex V} (hK : IsNPlex n K)
    {s : Finset V} (hs : IsMaximalSimplex K s) : s.card = n + 1 ∨ s.card = 1 := hK.2 s hs

/-- Every face `s ∈ K` of a complex whose faces have bounded cardinality is contained in a maximal
simplex of `K`. -/
private theorem exists_isMaximalSimplex_of_bdd {n : ℕ} {K : AbstractSimplicialComplex V}
    (hbdd : ∀ f ∈ K, f.card ≤ n + 1) {s : Finset V} (hs : s ∈ K) :
    ∃ t : Finset V, IsMaximalSimplex K t ∧ s ⊆ t := by
  classical
  let P : ℕ → Prop := fun d ↦ ∃ t ∈ K, s ⊆ t ∧ n + 1 - t.card = d
  have hP : ∃ d, P d := ⟨n + 1 - s.card, s, hs, Finset.Subset.rfl, rfl⟩
  obtain ⟨t, htK, hst, htd⟩ := Nat.find_spec hP
  refine ⟨t, isMaximalSimplex_iff.mpr ⟨htK, fun u huK htu ↦ ?_⟩, hst⟩
  have hle : n + 1 - u.card ≤ Nat.find hP := by
    rw [← htd]
    exact Nat.sub_le_sub_left (Finset.card_le_card htu) (n + 1)
  have hmin : Nat.find hP ≤ n + 1 - u.card := Nat.find_min' hP ⟨u, huK, hst.trans htu, rfl⟩
  have heq_sub : n + 1 - u.card = n + 1 - t.card := le_antisymm (hle.trans_eq htd.symm)
    (htd.symm ▸ hmin)
  have hu_le : u.card ≤ n + 1 := hbdd u huK
  have ht_le : t.card ≤ n + 1 := hbdd t htK
  have hcard : u.card = t.card := by omega
  exact (Finset.eq_of_subset_of_card_le htu hcard.le).symm

/-- A bundled simplicial **$n$-plex** on vertex type `V`. -/
@[ext]
structure NPlex (n : ℕ) (V : Type*) where
  /-- The underlying abstract simplicial complex. -/
  toComplex : AbstractSimplicialComplex V
  /-- Proof that `toComplex` is an `n`-plex. -/
  isNPlex : IsNPlex n toComplex

end SimplicialNPlex

namespace NPlex

section SimplicesAndMap

variable {n : ℕ} {U V W : Type*}

/-- The finset of `n`-dimensional simplices (`(n + 1)`-element faces) of `K : NPlex n V`. -/
noncomputable def nSimplices [Fintype V] (K : NPlex n V) : Finset (Finset V) :=
  let _ := Classical.propDecidable
  (Finset.univ.powersetCard (n + 1)).filter (· ∈ K.toComplex)

/-- Definitional unfolding of `K.nSimplices`. -/
theorem nSimplices_def [Fintype V] (K : NPlex n V) :
    K.nSimplices =
      let _ := Classical.propDecidable
      (Finset.univ.powersetCard (n + 1)).filter (· ∈ K.toComplex) := by rfl

/-- Membership characterization of `K.nSimplices`. -/
@[simp, grind =]
theorem mem_nSimplices_iff [Fintype V] {K : NPlex n V} {s : Finset V} :
    s ∈ K.nSimplices ↔ s ∈ K.toComplex ∧ s.card = n + 1 := by
  classical
  rw [nSimplices_def]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun ⟨hcard, hmem⟩ ↦ ⟨hmem, hcard⟩, fun ⟨hmem, hcard⟩ ↦ ⟨hcard, hmem⟩⟩

/-- Every `n`-simplex of `K` has cardinality `n + 1`. -/
theorem card_mem_nSimplices [Fintype V] {K : NPlex n V} {s : Finset V} (hs : s ∈ K.nSimplices) :
    s.card = n + 1 := (mem_nSimplices_iff.mp hs).2

/-- The number of `n`-dimensional simplices of `K : NPlex n V`. -/
noncomputable def numNSimplices [Fintype V] (K : NPlex n V) : ℕ :=
  K.nSimplices.card

/-- Definitional unfolding of `K.numNSimplices`. -/
theorem numNSimplices_def [Fintype V] (K : NPlex n V) :
    K.numNSimplices = K.nSimplices.card := by rfl

/-- An `n`-plex on a finite vertex type `V` has at most `(|V|).choose (n + 1)` simplices of
dimension `n`. -/
theorem numNSimplices_le_choose [Fintype V] (K : NPlex n V) :
    K.numNSimplices ≤ (Fintype.card V).choose (n + 1) := by
  classical
  rw [numNSimplices_def, nSimplices_def]
  calc
    ((Finset.univ.powersetCard (n + 1)).filter (· ∈ K.toComplex)).card ≤
        (Finset.univ.powersetCard (n + 1)).card := Finset.card_filter_le _ _
    _ = (Fintype.card V).choose (n + 1) := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- Extensionality for `NPlex` via face membership in `toComplex`. -/
theorem ext_faces {K L : NPlex n V} (h : ∀ s : Finset V, s ∈ K.toComplex ↔ s ∈ L.toComplex) :
    K = L := by
  ext s; exact h s

/-- Pushforward `K.mapEquiv φ` of an `n`-plex `K` along a vertex bijection `φ : U ≃ V`. -/
def mapEquiv (φ : U ≃ V) (K : NPlex n U) : NPlex n V where
  toComplex :=
    { faces := { s : Finset V | s.map φ.symm.toEmbedding ∈ K.toComplex }
      isRelLowerSet_faces := fun {s} hs ↦ by
        refine ⟨?_, fun t hts ht ↦ ?_⟩
        · exact Finset.map_nonempty.mp (K.toComplex.isRelLowerSet_faces hs).1
        · exact (K.toComplex.isRelLowerSet_faces hs).2
            (Finset.map_subset_map.mpr hts) (Finset.map_nonempty.mpr ht)
      singleton_mem := fun v ↦ by
        change ({v} : Finset V).map φ.symm.toEmbedding ∈ K.toComplex
        rw [Finset.map_singleton]
        exact K.toComplex.singleton_mem (φ.symm v) }
  isNPlex := by
    refine isNPlex_iff.mpr ⟨fun s hs ↦ ?_, fun s hsmax ↦ ?_⟩
    · simpa [Finset.card_map] using K.isNPlex.card_le hs
    · have hsmax' : IsMaximalSimplex K.toComplex (s.map φ.symm.toEmbedding) := by
        refine isMaximalSimplex_iff.mpr ⟨hsmax.mem, fun t ht hsub ↦ ?_⟩
        have ht' : t.map φ.toEmbedding ∈ ({ u : Finset V |
            u.map φ.symm.toEmbedding ∈ K.toComplex } : Set (Finset V)) := by
          change (t.map φ.toEmbedding).map φ.symm.toEmbedding ∈ K.toComplex
          have hmap : (t.map φ.toEmbedding).map φ.symm.toEmbedding = t := by ext x; simp
          rwa [hmap]
        have hsub' : s ⊆ t.map φ.toEmbedding := fun v hv ↦
          Finset.mem_map.mpr ⟨φ.symm v, hsub (Finset.mem_map_of_mem _ hv), φ.apply_symm_apply v⟩
        have heq : t.map φ.toEmbedding = s := hsmax.eq_of_subset ht' hsub'
        calc
          t = (t.map φ.toEmbedding).map φ.symm.toEmbedding := by ext x; simp
          _ = s.map φ.symm.toEmbedding := by rw [heq]
      simpa [Finset.card_map] using K.isNPlex.maximal_card hsmax'

/-- Membership of a simplex `s` in `(K.mapEquiv φ).toComplex`. -/
@[simp, grind =]
theorem mem_mapEquiv_iff {φ : U ≃ V} {K : NPlex n U} {s : Finset V} :
    s ∈ (K.mapEquiv φ).toComplex ↔ s.map φ.symm.toEmbedding ∈ K.toComplex := by rfl

/-- Pushing forward along `φ` preserves face membership on `s.map φ.toEmbedding`. -/
@[grind =]
theorem map_mem_mapEquiv_iff {φ : U ≃ V} {K : NPlex n U} {s : Finset U} :
    s.map φ.toEmbedding ∈ (K.mapEquiv φ).toComplex ↔ s ∈ K.toComplex := by
  rw [mem_mapEquiv_iff]
  have hmap : (s.map φ.toEmbedding).map φ.symm.toEmbedding = s := by ext x; simp
  rw [hmap]

/-- Pushing forward along `Equiv.refl U` is the identity. -/
@[simp, grind =]
theorem mapEquiv_id (K : NPlex n U) : K.mapEquiv (Equiv.refl U) = K := by
  refine ext_faces fun s ↦ ?_
  rw [mem_mapEquiv_iff]
  simp

/-- Composition law for `NPlex.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_trans (φ : U ≃ V) (ψ : V ≃ W) (K : NPlex n U) :
    (K.mapEquiv φ).mapEquiv ψ = K.mapEquiv (φ.trans ψ) := by
  refine ext_faces fun s ↦ ?_
  rw [mem_mapEquiv_iff, mem_mapEquiv_iff, mem_mapEquiv_iff]
  have hmap : (s.map ψ.symm.toEmbedding).map φ.symm.toEmbedding =
      s.map (φ.trans ψ).symm.toEmbedding := by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_trans_apply]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨ψ.symm w, ⟨w, hw, rfl⟩, rfl⟩
  rw [hmap]

/-- Pushing forward along a bijection preserves `n`-simplex counts. -/
@[simp, grind =]
theorem numNSimplices_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V) (K : NPlex n U) :
    (K.mapEquiv φ).numNSimplices = K.numNSimplices := by
  rw [numNSimplices_def, numNSimplices_def]
  refine Finset.card_bij (fun s _ ↦ s.map φ.symm.toEmbedding) ?_
    (fun _ _ _ _ hEq ↦ (Finset.mapEmbedding φ.symm.toEmbedding).injective hEq) ?_
  · intro s hs
    rcases mem_nSimplices_iff.mp hs with ⟨hmem, hcard⟩
    exact mem_nSimplices_iff.mpr ⟨mem_mapEquiv_iff.mp hmem, by simpa using hcard⟩
  · intro s hs
    rcases mem_nSimplices_iff.mp hs with ⟨hmem, hcard⟩
    refine ⟨s.map φ.toEmbedding, mem_nSimplices_iff.mpr
      ⟨map_mem_mapEquiv_iff.mpr hmem, by simpa using hcard⟩, ?_⟩
    ext x; simp

end SimplicesAndMap

section Isomorphism

variable {n : ℕ} {U V W : Type*}

/-- An **isomorphism** `φ : K.Iso L` between `n`-plexes `K` on `U` and `L` on `V`: a vertex
bijection `U ≃ V` preserving and reflecting all simplices. -/
@[ext]
structure Iso (K : NPlex n U) (L : NPlex n V) extends U ≃ V where
  /-- A finite vertex subset `s ⊆ U` is a simplex of `K` iff `s.map toEquiv.toEmbedding` is a
  simplex of `L`. -/
  mem_faces_iff :
    ∀ ⦃s : Finset U⦄, s ∈ K.toComplex ↔ s.map toEquiv.toEmbedding ∈ L.toComplex

/-- `NPlex.Iso` coerces to vertex maps `U → V`. -/
instance instFunLikeIso (K : NPlex n U) (L : NPlex n V) : FunLike (K.Iso L) U V where
  coe φ := φ.toEquiv
  coe_injective := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h; obtain rfl : e₁ = e₂ := DFunLike.coe_injective h; rfl

/-- `NPlex.Iso` forms an `EquivLike` family of vertex bijections. -/
instance instEquivLikeIso (K : NPlex n U) (L : NPlex n V) : EquivLike (K.Iso L) U V :=
  ⟨fun φ ↦ φ.toEquiv, fun φ ↦ φ.toEquiv.symm, fun φ ↦ φ.toEquiv.left_inv,
   fun φ ↦ φ.toEquiv.right_inv, fun _ _ h _ ↦ DFunLike.coe_injective h⟩

/-- Coercion of `φ.toEquiv` matches coercion of `φ : K.Iso L`. -/
@[simp]
theorem Iso.coe_toEquiv {K : NPlex n U} {L : NPlex n V} (φ : K.Iso L) :
    (φ.toEquiv : U → V) = φ := by rfl

/-- Pushing forward along `φ.toEquiv` preserves face membership for `φ : K.Iso L`. -/
@[simp, grind =]
theorem Iso.map_mem_faces_iff {K : NPlex n U} {L : NPlex n V} (φ : K.Iso L) {s : Finset U} :
    s.map φ.toEquiv.toEmbedding ∈ L.toComplex ↔ s ∈ K.toComplex := (φ.mem_faces_iff (s := s)).symm

/-- The identity isomorphism of an `n`-plex `K`. -/
def Iso.refl (K : NPlex n U) : K.Iso K := ⟨Equiv.refl U, fun _ ↦ by simp⟩

/-- The underlying equivalence of `Iso.refl K` is `Equiv.refl U`. -/
@[simp, grind =]
theorem Iso.refl_toEquiv (K : NPlex n U) : (Iso.refl K).toEquiv = Equiv.refl U := by rfl

/-- Applying `Iso.refl K` fixes every vertex. -/
@[simp, grind =]
theorem Iso.refl_apply (K : NPlex n U) (u : U) : Iso.refl K u = u := by rfl

/-- The inverse isomorphism `φ.symm : L.Iso K`. -/
def Iso.symm {K : NPlex n U} {L : NPlex n V} (φ : K.Iso L) : L.Iso K where
  toEquiv := φ.toEquiv.symm
  mem_faces_iff s := by
    rw [φ.mem_faces_iff]
    have hmap : (s.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = s := by ext v; simp
    rw [hmap]

/-- The underlying equivalence of `φ.symm` is `φ.toEquiv.symm`. -/
@[simp, grind =]
theorem Iso.symm_toEquiv {K : NPlex n U} {L : NPlex n V} (φ : K.Iso L) :
    φ.symm.toEquiv = φ.toEquiv.symm := by rfl

/-- Taking the inverse isomorphism twice recovers `φ`. -/
@[simp, grind =]
theorem Iso.symm_symm {K : NPlex n U} {L : NPlex n V} (φ : K.Iso L) :
    φ.symm.symm = φ := by rfl

/-- Composition `φ.trans ψ : K.Iso M` of isomorphisms `φ : K.Iso L` and `ψ : L.Iso M`. -/
def Iso.trans {K : NPlex n U} {L : NPlex n V} {M : NPlex n W}
    (φ : K.Iso L) (ψ : L.Iso M) : K.Iso M where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  mem_faces_iff s := by
    rw [φ.mem_faces_iff, ψ.mem_faces_iff]
    have hmap : (s.map φ.toEquiv.toEmbedding).map ψ.toEquiv.toEmbedding =
        s.map (φ.toEquiv.trans ψ.toEquiv).toEmbedding := by
      ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨φ.toEquiv u, ⟨u, hu, rfl⟩, rfl⟩
    rw [hmap]

/-- The underlying equivalence of `φ.trans ψ` is `φ.toEquiv.trans ψ.toEquiv`. -/
@[simp, grind =]
theorem Iso.trans_toEquiv {K : NPlex n U} {L : NPlex n V} {M : NPlex n W}
    (φ : K.Iso L) (ψ : L.Iso M) :
    (φ.trans ψ).toEquiv = φ.toEquiv.trans ψ.toEquiv := by rfl

/-- Applying `φ.trans ψ` evaluates `ψ (φ u)`. -/
@[simp, grind =]
theorem Iso.trans_apply {K : NPlex n U} {L : NPlex n V} {M : NPlex n W}
    (φ : K.Iso L) (ψ : L.Iso M) (u : U) : (φ.trans ψ) u = ψ (φ u) := by rfl

/-- The canonical isomorphism `K.Iso (K.mapEquiv φ)` induced by a bijection `φ : U ≃ V`. -/
def isoMapEquiv (φ : U ≃ V) (K : NPlex n U) : K.Iso (K.mapEquiv φ) :=
  ⟨φ, fun _ ↦ map_mem_mapEquiv_iff.symm⟩

/-- The underlying equivalence of `K.isoMapEquiv φ` is `φ`. -/
@[simp, grind =]
theorem isoMapEquiv_toEquiv (φ : U ≃ V) (K : NPlex n U) :
    (K.isoMapEquiv φ).toEquiv = φ := by rfl

/-- Applying `K.isoMapEquiv φ` evaluates `φ u`. -/
@[simp, grind =]
theorem isoMapEquiv_apply (φ : U ≃ V) (K : NPlex n U) (u : U) :
    K.isoMapEquiv φ u = φ u := by rfl

/-- Pushing `K` forward along `φ.toEquiv` for `φ : K.Iso L` yields `L`. -/
theorem Iso.mapEquiv_eq {K : NPlex n U} {L : NPlex n V} (φ : K.Iso L) :
    K.mapEquiv φ.toEquiv = L := by
  refine ext_faces fun s ↦ ?_
  rw [mem_mapEquiv_iff, ← φ.symm.map_mem_faces_iff, Iso.symm_toEquiv]

/-- Isomorphic `n`-plexes on finite vertex types have equal `n`-simplex counts. -/
theorem Iso.numNSimplices_eq [Fintype U] [Fintype V] {K : NPlex n U} {L : NPlex n V}
    (φ : K.Iso L) : K.numNSimplices = L.numNSimplices := by
  rw [← φ.mapEquiv_eq, numNSimplices_mapEquiv]

/-- Two `n`-plexes `K` and `L` are **isomorphic** (`K.IsIso L`) if `K.Iso L` is nonempty. -/
def IsIso (K : NPlex n U) (L : NPlex n V) : Prop := Nonempty (K.Iso L)

/-- Definitional unfolding of `K.IsIso L`. -/
theorem isIso_def (K : NPlex n U) (L : NPlex n V) :
    K.IsIso L = Nonempty (K.Iso L) := by rfl

/-- Characterization of `K.IsIso L` as nonemptiness of `K.Iso L`. -/
@[simp, grind =]
theorem isIso_iff {K : NPlex n U} {L : NPlex n V} :
    K.IsIso L ↔ Nonempty (K.Iso L) := Iff.rfl

/-- `n`-plex isomorphism is reflexive. -/
theorem isIso_refl (K : NPlex n U) : K.IsIso K := ⟨Iso.refl K⟩

/-- `n`-plex isomorphism is symmetric. -/
theorem IsIso.symm {K : NPlex n U} {L : NPlex n V} (h : K.IsIso L) : L.IsIso K :=
  let ⟨φ⟩ := h; ⟨φ.symm⟩

/-- `n`-plex isomorphism is transitive. -/
theorem IsIso.trans {K : NPlex n U} {L : NPlex n V} {M : NPlex n W}
    (h₁ : K.IsIso L) (h₂ : L.IsIso M) : K.IsIso M :=
  let ⟨φ⟩ := h₁; let ⟨ψ⟩ := h₂; ⟨φ.trans ψ⟩

/-- On a fixed vertex type `V`, `NPlex.IsIso` is an equivalence relation. -/
theorem isIso_equivalence : Equivalence (@IsIso n V V) :=
  ⟨isIso_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of `n`-plex isomorphism on vertex type `V`. -/
def isIsoSetoid (n : ℕ) (V : Type*) : Setoid (NPlex n V) :=
  ⟨IsIso, isIso_equivalence⟩

/-- Definitional unfolding of `NPlex.isIsoSetoid n V`. -/
theorem isIsoSetoid_def (n : ℕ) (V : Type*) :
    isIsoSetoid n V = ⟨IsIso, isIso_equivalence⟩ := by rfl

/-- Setoid relation characterization for `NPlex.isIsoSetoid`. -/
@[simp]
theorem isIsoSetoid_equiv_iff {K L : NPlex n V} :
    @HasEquiv.Equiv (NPlex n V) (@instHasEquivOfSetoid _ (isIsoSetoid n V)) K L ↔
      K.IsIso L := Iff.rfl

end Isomorphism

end NPlex

/-! ### 2. Equivalence with `(n + 1)`-uniform hypergraphs and the simple-graph bridge -/

section UniformHypergraphBridge

/-- Equivalence between `n`-plexes (`1 ≤ n`) on a finite vertex type `V` and `(n + 1)`-uniform
hypergraphs on `V`, pairing `n`-simplices with `(n + 1)`-hyperedges. -/
noncomputable def nPlexEquivUniformHypergraph (n : ℕ) (hn : 1 ≤ n) (V : Type*)
    [Fintype V] [DecidableEq V] :
    NPlex n V ≃ TauCeti.UniformHypergraph (n + 1) V where
  toFun K :=
    { edges := K.nSimplices
      edge_card := fun _ hs ↦ K.card_mem_nSimplices hs }
  invFun H :=
    { toComplex :=
        { faces := { s : Finset V | (∃ e ∈ H.edges, s.Nonempty ∧ s ⊆ e) ∨ (∃ v : V, s = {v}) }
          isRelLowerSet_faces := fun {s} hs ↦ by
            rcases hs with ⟨e, he, hsne, hse⟩ | ⟨v, rfl⟩
            · exact ⟨hsne, fun t hts ht ↦ Or.inl ⟨e, he, ht, hts.trans hse⟩⟩
            · refine ⟨Finset.singleton_nonempty v, fun t hts ht ↦ Or.inr ⟨v, ?_⟩⟩
              exact (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty
          singleton_mem := fun v ↦ Or.inr ⟨v, rfl⟩ }
      isNPlex := by
        refine isNPlex_iff.mpr ⟨fun s hs ↦ ?_, fun s hsmax ↦ ?_⟩
        · rcases hs with ⟨e, he, _, hse⟩ | ⟨v, rfl⟩
          · exact (Finset.card_le_card hse).trans_eq (H.edge_card e he)
          · simp
        · rcases hsmax.mem with ⟨e, he, _, hse⟩ | ⟨v, rfl⟩
          · have hemem : e ∈ ({ u : Finset V |
                (∃ e' ∈ H.edges, u.Nonempty ∧ u ⊆ e') ∨ (∃ v : V, u = {v}) } : Set (Finset V)) :=
              Or.inl ⟨e, he, Finset.card_pos.mp (by rw [H.edge_card e he]; omega),
                Finset.Subset.rfl⟩
            exact Or.inl (by rw [← hsmax.eq_of_subset hemem hse, H.edge_card e he])
          · exact Or.inr (Finset.card_singleton v) }
  left_inv K := by
    ext s
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro (⟨e, he, hsne, hse⟩ | ⟨v, rfl⟩)
      · exact (K.toComplex.isRelLowerSet_faces (NPlex.mem_nSimplices_iff.mp he).1).2 hse hsne
      · exact K.toComplex.singleton_mem v
    · have hsne : s.Nonempty := (K.toComplex.isRelLowerSet_faces hs).1
      obtain ⟨t, htmax, hst⟩ := exists_isMaximalSimplex_of_bdd K.isNPlex.1 hs
      rcases K.isNPlex.maximal_card htmax with htcard | htcard
      · exact Or.inl ⟨t, NPlex.mem_nSimplices_iff.mpr ⟨htmax.mem, htcard⟩, hsne, hst⟩
      · have hscard : s.card = 1 :=
          le_antisymm ((Finset.card_le_card hst).trans_eq htcard) hsne.card_pos
        exact Or.inr (Finset.card_eq_one.mp hscard)
  right_inv H := by
    ext e
    simp only [NPlex.mem_nSimplices_iff]
    change (((∃ e' ∈ H.edges, e.Nonempty ∧ e ⊆ e') ∨ (∃ v : V, e = {v})) ∧ e.card = n + 1) ↔
      e ∈ H.edges
    refine ⟨?_, fun he ↦ ⟨Or.inl ⟨e, he, Finset.card_pos.mp
      (by rw [H.edge_card e he]; omega), Finset.Subset.rfl⟩, H.edge_card e he⟩⟩
    rintro ⟨⟨e', he', _, hee'⟩ | ⟨v, rfl⟩, hcard⟩
    · rwa [Finset.eq_of_subset_of_card_le hee' (by rw [H.edge_card e' he', hcard])]
    · simp only [Finset.card_singleton] at hcard; omega

/-- The hyperedges of `nPlexEquivUniformHypergraph n hn V K` are `K.nSimplices`. -/
@[simp]
theorem edges_nPlexEquivUniformHypergraph {n : ℕ} (hn : 1 ≤ n) {V : Type*}
    [Fintype V] [DecidableEq V] (K : NPlex n V) :
    (nPlexEquivUniformHypergraph n hn V K).edges = K.nSimplices := by rfl

/-- Membership characterization of the faces of `(nPlexEquivUniformHypergraph n hn V).symm H`. -/
@[simp]
theorem mem_nPlexEquivUniformHypergraph_symm_iff {n : ℕ} (hn : 1 ≤ n) {V : Type*}
    [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph (n + 1) V) (s : Finset V) :
    s ∈ ((nPlexEquivUniformHypergraph n hn V).symm H).toComplex ↔
      (∃ e ∈ H.edges, s.Nonempty ∧ s ⊆ e) ∨ (∃ v : V, s = {v}) := by rfl

/-- The number of hyperedges of `nPlexEquivUniformHypergraph n hn V K` equals
`K.numNSimplices`. -/
theorem numNSimplices_nPlexEquivUniformHypergraph {n : ℕ} (hn : 1 ≤ n) {V : Type*}
    [Fintype V] [DecidableEq V] (K : NPlex n V) :
    (nPlexEquivUniformHypergraph n hn V K).edges.card = K.numNSimplices := by
  rw [edges_nPlexEquivUniformHypergraph, NPlex.numNSimplices_def]

/-- `nPlexEquivUniformHypergraph` intertwines equivalence pushforwards. -/
theorem nPlexEquivUniformHypergraph_mapEquiv {n : ℕ} (hn : 1 ≤ n) {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (φ : U ≃ V) (K : NPlex n U) :
    nPlexEquivUniformHypergraph n hn V (K.mapEquiv φ) =
      (nPlexEquivUniformHypergraph n hn U K).mapEquiv φ := by
  ext e
  rw [edges_nPlexEquivUniformHypergraph, NPlex.mem_nSimplices_iff, NPlex.mem_mapEquiv_iff,
    TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff, edges_nPlexEquivUniformHypergraph,
    NPlex.mem_nSimplices_iff, Finset.card_map]

/-- Two `n`-plexes (`1 ≤ n`) on finite vertex types are isomorphic if and only if their
associated `(n + 1)`-uniform hypergraphs are isomorphic. -/
theorem nPlex_isIso_iff_uniformHypergraph_isIso {n : ℕ} (hn : 1 ≤ n) {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (K : NPlex n U) (L : NPlex n V) :
    K.IsIso L ↔
      (nPlexEquivUniformHypergraph n hn U K).IsIso
        (nPlexEquivUniformHypergraph n hn V L) := by
  rw [NPlex.isIso_iff, TauCeti.UniformHypergraph.isIso_iff]
  constructor
  · rintro ⟨φ⟩
    have hmap : (nPlexEquivUniformHypergraph n hn U K).mapEquiv φ.toEquiv =
        nPlexEquivUniformHypergraph n hn V L := by
      rw [← nPlexEquivUniformHypergraph_mapEquiv hn φ.toEquiv K, φ.mapEquiv_eq]
    exact ⟨hmap ▸ (nPlexEquivUniformHypergraph n hn U K).isoMapEquiv φ.toEquiv⟩
  · rintro ⟨ψ⟩
    have hmap : nPlexEquivUniformHypergraph n hn V (K.mapEquiv ψ.toEquiv) =
        nPlexEquivUniformHypergraph n hn V L := by
      rw [nPlexEquivUniformHypergraph_mapEquiv hn ψ.toEquiv K, ψ.mapEquiv_eq]
    have hKL : K.mapEquiv ψ.toEquiv = L :=
      (nPlexEquivUniformHypergraph n hn V).injective hmap
    exact ⟨hKL ▸ K.isoMapEquiv ψ.toEquiv⟩

/-- Induced bijection between isomorphism classes of `n`-plexes (`1 ≤ n`) on `V` and isomorphism
classes of `(n + 1)`-uniform hypergraphs on `V`. -/
noncomputable def nPlexIsoQuotientEquiv (n : ℕ) (hn : 1 ≤ n) (V : Type*)
    [Fintype V] [DecidableEq V] :
    Quotient (NPlex.isIsoSetoid n V) ≃
      Quotient (⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ :
          Setoid (TauCeti.UniformHypergraph (n + 1) V)) where
  toFun := Quotient.lift (fun K ↦ Quotient.mk _ (nPlexEquivUniformHypergraph n hn V K))
    fun _ _ h ↦ Quotient.sound ((nPlex_isIso_iff_uniformHypergraph_isIso hn _ _).mp h)
  invFun := Quotient.lift
    (fun H ↦ Quotient.mk (NPlex.isIsoSetoid n V) ((nPlexEquivUniformHypergraph n hn V).symm H))
    fun _ _ h ↦ Quotient.sound <| by
      change NPlex.IsIso _ _
      rw [nPlex_isIso_iff_uniformHypergraph_isIso hn]
      change TauCeti.UniformHypergraph.IsIso _ _ at h
      simpa only [Equiv.apply_symm_apply] using h
  left_inv q := Quotient.inductionOn q fun _ ↦ by simp
  right_inv q := Quotient.inductionOn q fun _ ↦ by simp

/-- Evaluating `nPlexIsoQuotientEquiv n hn V` on the isomorphism class of `K`. -/
@[simp]
theorem nPlexIsoQuotientEquiv_mk (n : ℕ) (hn : 1 ≤ n) (V : Type*)
    [Fintype V] [DecidableEq V] (K : NPlex n V) :
    nPlexIsoQuotientEquiv n hn V (Quotient.mk (NPlex.isIsoSetoid n V) K) =
      Quotient.mk ⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ (nPlexEquivUniformHypergraph n hn V K) := by
  rfl

/-- Evaluating `(nPlexIsoQuotientEquiv n hn V).symm` on the isomorphism class of `H`. -/
@[simp]
theorem nPlexIsoQuotientEquiv_symm_mk (n : ℕ) (hn : 1 ≤ n) (V : Type*)
    [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph (n + 1) V) :
    (nPlexIsoQuotientEquiv n hn V).symm
        (Quotient.mk ⟨TauCeti.UniformHypergraph.IsIso,
          TauCeti.UniformHypergraph.isIso_equivalence⟩ H) =
      Quotient.mk (NPlex.isIsoSetoid n V) ((nPlexEquivUniformHypergraph n hn V).symm H) := by
  rfl

/-- Equivalence between `2`-uniform hypergraphs on `V` and simple graphs on `V`. -/
private noncomputable def uniformHypergraphTwoEquivSimpleGraph (V : Type*)
    [Fintype V] [DecidableEq V] :
    TauCeti.UniformHypergraph 2 V ≃ SimpleGraph V where
  toFun H :=
    { Adj := fun u v ↦ u ≠ v ∧ {u, v} ∈ H.edges
      symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  invFun G :=
    let _ := Classical.decRel G.Adj
    G.toUniformHypergraph
  left_inv H := by
    classical
    ext e
    dsimp only
    rw [@SimpleGraph.mem_toUniformHypergraph_edges _ _ _ _ (Classical.decRel _),
      SimpleGraph.isNClique_iff]
    constructor
    · rintro ⟨hclique, hcard⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      exact (hclique (by simp) (by simp) huv).2
    · intro he
      have hcard : e.card = 2 := H.edge_card e he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨fun a ha b hb hab ↦ ⟨hab, ?_⟩, hcard⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact he
      · rwa [Finset.pair_comm]
      · exact absurd rfl hab
  right_inv G := by
    classical
    ext u v
    dsimp only
    rw [@SimpleGraph.insert_mem_toUniformHypergraph_edges _ _ _ _ (Classical.decRel G.Adj)]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨G.ne_of_adj hadj, hadj⟩⟩

/-- Equivalence between `1`-plexes on `V` and simple graphs on `V`. -/
noncomputable def nPlexOneEquivSimpleGraph (V : Type*) [Fintype V] [DecidableEq V] :
    NPlex 1 V ≃ SimpleGraph V :=
  (nPlexEquivUniformHypergraph 1 le_rfl V).trans (uniformHypergraphTwoEquivSimpleGraph V)

/-- Adjacency in `nPlexOneEquivSimpleGraph V K` holds iff `u ≠ v` and `{u, v} ∈ K.toComplex`. -/
@[simp]
theorem nPlexOneEquivSimpleGraph_adj (V : Type*) [Fintype V] [DecidableEq V]
    (K : NPlex 1 V) (u v : V) :
    (nPlexOneEquivSimpleGraph V K).Adj u v ↔ u ≠ v ∧ {u, v} ∈ K.toComplex := by
  change (u ≠ v ∧ {u, v} ∈ K.nSimplices) ↔ u ≠ v ∧ {u, v} ∈ K.toComplex
  rw [NPlex.mem_nSimplices_iff]
  exact ⟨fun ⟨hne, hmem, _⟩ ↦ ⟨hne, hmem⟩,
    fun ⟨hne, hmem⟩ ↦ ⟨hne, hmem, Finset.card_pair hne⟩⟩

/-- Face membership in the `1`-plex `(nPlexOneEquivSimpleGraph V).symm G` associated to a simple
graph `G`: `s` is a face iff it is a singleton `{v}` or an edge `{u, v}` of `G`. -/
@[simp]
theorem mem_nPlexOneEquivSimpleGraph_symm_iff (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) :
    s ∈ ((nPlexOneEquivSimpleGraph V).symm G).toComplex ↔
      (∃ u v : V, G.Adj u v ∧ s = {u, v}) ∨ (∃ v : V, s = {v}) := by
  classical
  change s ∈ ((nPlexEquivUniformHypergraph 1 le_rfl V).symm
      (let _ := Classical.decRel G.Adj; G.toUniformHypergraph)).toComplex ↔ _
  rw [mem_nPlexEquivUniformHypergraph_symm_iff]
  constructor
  · rintro (⟨e, he, hsne, hse⟩ | ⟨v, rfl⟩)
    · rw [@SimpleGraph.mem_toUniformHypergraph_edges _ _ _ _ (Classical.decRel G.Adj),
        SimpleGraph.isNClique_iff] at he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.2
      have hadj : G.Adj u v := he.1 (by simp) (by simp) huv
      have hpos : 1 ≤ s.card := hsne.card_pos
      have hle : s.card ≤ 2 := (Finset.card_le_card hse).trans_eq (Finset.card_pair huv)
      rcases Nat.eq_or_lt_of_le hle with h2 | hlt
      · exact Or.inl ⟨u, v, hadj,
          Finset.eq_of_subset_of_card_le hse (by rw [Finset.card_pair huv, h2])⟩
      · exact Or.inr (Finset.card_eq_one.mp (by omega))
    · exact Or.inr ⟨v, rfl⟩
  · rintro (⟨u, v, hadj, rfl⟩ | ⟨v, rfl⟩)
    · refine Or.inl ⟨{u, v}, ?_, Finset.insert_nonempty u {v}, Finset.Subset.rfl⟩
      rwa [@SimpleGraph.insert_mem_toUniformHypergraph_edges _ _ _ _ (Classical.decRel G.Adj)]
    · exact Or.inr ⟨v, rfl⟩

/-- The `2`-uniform hypergraph associated to a `1`-plex `K` coincides with
`(nPlexOneEquivSimpleGraph V K).toUniformHypergraph`. -/
theorem nPlexEquivUniformHypergraph_one_eq (V : Type*) [Fintype V] [DecidableEq V]
    (K : NPlex 1 V) [DecidableRel (nPlexOneEquivSimpleGraph V K).Adj] :
    nPlexEquivUniformHypergraph 1 le_rfl V K =
      (nPlexOneEquivSimpleGraph V K).toUniformHypergraph := by
  ext e
  rw [edges_nPlexEquivUniformHypergraph, SimpleGraph.mem_toUniformHypergraph_edges,
    SimpleGraph.isNClique_iff]
  constructor
  · intro he
    have hcard : e.card = 2 := K.card_mem_nSimplices he
    refine ⟨fun a ha b hb hab ↦ ?_, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [nPlexOneEquivSimpleGraph_adj]
    refine ⟨hab, ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact (NPlex.mem_nSimplices_iff.mp he).1
    · rw [Finset.pair_comm]; exact (NPlex.mem_nSimplices_iff.mp he).1
    · exact absurd rfl hab
  · rintro ⟨hclique, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    have hadj : (nPlexOneEquivSimpleGraph V K).Adj u v := hclique (by simp) (by simp) huv
    rw [nPlexOneEquivSimpleGraph_adj] at hadj
    exact NPlex.mem_nSimplices_iff.mpr ⟨hadj.2, hcard⟩

/-- Face membership in any `1`-plex `K` in terms of its associated simple graph. -/
private theorem mem_nPlexOne_faces_iff {V : Type*} [Fintype V] [DecidableEq V]
    (K : NPlex 1 V) (s : Finset V) :
    s ∈ K.toComplex ↔
      (∃ u v : V, (nPlexOneEquivSimpleGraph V K).Adj u v ∧ s = {u, v}) ∨ (∃ v : V, s = {v}) := by
  conv_lhs => rw [← (nPlexOneEquivSimpleGraph V).symm_apply_apply K]
  exact mem_nPlexOneEquivSimpleGraph_symm_iff V (nPlexOneEquivSimpleGraph V K) s

/-- Equivalence between `1`-plex isomorphisms `K.Iso L` and simple-graph isomorphisms
`nPlexOneEquivSimpleGraph U K ≃g nPlexOneEquivSimpleGraph V L`. -/
noncomputable def nPlexOneIsoEquivSimpleGraphIso {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (K : NPlex 1 U) (L : NPlex 1 V) :
    K.Iso L ≃ (nPlexOneEquivSimpleGraph U K ≃g nPlexOneEquivSimpleGraph V L) where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        rw [nPlexOneEquivSimpleGraph_adj, nPlexOneEquivSimpleGraph_adj, φ.toEquiv.injective.ne_iff]
        have hpair : ({u, v} : Finset U).map φ.toEquiv.toEmbedding =
            {φ.toEquiv u, φ.toEquiv v} := by
          ext w; simp
        rw [← hpair, φ.map_mem_faces_iff] }
  invFun ψ :=
    let e : U ≃ V := ψ.toEquiv
    { toEquiv := e
      mem_faces_iff := fun {s} ↦ by
        rw [mem_nPlexOne_faces_iff K s, mem_nPlexOne_faces_iff L (s.map e.toEmbedding)]
        have hinv : (s.map e.toEmbedding).map e.symm.toEmbedding = s := by ext x; simp
        constructor
        · rintro (⟨u, v, hadj, rfl⟩ | ⟨u, rfl⟩)
          · refine Or.inl ⟨e u, e v, ψ.map_rel_iff.mpr hadj, ?_⟩
            ext w; simp
          · exact Or.inr ⟨e u, Finset.map_singleton e.toEmbedding u⟩
        · rintro (⟨u', v', hadj', hmap⟩ | ⟨u', hmap⟩)
          · refine Or.inl ⟨e.symm u', e.symm v', ψ.symm.map_rel_iff.mpr hadj', ?_⟩
            rw [← hinv, hmap]
            ext x; simp
          · refine Or.inr ⟨e.symm u', ?_⟩
            rw [← hinv, hmap]
            exact Finset.map_singleton e.symm.toEmbedding u' }
  left_inv _ := DFunLike.coe_injective rfl
  right_inv _ := DFunLike.coe_injective rfl

/-- Applying `nPlexOneIsoEquivSimpleGraphIso K L φ` evaluates `φ u`. -/
@[simp]
theorem nPlexOneIsoEquivSimpleGraphIso_apply {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (K : NPlex 1 U) (L : NPlex 1 V) (φ : K.Iso L) (u : U) :
    nPlexOneIsoEquivSimpleGraphIso K L φ u = φ u := by rfl

/-- Two `1`-plexes on finite vertex types are isomorphic if and only if their associated simple
graphs are isomorphic. -/
theorem nPlexOne_isIso_iff_simpleGraph_iso {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (K : NPlex 1 U) (L : NPlex 1 V) :
    K.IsIso L ↔ Nonempty (nPlexOneEquivSimpleGraph U K ≃g nPlexOneEquivSimpleGraph V L) := by
  rw [NPlex.isIso_iff]
  exact Equiv.nonempty_congr (nPlexOneIsoEquivSimpleGraphIso K L)

end UniformHypergraphBridge

/-! ### 3. Induced subset permutations, $r$-groups, and complement symmetry -/

section RGroup

/-- The permutation $\alpha'$ of $r$-element subsets `Set.powersetCard X r` induced by a vertex
permutation `α : Equiv.Perm X`, sending each $r$-subset $s$ to its image $\alpha(s)$. -/
def inducedPerm {X : Type*} [DecidableEq X] (r : ℕ) (α : Equiv.Perm X) :
    Equiv.Perm (Set.powersetCard X r) :=
  MulAction.toPerm α

/-- Definitional unfolding of `inducedPerm r α`. -/
theorem inducedPerm_def {X : Type*} [DecidableEq X] (r : ℕ) (α : Equiv.Perm X) :
    inducedPerm r α = MulAction.toPerm α := by rfl

/-- Action characterization of `inducedPerm r α s`. -/
theorem inducedPerm_apply {X : Type*} [DecidableEq X] (r : ℕ) (α : Equiv.Perm X)
    (s : Set.powersetCard X r) :
    inducedPerm r α s = α • s := by rfl

/-- Explicit subset-image formula for the induced permutation $\alpha'$:
$\alpha'\{i_1, \dots, i_r\} = \{\alpha i_1, \dots, \alpha i_r\}$. -/
@[simp]
theorem coe_inducedPerm_apply {X : Type*} [DecidableEq X] (r : ℕ) (α : Equiv.Perm X)
    (s : Set.powersetCard X r) :
    ((inducedPerm r α s : Set.powersetCard X r) : Finset X) = (s : Finset X).image α := by
  rw [inducedPerm_def, MulAction.toPerm_apply, Set.powersetCard.coe_smul]
  ext x
  simp [Finset.mem_smul_finset, Equiv.Perm.smul_def]

/-- Membership in `inducedPerm r α s` holds at `α x` iff `x ∈ s`. -/
@[simp]
theorem apply_mem_inducedPerm_iff {X : Type*} [DecidableEq X] {r : ℕ} (α : Equiv.Perm X)
    (s : Set.powersetCard X r) (x : X) :
    α x ∈ inducedPerm r α s ↔ x ∈ s := by
  rw [← Set.powersetCard.mem_coe_iff, coe_inducedPerm_apply, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ α.injective hyx ▸ Set.powersetCard.mem_coe_iff.mp hy,
    fun hx ↦ ⟨x, Set.powersetCard.mem_coe_iff.mpr hx, rfl⟩⟩

/-- The identity permutation induces the identity permutation on $r$-subsets. -/
@[simp]
theorem inducedPerm_one {X : Type*} [DecidableEq X] (r : ℕ) :
    inducedPerm r (1 : Equiv.Perm X) = 1 := by
  rw [inducedPerm_def, MulAction.toPerm_one]

/-- `inducedPerm r` preserves permutation multiplication. -/
@[simp]
theorem inducedPerm_mul {X : Type*} [DecidableEq X] (r : ℕ) (α β : Equiv.Perm X) :
    inducedPerm r (α * β) = inducedPerm r α * inducedPerm r β := by
  rw [inducedPerm_def, inducedPerm_def, inducedPerm_def, ← MulAction.toPermHom_apply, map_mul,
    MulAction.toPermHom_apply, MulAction.toPermHom_apply]

/-- `inducedPerm r` commutes with permutation inversion. -/
@[simp]
theorem inducedPerm_inv {X : Type*} [DecidableEq X] (r : ℕ) (α : Equiv.Perm X) :
    inducedPerm r α⁻¹ = (inducedPerm r α)⁻¹ := by
  rw [inducedPerm_def, inducedPerm_def, ← MulAction.toPermHom_apply, map_inv,
    MulAction.toPermHom_apply]

/-- `inducedPerm r` commutes with natural-number powers: $(\beta^m)' = (\beta')^m$. -/
@[simp]
theorem inducedPerm_pow {X : Type*} [DecidableEq X] (r : ℕ) (α : Equiv.Perm X) (m : ℕ) :
    inducedPerm r (α ^ m) = inducedPerm r α ^ m := by
  rw [inducedPerm_def, inducedPerm_def, ← MulAction.toPermHom_apply, map_pow,
    MulAction.toPermHom_apply]

/-- `inducedPerm r` commutes with conjugation. -/
theorem inducedPerm_conj {X : Type*} [DecidableEq X] (r : ℕ) (g α : Equiv.Perm X) :
    inducedPerm r (g * α * g⁻¹) = inducedPerm r g * inducedPerm r α * (inducedPerm r g)⁻¹ := by
  rw [inducedPerm_mul, inducedPerm_mul, inducedPerm_inv]

/-- For a subgroup element `a : A`, `MulAction.toPermHom A (Set.powersetCard X r) a` agrees with
`inducedPerm r a.1`. -/
theorem toPermHom_subgroup_eq_inducedPerm {X : Type*} [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) (r : ℕ) (a : A) :
    MulAction.toPermHom A (Set.powersetCard X r) a = inducedPerm r a.1 := by
  ext s x
  simp [MulAction.toPermHom_apply, MulAction.toPerm_apply, Subgroup.smul_def, inducedPerm_apply]

/-- The **$r$-group** $A^{(r)}$ of a permutation group `A : Subgroup (Equiv.Perm X)`: the subgroup
of `Equiv.Perm (Set.powersetCard X r)` consisting of the induced permutations $\alpha'$ for
$\alpha \in A$. -/
def rGroup {X : Type*} [DecidableEq X] (A : Subgroup (Equiv.Perm X)) (r : ℕ) :
    Subgroup (Equiv.Perm (Set.powersetCard X r)) :=
  (MulAction.toPermHom A (Set.powersetCard X r)).range

/-- Definitional unfolding of `rGroup A r`. -/
theorem rGroup_def {X : Type*} [DecidableEq X] (A : Subgroup (Equiv.Perm X)) (r : ℕ) :
    rGroup A r = (MulAction.toPermHom A (Set.powersetCard X r)).range := by rfl

/-- Membership characterization for the $r$-group $A^{(r)}$. -/
@[simp]
theorem mem_rGroup_iff {X : Type*} [DecidableEq X] {A : Subgroup (Equiv.Perm X)} {r : ℕ}
    {σ : Equiv.Perm (Set.powersetCard X r)} :
    σ ∈ rGroup A r ↔ ∃ α ∈ A, inducedPerm r α = σ := by
  rw [rGroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, a.2, (toPermHom_subgroup_eq_inducedPerm A r a).symm⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨⟨α, hα⟩, toPermHom_subgroup_eq_inducedPerm A r ⟨α, hα⟩⟩

/-- For every $\alpha \in A$, the induced permutation $\alpha'$ belongs to $A^{(r)}$. -/
theorem inducedPerm_mem_rGroup {X : Type*} [DecidableEq X] {A : Subgroup (Equiv.Perm X)}
    (r : ℕ) {α : Equiv.Perm X} (hα : α ∈ A) :
    inducedPerm r α ∈ rGroup A r :=
  mem_rGroup_iff.mpr ⟨α, hα, rfl⟩

/-- Decidable membership in `rGroup A r` on a finite carrier `X`. -/
instance instDecidablePredMemRGroup {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) [Fintype A] (r : ℕ) :
    DecidablePred (· ∈ rGroup A r) :=
  fun σ ↦ decidable_of_iff (∃ a : A, inducedPerm r a.1 = σ) <| by
    change (∃ a : A, inducedPerm r a.1 = σ) ↔ σ ∈ rGroup A r
    rw [mem_rGroup_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, a.2, ha⟩, fun ⟨α, hα, h⟩ ↦ ⟨⟨α, hα⟩, h⟩⟩

/-- The **symmetric $r$-group** $S_p^{(r)}$: the $r$-group of the full symmetric group on
`Fin p`. -/
def symRGroup (p r : ℕ) : Subgroup (Equiv.Perm (Set.powersetCard (Fin p) r)) :=
  rGroup ⊤ r

/-- Definitional unfolding of `symRGroup p r`. -/
theorem symRGroup_def (p r : ℕ) :
    symRGroup p r = rGroup (⊤ : Subgroup (Equiv.Perm (Fin p))) r := by rfl

/-- Membership characterization for `symRGroup p r`. -/
@[simp]
theorem mem_symRGroup_iff {p r : ℕ} {σ : Equiv.Perm (Set.powersetCard (Fin p) r)} :
    σ ∈ symRGroup p r ↔ ∃ α : Equiv.Perm (Fin p), inducedPerm r α = σ := by
  rw [symRGroup_def, mem_rGroup_iff]
  simp

/-- Every permutation `α : Equiv.Perm (Fin p)` induces an element of `symRGroup p r`. -/
theorem inducedPerm_mem_symRGroup (p r : ℕ) (α : Equiv.Perm (Fin p)) :
    inducedPerm r α ∈ symRGroup p r :=
  mem_symRGroup_iff.mpr ⟨α, rfl⟩

/-- `symRGroup p r` coincides with the range of
`MulAction.toPermHom (Equiv.Perm (Fin p)) (Set.powersetCard (Fin p) r)`. -/
theorem symRGroup_eq_range (p r : ℕ) :
    symRGroup p r =
      (MulAction.toPermHom (Equiv.Perm (Fin p)) (Set.powersetCard (Fin p) r)).range := by
  ext σ
  rw [mem_symRGroup_iff, MonoidHom.mem_range]
  rfl

/-- Decidable membership in `symRGroup p r`. -/
instance instDecidablePredMemSymRGroup (p r : ℕ) :
    DecidablePred (· ∈ symRGroup p r) :=
  fun σ ↦ decidable_of_iff (∃ α : Equiv.Perm (Fin p), inducedPerm r α = σ) mem_symRGroup_iff.symm

/-- The type $X^{(r)}$ of $r$-element subsets of a finite set `X` is nonempty if and only if
`r ≤ Fintype.card X`. -/
theorem nonempty_powersetCard_iff {X : Type*} [Fintype X] {r : ℕ} :
    Nonempty (Set.powersetCard X r) ↔ r ≤ Fintype.card X :=
  Set.powersetCard.nonempty_iff

/-- Helper congruence for `MulAction.cycleIndex` across equal subgroups of `Equiv.Perm Y`. -/
private theorem cycleIndex_congr_subgroup_eq {Y : Type*} [Fintype Y]
    {H₁ H₂ : Subgroup (Equiv.Perm Y)} [Fintype H₁] [Fintype H₂] (h : H₁ = H₂) :
    MulAction.cycleIndex H₁ Y = MulAction.cycleIndex H₂ Y :=
  (MulAction.cycleIndex_congr (MulEquiv.subgroupCongr h) (Equiv.refl Y) fun _ _ ↦ rfl).symm

/-- The cycle index of the $r$-group $A^{(r)}$ acting naturally on `Set.powersetCard X r` equals
the cycle index of `A` acting on `Set.powersetCard X r`. -/
theorem cycleIndex_rGroup_eq {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) [Fintype A] (r : ℕ) :
    MulAction.cycleIndex (rGroup A r) (Set.powersetCard X r) =
      MulAction.cycleIndex A (Set.powersetCard X r) := by
  let _ : Fintype (MulAction.toPermHom A (Set.powersetCard X r)).range :=
    Fintype.ofEquiv _ (MulEquiv.subgroupCongr (rGroup_def A r)).toEquiv
  exact (cycleIndex_congr_subgroup_eq (rGroup_def A r)).trans
    (MulAction.cycleIndex_eq_cycleIndex_range A (Set.powersetCard X r))

/-- Pólya polynomial substitution for `rGroup A r` agrees with that of `A` acting on
`Set.powersetCard X r`. -/
theorem cycleIndexSubst_rGroup_eq {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) [Fintype A] (r : ℕ)
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    MulAction.cycleIndexSubst (rGroup A r) (Set.powersetCard X r) f =
      MulAction.cycleIndexSubst A (Set.powersetCard X r) f := by
  rw [MulAction.cycleIndexSubst_def, MulAction.cycleIndexSubst_def, cycleIndex_rGroup_eq]

/-- The cycle index of the symmetric $r$-group $S_p^{(r)}$ acting on
`Set.powersetCard (Fin p) r` equals the cycle index of `Equiv.Perm (Fin p)` acting on
`Set.powersetCard (Fin p) r`. -/
theorem cycleIndex_symRGroup_eq (p r : ℕ) :
    MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r) =
      MulAction.cycleIndex (Equiv.Perm (Fin p)) (Set.powersetCard (Fin p) r) := by
  let _ : Fintype
      (MulAction.toPermHom (Equiv.Perm (Fin p)) (Set.powersetCard (Fin p) r)).range :=
    Fintype.ofEquiv _ (MulEquiv.subgroupCongr (symRGroup_eq_range p r)).toEquiv
  exact (cycleIndex_congr_subgroup_eq (symRGroup_eq_range p r)).trans
    (MulAction.cycleIndex_eq_cycleIndex_range (Equiv.Perm (Fin p)) (Set.powersetCard (Fin p) r))

/-- Pólya polynomial substitution for `symRGroup p r` agrees with that of `Equiv.Perm (Fin p)`
acting on `Set.powersetCard (Fin p) r`. -/
theorem cycleIndexSubst_symRGroup_eq (p r : ℕ)
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    MulAction.cycleIndexSubst (symRGroup p r) (Set.powersetCard (Fin p) r) f =
      MulAction.cycleIndexSubst (Equiv.Perm (Fin p)) (Set.powersetCard (Fin p) r) f := by
  rw [MulAction.cycleIndexSubst_def, MulAction.cycleIndexSubst_def, cycleIndex_symRGroup_eq]

/-- Complement bijection `Set.powersetCard X r ≃ Set.powersetCard X (Fintype.card X - r)` sending
each $r$-subset $S \subseteq X$ to $X \setminus S$ when `r ≤ Fintype.card X`. -/
def powersetCardComplEquiv {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hr : r ≤ Fintype.card X) :
    Set.powersetCard X r ≃ Set.powersetCard X (Fintype.card X - r) :=
  Set.powersetCard.compl (Nat.sub_add_cancel hr)

/-- Definitional unfolding of `powersetCardComplEquiv hr`. -/
theorem powersetCardComplEquiv_def {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hr : r ≤ Fintype.card X) :
    powersetCardComplEquiv hr = Set.powersetCard.compl (Nat.sub_add_cancel hr) := by rfl

/-- Applying `powersetCardComplEquiv hr` takes the finset complement in `X`. -/
@[simp]
theorem coe_powersetCardComplEquiv_apply {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hr : r ≤ Fintype.card X) (s : Set.powersetCard X r) :
    ((powersetCardComplEquiv hr s : Set.powersetCard X (Fintype.card X - r)) : Finset X) =
      (s : Finset X)ᶜ := by rfl

/-- Conjugating `inducedPerm r α` by `Set.powersetCard.compl hm` (`m + r = Fintype.card X`) yields
`inducedPerm m α`. -/
theorem permCongr_compl_inducedPerm {X : Type*} [Fintype X] [DecidableEq X] {m r : ℕ}
    (hm : m + r = Fintype.card X) (α : Equiv.Perm X) :
    (Set.powersetCard.compl hm).permCongr (inducedPerm r α) = inducedPerm m α := by
  ext t x
  rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_coe_iff, Equiv.permCongr_apply,
    Set.powersetCard.compl_symm, Set.powersetCard.mem_compl]
  have hmem : x ∈ inducedPerm r α (Set.powersetCard.compl ((r.add_comm m).trans hm) t) ↔
      α⁻¹ x ∈ Set.powersetCard.compl ((r.add_comm m).trans hm) t := by
    simpa using apply_mem_inducedPerm_iff α
      (Set.powersetCard.compl ((r.add_comm m).trans hm) t) (α⁻¹ x)
  have hmem' : x ∈ inducedPerm m α t ↔ α⁻¹ x ∈ t := by
    simpa using apply_mem_inducedPerm_iff α t (α⁻¹ x)
  rw [hmem, Set.powersetCard.mem_compl, not_not, hmem']

/-- Group isomorphism `rGroup A r ≃* rGroup A m` induced by subset complementation whenever
`m + r = Fintype.card X`. -/
def rGroupMulEquivOfAddEq {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) {m r : ℕ} (hm : m + r = Fintype.card X) :
    rGroup A r ≃* rGroup A m where
  toFun σ :=
    ⟨(Set.powersetCard.compl hm).permCongr σ.1, by
      rcases mem_rGroup_iff.mp σ.2 with ⟨α, hα, hσ⟩
      exact mem_rGroup_iff.mpr ⟨α, hα, by rw [← hσ, permCongr_compl_inducedPerm hm α]⟩⟩
  invFun τ :=
    ⟨(Set.powersetCard.compl hm).symm.permCongr τ.1, by
      rcases mem_rGroup_iff.mp τ.2 with ⟨α, hα, hτ⟩
      rw [Set.powersetCard.compl_symm]
      exact mem_rGroup_iff.mpr
        ⟨α, hα, by rw [← hτ, permCongr_compl_inducedPerm ((r.add_comm m).trans hm) α]⟩⟩
  left_inv σ := Subtype.ext (by ext s; simp)
  right_inv τ := Subtype.ext (by ext t; simp)
  map_mul' σ₁ σ₂ := Subtype.ext (by ext t; simp [Equiv.Perm.mul_apply])

/-- Coercion formula for `rGroupMulEquivOfAddEq A hm`. -/
@[simp]
theorem coe_rGroupMulEquivOfAddEq_apply {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) {m r : ℕ} (hm : m + r = Fintype.card X) (σ : rGroup A r) :
    ((rGroupMulEquivOfAddEq A hm σ : rGroup A m) : Equiv.Perm (Set.powersetCard X m)) =
      (Set.powersetCard.compl hm).permCongr σ.1 := by rfl

/-- `Set.powersetCard.compl hm` intertwines the natural actions of `rGroup A r` and `rGroup A m`.
-/
theorem compl_smul_rGroupMulEquivOfAddEq {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) {m r : ℕ} (hm : m + r = Fintype.card X)
    (σ : rGroup A r) (s : Set.powersetCard X r) :
    Set.powersetCard.compl hm (σ • s) =
      rGroupMulEquivOfAddEq A hm σ • Set.powersetCard.compl hm s := by
  change Set.powersetCard.compl hm (σ.1 s) =
    ((Set.powersetCard.compl hm).permCongr σ.1) (Set.powersetCard.compl hm s)
  simp

/-- Group isomorphism $A^{(r)} \simeq^* A^{(|X| - r)}$ induced by subset complementation
$S \mapsto X \setminus S$ for `r ≤ Fintype.card X`. -/
def rGroupComplMulEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) {r : ℕ} (hr : r ≤ Fintype.card X) :
    rGroup A r ≃* rGroup A (Fintype.card X - r) :=
  rGroupMulEquivOfAddEq A (Nat.sub_add_cancel hr)

/-- Definitional unfolding of `rGroupComplMulEquiv A hr`. -/
theorem rGroupComplMulEquiv_def {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) {r : ℕ} (hr : r ≤ Fintype.card X) :
    rGroupComplMulEquiv A hr = rGroupMulEquivOfAddEq A (Nat.sub_add_cancel hr) := by rfl

/-- Coercion formula for `rGroupComplMulEquiv A hr`. -/
@[simp]
theorem coe_rGroupComplMulEquiv_apply {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) {r : ℕ} (hr : r ≤ Fintype.card X) (σ : rGroup A r) :
    ((rGroupComplMulEquiv A hr σ : rGroup A (Fintype.card X - r)) :
        Equiv.Perm (Set.powersetCard X (Fintype.card X - r))) =
      (powersetCardComplEquiv hr).permCongr σ.1 := by rfl

/-- The complement bijection `powersetCardComplEquiv hr` intertwines the natural actions of
$A^{(r)}$ on $X^{(r)}$ and $A^{(|X| - r)}$ on $X^{(|X| - r)}$. -/
theorem powersetCardComplEquiv_smul_rGroup {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) {r : ℕ} (hr : r ≤ Fintype.card X)
    (σ : rGroup A r) (s : Set.powersetCard X r) :
    powersetCardComplEquiv hr (σ • s) =
      rGroupComplMulEquiv A hr σ • powersetCardComplEquiv hr s :=
  compl_smul_rGroupMulEquivOfAddEq A (Nat.sub_add_cancel hr) σ s

/-- Group isomorphism $S_p^{(r)} \simeq^* S_p^{(p - r)}$ induced by subset complementation on
`Fin p` for `r ≤ p`. -/
def symRGroupComplMulEquiv {p r : ℕ} (hr : r ≤ p) :
    symRGroup p r ≃* symRGroup p (p - r) :=
  rGroupMulEquivOfAddEq ⊤ ((Nat.sub_add_cancel hr).trans (Fintype.card_fin p).symm)

/-- **Complement symmetry of the $r$-group cycle index**: for `r ≤ Fintype.card X`,
$Z(A^{(r)}) = Z(A^{(|X| - r)})$, deduced directly from the action-intertwining isomorphism
`rGroupComplMulEquiv`. -/
theorem cycleIndex_rGroup_compl {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) [Fintype A] {r : ℕ} (hr : r ≤ Fintype.card X) :
    MulAction.cycleIndex (rGroup A r) (Set.powersetCard X r) =
      MulAction.cycleIndex (rGroup A (Fintype.card X - r))
        (Set.powersetCard X (Fintype.card X - r)) :=
  (MulAction.cycleIndex_congr (rGroupComplMulEquiv A hr) (powersetCardComplEquiv hr)
    (powersetCardComplEquiv_smul_rGroup A hr)).symm

/-- Complement symmetry of Pólya polynomial substitutions for $A^{(r)}$ when
`r ≤ Fintype.card X`. -/
theorem cycleIndexSubst_rGroup_compl {X : Type*} [Fintype X] [DecidableEq X]
    (A : Subgroup (Equiv.Perm X)) [Fintype A] {r : ℕ} (hr : r ≤ Fintype.card X)
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    MulAction.cycleIndexSubst (rGroup A r) (Set.powersetCard X r) f =
      MulAction.cycleIndexSubst (rGroup A (Fintype.card X - r))
        (Set.powersetCard X (Fintype.card X - r)) f := by
  rw [MulAction.cycleIndexSubst_def, MulAction.cycleIndexSubst_def, cycleIndex_rGroup_compl A hr]

/-- **Complement symmetry of the symmetric $r$-group cycle index**: for `r ≤ p`,
$Z(S_p^{(r)}) = Z(S_p^{(p - r)})$. -/
theorem cycleIndex_symRGroup_compl {p r : ℕ} (hr : r ≤ p) :
    MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r) =
      MulAction.cycleIndex (symRGroup p (p - r)) (Set.powersetCard (Fin p) (p - r)) :=
  (MulAction.cycleIndex_congr (symRGroupComplMulEquiv hr)
    (Set.powersetCard.compl ((Nat.sub_add_cancel hr).trans (Fintype.card_fin p).symm))
    (compl_smul_rGroupMulEquivOfAddEq ⊤
      ((Nat.sub_add_cancel hr).trans (Fintype.card_fin p).symm))).symm

/-- Complement symmetry of Pólya polynomial substitutions for $S_p^{(r)}$ when `r ≤ p`. -/
theorem cycleIndexSubst_symRGroup_compl {p r : ℕ} (hr : r ≤ p)
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    MulAction.cycleIndexSubst (symRGroup p r) (Set.powersetCard (Fin p) r) f =
      MulAction.cycleIndexSubst (symRGroup p (p - r)) (Set.powersetCard (Fin p) (p - r)) f := by
  rw [MulAction.cycleIndexSubst_def, MulAction.cycleIndexSubst_def, cycleIndex_symRGroup_compl hr]

end RGroup

end Papers.arxiv_2601_04258
