module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25188.LocalRules

import Mathlib.Data.Set.Finite.Lattice

/-!
# Locality and Extensivity under Sequential Composition

This module formalizes Section 5 (sequential neighbourhoods, monotony, $\omega$-, $n$-, and
$*$-locality and extensivity, the intertwined induction between locality and extensivity, and
sequential position/boundary/interior preservation) of Pablo Arrighi, Marin Costes, and Luidnel
Maignan, *Causal graph rewriting* (`arXiv:2609.25188v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25188.seqNbhd`, `Papers.arxiv_2609_25188.NeighbourhoodScheme.seqDisk`,
  `Papers.arxiv_2609_25188.posSet_internal_seqDisk`, `Papers.arxiv_2609_25188.seqNbhd_mono`
- `Papers.arxiv_2609_25188.IsOmegaLocal`, `Papers.arxiv_2609_25188.IsNLocal`,
  `Papers.arxiv_2609_25188.IsStarLocal`, `Papers.arxiv_2609_25188.IsOmegaExtensive`,
  `Papers.arxiv_2609_25188.IsNExtensive`, `Papers.arxiv_2609_25188.IsStarExtensive`
- `Papers.arxiv_2609_25188.isNExtensive_succ_of_isNLocal`,
  `Papers.arxiv_2609_25188.actSeq_eq_join_inducePos_of_seqNbhd_subset`,
  `Papers.arxiv_2609_25188.isNLocal_succ_of_isNExtensive`,
  `Papers.arxiv_2609_25188.isStarLocal_and_isStarExtensive`
- `Papers.arxiv_2609_25188.posSet_internal_actSeq_seqDisk_sdiff_subset_interior`,
  `Papers.arxiv_2609_25188.border_actSeq_eq`,
  `Papers.arxiv_2609_25188.seqDisk_boundary_and_danglingEdges_preserved`

## Source correspondence

- `main.tex` (Section 5, lines 1977–2242):
  - Def. 5.1 (lines 1997–2003): `seqNbhd`, `seqNbhd_cons`, `seqNbhd_append`,
    `NeighbourhoodScheme.seqDisk`, `seqNbhd_subset_posSet_internal`, `posSet_internal_seqDisk`,
    `seqNbhd_renaming`, `NeighbourhoodScheme.seqDisk_actGraph`.
  - Lem. 5.1 (lines 2050–2061): `seqNbhd_mono`, `seqNbhd_subset_append_left`,
    `seqNbhd_subset_append_right`.
  - Def. 5.2 (lines 2089–2095): `IsOmegaLocal`, `IsNLocal`, `IsStarLocal`, `IsOmegaExtensive`,
    `IsNExtensive`, `IsStarExtensive`, `isOmegaLocal_singleton`, `isOmegaExtensive_singleton`.
  - Lem. 5.2 (lines 2115–2150): `isNExtensive_succ_of_isNLocal`.
  - Lem. 5.3 (lines 2154–2172): `actSeq_eq_join_inducePos_of_seqNbhd_subset`.
  - Lem. 5.4 (lines 2175–2196): `isNLocal_succ_of_isNExtensive`.
  - Thm. 5.1 (lines 2200–2202): `isNLocal_and_isNExtensive`, `isStarLocal`, `isStarExtensive`,
    `isStarLocal_and_isStarExtensive`.
  - Cor. 5.1 (lines 2230–2241): `border_subset_actSeq`, `posSet_internal_actSeq_seqDisk_subset`,
    `mem_internal_actSeq_seqDisk_of_mem_boundary_of_mem_posSet`,
    `posSet_internal_actSeq_seqDisk_sdiff_subset_interior`, `posSet_internal_actSeq_eq`,
    `border_actSeq_eq`, `seqDisk_boundary_and_danglingEdges_preserved`.

## Formalization Notes

In Corollary 5.1 (`\label{cor:* easy name preservation}`, lines 2230–2241), just as in Lemma 3.3,
position inclusion `Name.posSet (actSeq A ω G).internal ⊆ Name.posSet G.internal`, forward border
inclusion `G.border ⊆ (actSeq A ω G).border`, boundary-vertex preservation for retained positions
(`mem_internal_actSeq_seqDisk_of_mem_boundary_of_mem_posSet`), and the interior-modification bound
`Name.posSet ((actSeq A ω G).internal \ G.internal) ⊆ H.interior (seqNbhd N A H ω)` hold
unconditionally via $*$-locality on `H`; exact border equality `(actSeq A ω G).border = G.border`
together with full boundary-vertex and dangling-edge preservation holds under
`LocalRule.PreservesInternalPositions` (`seqDisk_boundary_and_danglingEdges_preserved`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_25188

/-! ### 1. Neighbourhood of an Update Sequence and Sequential Disks -/

section SeqNbhd
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

/-- Spatial neighbourhood `seqNbhd N A G ω` of a right-to-left update sequence `ω : List X` on
`G`, uniting `N.nbhd x (actSeq A α G)` over all decompositions `ω = β ++ x :: α`. -/
def seqNbhd (N : NeighbourhoodScheme S) (A : LocalRule N) (G : CausalGraph X Pi Sigma)
    (ω : List X) : Set X :=
  {z : X | ∃ (β : List X) (x : X) (α : List X),
    ω = β ++ x :: α ∧ z ∈ N.nbhd x (actSeq A α G)}
theorem seqNbhd_def (N : NeighbourhoodScheme S) (A : LocalRule N) (G : CausalGraph X Pi Sigma)
    (ω : List X) : seqNbhd N A G ω = {z : X | ∃ (β : List X) (x : X) (α : List X),
      ω = β ++ x :: α ∧ z ∈ N.nbhd x (actSeq A α G)} := by rfl
@[simp, grind =] theorem mem_seqNbhd_iff {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {ω : List X} {z : X} :
    z ∈ seqNbhd N A G ω ↔ ∃ (β : List X) (x : X) (α : List X),
      ω = β ++ x :: α ∧ z ∈ N.nbhd x (actSeq A α G) := by rfl

@[simp] theorem seqNbhd_nil (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : seqNbhd N A G [] = ∅ := by
  ext z; simp only [mem_seqNbhd_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro β _ _ h; cases β <;> simp at h

@[simp] theorem seqNbhd_cons (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (y : X) (ω : List X) :
    seqNbhd N A G (y :: ω) = N.nbhd y (actSeq A ω G) ∪ seqNbhd N A G ω := by
  ext z; simp only [mem_seqNbhd_iff, Set.mem_union]; constructor
  · rintro ⟨β, x, α, heq, hz⟩
    cases β with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact Or.inl hz
    | cons _ β =>
      simp only [List.cons_append, List.cons.injEq] at heq; exact Or.inr ⟨β, x, α, heq.2, hz⟩
  · rintro (hz | ⟨β, x, α, rfl, hz⟩)
    · exact ⟨[], y, ω, rfl, hz⟩
    · exact ⟨y :: β, x, α, rfl, hz⟩

theorem seqNbhd_singleton (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (x : X) : seqNbhd N A G [x] = N.nbhd x G := by simp

theorem seqNbhd_append (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (β α : List X) :
    seqNbhd N A G (β ++ α) = seqNbhd N A (actSeq A α G) β ∪ seqNbhd N A G α := by
  induction β with
  | nil => simp
  | cons _ _ ih => simp [ih, Set.union_assoc]

/-- Induced sequential neighbourhood disk `G.inducePos (seqNbhd N A G ω)` around `ω`. -/
noncomputable def NeighbourhoodScheme.seqDisk (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (ω : List X) : CausalGraph X Pi Sigma :=
  G.inducePos (seqNbhd N A G ω)
theorem NeighbourhoodScheme.seqDisk_def (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (ω : List X) :
    N.seqDisk A G ω = G.inducePos (seqNbhd N A G ω) := by rfl
theorem NeighbourhoodScheme.seqDisk_le (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (ω : List X) : N.seqDisk A G ω ≤ G :=
  G.inducePos_le (seqNbhd N A G ω)
theorem NeighbourhoodScheme.seqDisk_mem_family {N : NeighbourhoodScheme S} (hS : IsClosedFamily S)
    (A : LocalRule N) {G : CausalGraph X Pi Sigma} (hG : G ∈ S) (ω : List X) :
    N.seqDisk A G ω ∈ S := hS.le_mem hG (N.seqDisk_le A G ω)
@[simp] theorem NeighbourhoodScheme.seqDisk_nil (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : N.seqDisk A G [] = CausalGraph.empty := by
  simp [NeighbourhoodScheme.seqDisk_def]
@[simp] theorem NeighbourhoodScheme.seqDisk_singleton (N : NeighbourhoodScheme S)
    (A : LocalRule N) (G : CausalGraph X Pi Sigma) (x : X) : N.seqDisk A G [x] = N.disk x G := by
  rw [NeighbourhoodScheme.seqDisk_def, seqNbhd_singleton, N.disk_def]

/-- Over a finite port alphabet `Pi`, the neighbourhood of every valid sequence is finite. -/
theorem seqNbhd_finite [Finite Pi] {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {ω : List X} (hω : ValidSeq N A G ω) :
    (seqNbhd N A G ω).Finite := by
  induction ω with
  | nil => simp
  | cons y ω ih =>
    obtain ⟨hω', hy⟩ := validSeq_cons_iff.mp hω; rw [seqNbhd_cons]
    have hsub : N.nbhd y (actSeq A ω G) ⊆
        Name.posSet ((actSeq A ω G).inducePos (N.nbhd y (actSeq A ω G))).verts := by
      rw [← N.disk_def, ← N.posSet_internal_disk hy]
      exact Name.posSet_mono fun _ hu ↦ (N.disk y (actSeq A ω G)).mem_verts_iff.mpr (Or.inl hu)
    exact ((N.cone hy).2.posSet_verts_finite.subset hsub).union (ih hω')

/-- Over infinite positions `X` and finite port alphabet `Pi` on a closed family `S`, every
position in `seqNbhd N A G ω` for a valid sequence `ω` on `G ∈ S` occurs in
`Name.posSet G.internal`. -/
theorem seqNbhd_subset_posSet_internal [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {G : CausalGraph X Pi Sigma} {ω : List X}
    (hG : G ∈ S) (hω : ValidSeq N A G ω) : seqNbhd N A G ω ⊆ Name.posSet G.internal := by
  rw [validSeq_def] at hω; rintro z ⟨β, x, α, hdecomp, hz⟩
  exact posSet_internal_actSeq_subset hS A α hG ((N.cone (hω β x α hdecomp)).1 hz)

/-- Internal positions of `N.seqDisk A G ω` equal `seqNbhd N A G ω` when `G ∈ S` and
`ValidSeq N A G ω`. -/
theorem posSet_internal_seqDisk [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {G : CausalGraph X Pi Sigma} {ω : List X}
    (hG : G ∈ S) (hω : ValidSeq N A G ω) :
    Name.posSet (N.seqDisk A G ω).internal = seqNbhd N A G ω :=
  G.posSet_internal_inducePos_of_subset (seqNbhd_subset_posSet_internal hS A hG hω)

/-- Equivariance of sequential neighbourhoods under vertex renamings for valid sequences. -/
theorem seqNbhd_renaming {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {ω : List X} (hG : G ∈ S) (hω : ValidSeq N A G ω)
    (R : Renaming X) :
    seqNbhd N A (R.actGraph G) (ω.map R.posEquiv) = R.posEquiv '' seqNbhd N A G ω := by
  induction ω with
  | nil => simp
  | cons y ω ih =>
    obtain ⟨hω', hy⟩ := validSeq_cons_iff.mp hω
    rw [List.map_cons, seqNbhd_cons, seqNbhd_cons, Set.image_union, ih hω',
      actSeq_renaming A ω hG R, N.renaming_nbhd hy R]

/-- Equivariance of sequential disks under vertex renamings for valid sequences. -/
theorem NeighbourhoodScheme.seqDisk_actGraph {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {ω : List X} (hG : G ∈ S) (hω : ValidSeq N A G ω)
    (R : Renaming X) :
    N.seqDisk A (R.actGraph G) (ω.map R.posEquiv) = R.actGraph (N.seqDisk A G ω) := by
  rw [N.seqDisk_def, N.seqDisk_def, seqNbhd_renaming hG hω R, R.actGraph_inducePos]

end SeqNbhd

/-! ### 2. Monotony of Sequential Neighbourhoods -/

section Monotony
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

theorem nbhd_actSeq_subset_seqNbhd_cons (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (y : X) (ω : List X) :
    N.nbhd y (actSeq A ω G) ⊆ seqNbhd N A G (y :: ω) := by
  rw [seqNbhd_cons]; exact Set.subset_union_left
theorem seqNbhd_subset_cons (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (y : X) (ω : List X) :
    seqNbhd N A G ω ⊆ seqNbhd N A G (y :: ω) := by
  rw [seqNbhd_cons]; exact Set.subset_union_right
theorem seqNbhd_subset_append_left (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (β α : List X) :
    seqNbhd N A (actSeq A α G) β ⊆ seqNbhd N A G (β ++ α) := by
  rw [seqNbhd_append]; exact Set.subset_union_left
theorem seqNbhd_subset_append_right (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (γ α : List X) :
    seqNbhd N A G α ⊆ seqNbhd N A G (γ ++ α) := by
  rw [seqNbhd_append]; exact Set.subset_union_right

/-- Monotony of sequential neighbourhoods: for every factorisation `γ ++ β ++ α`,
`seqNbhd N A (actSeq A α G) β ⊆ seqNbhd N A G (γ ++ β ++ α)`. -/
theorem seqNbhd_mono (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) (γ β α : List X) :
    seqNbhd N A (actSeq A α G) β ⊆ seqNbhd N A G (γ ++ β ++ α) := by
  rw [List.append_assoc]
  exact (seqNbhd_subset_append_left N A G β α).trans
    (seqNbhd_subset_append_right N A G γ (β ++ α))

end Monotony

/-! ### 3. Sequential Locality and Extensivity Predicates and Base Cases -/

section Defs
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

/-- An operator `A` is `ω`-local when, for every `G ∈ S` on which `ω` is valid, the rewritten
sequential disk `actSeq A ω (N.seqDisk A G ω)` is compatible with `G.inducePos (seqNbhd N A G ω)ᶜ`
and their join equals `actSeq A ω G`. -/
def IsOmegaLocal (N : NeighbourhoodScheme S) (A : LocalRule N) (ω : List X) : Prop :=
  ∀ ⦃G : CausalGraph X Pi Sigma⦄, G ∈ S → ValidSeq N A G ω →
    CausalGraph.Compatible (actSeq A ω (N.seqDisk A G ω)) (G.inducePos (seqNbhd N A G ω)ᶜ) ∧
      actSeq A ω G = (actSeq A ω (N.seqDisk A G ω)).join (G.inducePos (seqNbhd N A G ω)ᶜ)
theorem isOmegaLocal_def (N : NeighbourhoodScheme S) (A : LocalRule N) (ω : List X) :
    IsOmegaLocal N A ω = ∀ ⦃G : CausalGraph X Pi Sigma⦄, G ∈ S → ValidSeq N A G ω →
      CausalGraph.Compatible (actSeq A ω (N.seqDisk A G ω)) (G.inducePos (seqNbhd N A G ω)ᶜ) ∧
        actSeq A ω G = (actSeq A ω (N.seqDisk A G ω)).join (G.inducePos (seqNbhd N A G ω)ᶜ) := by
  rfl

/-- Bounded sequential locality up to sequence length `n`. -/
def IsNLocal (N : NeighbourhoodScheme S) (A : LocalRule N) (n : ℕ) : Prop :=
  ∀ ω : List X, ω.length ≤ n → IsOmegaLocal N A ω
theorem isNLocal_def (N : NeighbourhoodScheme S) (A : LocalRule N) (n : ℕ) :
    IsNLocal N A n = ∀ ω : List X, ω.length ≤ n → IsOmegaLocal N A ω := by rfl

/-- Unbounded sequential locality (`*`-locality) across all finite update sequences `ω`. -/
def IsStarLocal (N : NeighbourhoodScheme S) (A : LocalRule N) : Prop :=
  ∀ ω : List X, IsOmegaLocal N A ω
theorem isStarLocal_def (N : NeighbourhoodScheme S) (A : LocalRule N) :
    IsStarLocal N A = ∀ ω : List X, IsOmegaLocal N A ω := by rfl

/-- Sequential extensivity for a fixed sequence `ω`: any intermediate graph `H ∈ S` with
`N.seqDisk A G ω ≤ H ≤ G` (`G ∈ S`, `ValidSeq N A G ω`) admits `ω` as a valid sequence and has
the same sequential disk `N.seqDisk A G ω = N.seqDisk A H ω`. -/
def IsOmegaExtensive (N : NeighbourhoodScheme S) (A : LocalRule N) (ω : List X) : Prop :=
  ∀ ⦃G H : CausalGraph X Pi Sigma⦄, G ∈ S → H ∈ S → ValidSeq N A G ω →
    N.seqDisk A G ω ≤ H → H ≤ G → ValidSeq N A H ω ∧ N.seqDisk A G ω = N.seqDisk A H ω
theorem isOmegaExtensive_def (N : NeighbourhoodScheme S) (A : LocalRule N) (ω : List X) :
    IsOmegaExtensive N A ω = ∀ ⦃G H : CausalGraph X Pi Sigma⦄, G ∈ S → H ∈ S →
      ValidSeq N A G ω → N.seqDisk A G ω ≤ H → H ≤ G →
        ValidSeq N A H ω ∧ N.seqDisk A G ω = N.seqDisk A H ω := by rfl

/-- Bounded sequential extensivity up to sequence length `n`. -/
def IsNExtensive (N : NeighbourhoodScheme S) (A : LocalRule N) (n : ℕ) : Prop :=
  ∀ ω : List X, ω.length ≤ n → IsOmegaExtensive N A ω
theorem isNExtensive_def (N : NeighbourhoodScheme S) (A : LocalRule N) (n : ℕ) :
    IsNExtensive N A n = ∀ ω : List X, ω.length ≤ n → IsOmegaExtensive N A ω := by rfl

/-- Unbounded sequential extensivity (`*`-extensivity) across all finite update sequences `ω`. -/
def IsStarExtensive (N : NeighbourhoodScheme S) (A : LocalRule N) : Prop :=
  ∀ ω : List X, IsOmegaExtensive N A ω
theorem isStarExtensive_def (N : NeighbourhoodScheme S) (A : LocalRule N) :
    IsStarExtensive N A = ∀ ω : List X, IsOmegaExtensive N A ω := by rfl

theorem IsNLocal.mono {N : NeighbourhoodScheme S} {A : LocalRule N} {m n : ℕ} (hmn : m ≤ n)
    (h : IsNLocal N A n) : IsNLocal N A m := fun ω hlen ↦ h ω (hlen.trans hmn)
theorem IsNExtensive.mono {N : NeighbourhoodScheme S} {A : LocalRule N} {m n : ℕ} (hmn : m ≤ n)
    (h : IsNExtensive N A n) : IsNExtensive N A m := fun ω hlen ↦ h ω (hlen.trans hmn)

theorem isOmegaLocal_nil (N : NeighbourhoodScheme S) (A : LocalRule N) :
    IsOmegaLocal N A [] := by
  intro G _ _
  simp only [actSeq_nil, NeighbourhoodScheme.seqDisk_nil, seqNbhd_nil, Set.compl_empty,
    CausalGraph.inducePos_univ, CausalGraph.join_empty_left]
  exact ⟨CausalGraph.Compatible.of_le (CausalGraph.empty_le G), trivial⟩

/-- Every single-step update sequence `[x]` is `[x]`-local by the local-rule axioms. -/
theorem isOmegaLocal_singleton (N : NeighbourhoodScheme S) (A : LocalRule N) (x : X) :
    IsOmegaLocal N A [x] := by
  intro G _ hω; have hdom : G ∈ N.dom x := validSeq_singleton_iff.mp hω
  rw [actSeq_singleton, actSeq_singleton, NeighbourhoodScheme.seqDisk_singleton,
    seqNbhd_singleton]
  exact ⟨A.compatible_on_dom hdom, A.apply_of_mem_dom hdom⟩

theorem isNLocal_zero (N : NeighbourhoodScheme S) (A : LocalRule N) : IsNLocal N A 0 := by
  intro ω hlen; rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)]
  exact isOmegaLocal_nil N A
theorem isNLocal_one (N : NeighbourhoodScheme S) (A : LocalRule N) : IsNLocal N A 1 := by
  rintro (_ | ⟨x, α⟩) hlen
  · exact isOmegaLocal_nil N A
  · rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hlen))]
    exact isOmegaLocal_singleton N A x

theorem isOmegaExtensive_nil (N : NeighbourhoodScheme S) (A : LocalRule N) :
    IsOmegaExtensive N A [] := fun _ H _ _ _ _ _ ↦ ⟨validSeq_nil N A H, by simp⟩

/-- Every single-step update sequence `[x]` is `[x]`-extensive by stability and extensivity of
`N`. -/
theorem isOmegaExtensive_singleton (N : NeighbourhoodScheme S) (A : LocalRule N) (x : X) :
    IsOmegaExtensive N A [x] := by
  intro G H _ hH hω hdisk hle; have hdomG : G ∈ N.dom x := validSeq_singleton_iff.mp hω
  rw [NeighbourhoodScheme.seqDisk_singleton, N.disk_def] at hdisk
  rw [validSeq_singleton_iff, NeighbourhoodScheme.seqDisk_singleton,
    NeighbourhoodScheme.seqDisk_singleton, N.disk_def, N.disk_def]
  exact ⟨N.stability hdomG hH hdisk, N.extensivity hdomG hH hdisk hle⟩

theorem isNExtensive_zero (N : NeighbourhoodScheme S) (A : LocalRule N) :
    IsNExtensive N A 0 := by
  intro ω hlen; rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)]
  exact isOmegaExtensive_nil N A
theorem isNExtensive_one (N : NeighbourhoodScheme S) (A : LocalRule N) :
    IsNExtensive N A 1 := by
  rintro (_ | ⟨x, α⟩) hlen
  · exact isOmegaExtensive_nil N A
  · rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hlen))]
    exact isOmegaExtensive_singleton N A x

end Defs

/-! ### 4. From $n$-Locality to $(n+1)$-Extensivity -/

section LocalityToExtensivity
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

private lemma inducePos_eq_of_inducePos_le {G H : CausalGraph X Pi Sigma} {Z : Set X}
    (hdisk : G.inducePos Z ≤ H) (hle : H ≤ G) : G.inducePos Z = H.inducePos Z := by
  refine le_antisymm ?_ (CausalGraph.inducePos_mono hle Set.Subset.rfl)
  simpa only [CausalGraph.inducePos_inducePos, Set.inter_self] using
    CausalGraph.inducePos_mono hdisk (Set.Subset.refl Z)

/-- On a closed graph family `S` over infinite positions `X` and finite port alphabet `Pi`,
`n`-locality of a local rule `A` implies `(n + 1)`-extensivity of `A`. -/
theorem isNExtensive_succ_of_isNLocal [Infinite X] [Finite Pi] {n : ℕ} (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} {A : LocalRule N} (hloc : IsNLocal N A n) :
    IsNExtensive N A (n + 1) := by
  intro ω hlen; induction ω with
  | nil => exact isOmegaExtensive_nil N A
  | cons y α ih =>
    have hα_len : α.length ≤ n := Nat.le_of_succ_le_succ hlen
    intro G H hG hH hvalidG hdisk hle; obtain ⟨hαG, hyG⟩ := validSeq_cons_iff.mp hvalidG
    set W : Set X := seqNbhd N A G α; set Y : Set X := N.nbhd y (actSeq A α G)
    have hdisk_α : N.seqDisk A G α ≤ H :=
      (CausalGraph.inducePos_mono le_rfl (seqNbhd_subset_cons N A G y α)).trans hdisk
    obtain ⟨hαH, hdiskα_eq⟩ := ih (Nat.le_succ_of_le hα_len) hG hH hαG hdisk_α hle
    have hW_eq : seqNbhd N A H α = W := by
      rw [← posSet_internal_seqDisk hS A hH hαH, ← hdiskα_eq, posSet_internal_seqDisk hS A hG hαG]
    obtain ⟨hcompG, hactG⟩ := hloc α hα_len hG hαG; obtain ⟨hcompH, hactH⟩ := hloc α hα_len hH hαH
    simp only [NeighbourhoodScheme.seqDisk_def] at hdiskα_eq hcompG hactG hcompH hactH
    rw [hW_eq] at hdiskα_eq hcompH hactH; rw [hdiskα_eq] at hcompG hactG
    have hact_le : actSeq A α H ≤ actSeq A α G := by
      rw [hactH, hactG]
      exact CausalGraph.join_mono le_rfl (CausalGraph.inducePos_mono hle Set.Subset.rfl) hcompG
    have hY_sub : Y ⊆ seqNbhd N A G (y :: α) := nbhd_actSeq_subset_seqNbhd_cons N A G y α
    have hGY_eq_HY : G.inducePos Y = H.inducePos Y :=
      inducePos_eq_of_inducePos_le ((CausalGraph.inducePos_mono le_rfl hY_sub).trans hdisk) hle
    have hcompl_Y_eq : (G.inducePos Wᶜ).inducePos Y = (H.inducePos Wᶜ).inducePos Y := by
      rw [CausalGraph.inducePos_inducePos, Set.inter_comm, ← CausalGraph.inducePos_inducePos,
        hGY_eq_HY, CausalGraph.inducePos_inducePos, Set.inter_comm,
        ← CausalGraph.inducePos_inducePos]
    have hdisk_y_le : (actSeq A α G).inducePos Y ≤ actSeq A α H := by
      rw [hactG, CausalGraph.inducePos_join hcompG Y, hcompl_Y_eq,
        ← CausalGraph.inducePos_join hcompH Y, ← hactH]
      exact (actSeq A α H).inducePos_le Y
    have hactH_mem : actSeq A α H ∈ S := actSeq_mem A α hH
    refine ⟨validSeq_cons_iff.mpr ⟨hαH, N.stability hyG hactH_mem hdisk_y_le⟩, ?_⟩
    have hY_eq : N.nbhd y (actSeq A α G) = N.nbhd y (actSeq A α H) :=
      N.nbhd_eq_of_le hyG hactH_mem (by rw [N.disk_def]; exact hdisk_y_le) hact_le
    have hnbhd_cons_eq : seqNbhd N A G (y :: α) = seqNbhd N A H (y :: α) := by
      rw [seqNbhd_cons, seqNbhd_cons, ← hY_eq, hW_eq]
    rw [N.seqDisk_def, N.seqDisk_def, ← hnbhd_cons_eq]
    exact inducePos_eq_of_inducePos_le hdisk hle

end LocalityToExtensivity

/-! ### 5. Extension of Locality to Larger Position Regions -/

section RegionLocality
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

/-- If `A` is `n`-extensive and `ω`-local with `ω.length ≤ n`, then `ω`-locality transfers from
`seqNbhd N A G ω` to any larger position set `T ⊇ seqNbhd N A G ω`: `ω` remains valid on
`G.inducePos T` and `actSeq A ω G = (actSeq A ω (G.inducePos T)).join (G.inducePos Tᶜ)`. -/
theorem actSeq_eq_join_inducePos_of_seqNbhd_subset [Infinite X] [Finite Pi] {n : ℕ}
    (hS : IsClosedFamily S) {N : NeighbourhoodScheme S} {A : LocalRule N}
    (hext : IsNExtensive N A n) {G : CausalGraph X Pi Sigma} {ω : List X} {T : Set X}
    (hG : G ∈ S) (hω : ValidSeq N A G ω) (hlen : ω.length ≤ n)
    (hsub : seqNbhd N A G ω ⊆ T) (hloc : IsOmegaLocal N A ω) :
    ValidSeq N A (G.inducePos T) ω ∧
      CausalGraph.Compatible (actSeq A ω (G.inducePos T)) (G.inducePos Tᶜ) ∧
      actSeq A ω G = (actSeq A ω (G.inducePos T)).join (G.inducePos Tᶜ) := by
  set W : Set X := seqNbhd N A G ω; set GT : CausalGraph X Pi Sigma := G.inducePos T
  have hGT_le : GT ≤ G := G.inducePos_le T; have hGT_mem : GT ∈ S := hS.le_mem hG hGT_le
  obtain ⟨hω_GT, hdisk_eq⟩ := hext ω hlen hG hGT_mem hω
    (CausalGraph.inducePos_mono le_rfl hsub) hGT_le
  have hW_eq : seqNbhd N A GT ω = W := by
    rw [← posSet_internal_seqDisk hS A hGT_mem hω_GT, ← hdisk_eq,
      posSet_internal_seqDisk hS A hG hω]
  obtain ⟨_, hact_GT⟩ := hloc hGT_mem hω_GT
  rw [← hdisk_eq, hW_eq, G.inducePos_inducePos T Wᶜ] at hact_GT
  obtain ⟨hcomp_G, hact_G⟩ := hloc hG hω
  have hunion : (T ∩ Wᶜ) ∪ Tᶜ = Wᶜ := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    exact ⟨fun h ↦ h.elim And.right fun hzT hzW ↦ hzT (hsub hzW),
      fun hzW ↦ (Classical.em (z ∈ T)).imp (fun hzT ↦ ⟨hzT, hzW⟩) id⟩
  set M : CausalGraph X Pi Sigma := actSeq A ω G
  have h1 : actSeq A ω (N.seqDisk A G ω) ≤ M := by
    rw [hact_G]; exact CausalGraph.le_join_left hcomp_G
  have hW_M : G.inducePos Wᶜ ≤ M := by rw [hact_G]; exact CausalGraph.le_join_right hcomp_G
  have h2 : G.inducePos (T ∩ Wᶜ) ≤ M :=
    (CausalGraph.inducePos_mono le_rfl Set.inter_subset_right).trans hW_M
  have h3 : G.inducePos Tᶜ ≤ M :=
    (CausalGraph.inducePos_mono le_rfl (Set.compl_subset_compl.mpr hsub)).trans hW_M
  have hcomp_GT : CausalGraph.Compatible (actSeq A ω GT) (G.inducePos Tᶜ) := by
    rw [CausalGraph.compatible_def]; exact ⟨M, hact_GT ▸ CausalGraph.join_le h1 h2, h3⟩
  refine ⟨hω_GT, hcomp_GT, ?_⟩
  rw [hact_GT, CausalGraph.join_assoc_of_upperBound h1 h2 h3, G.join_inducePos_union, hunion,
    ← hact_G]

end RegionLocality

/-! ### 6. From $(n+1)$-Extensivity to $(n+1)$-Locality -/

section ExtensivityToLocality
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

/-- On a closed graph family `S` over infinite positions `X` and finite port alphabet `Pi`,
`(n + 1)`-extensivity of a local rule `A` implies `(n + 1)`-locality of `A`. -/
theorem isNLocal_succ_of_isNExtensive [Infinite X] [Finite Pi] {n : ℕ} (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} {A : LocalRule N} (hext : IsNExtensive N A (n + 1)) :
    IsNLocal N A (n + 1) := by
  intro ω hlen; induction ω with
  | nil => exact isOmegaLocal_nil N A
  | cons y α ih =>
    have hα_len : α.length ≤ n + 1 := Nat.le_succ_of_le (Nat.le_of_succ_le_succ hlen)
    intro G hG hvalid; obtain ⟨hαG, hyM⟩ := validSeq_cons_iff.mp hvalid
    set W : Set X := seqNbhd N A G (y :: α)
    have hGW_mem : G.inducePos W ∈ S := hS.le_mem hG (G.inducePos_le W)
    obtain ⟨_, hcomp₁, hM_eq⟩ := actSeq_eq_join_inducePos_of_seqNbhd_subset hS hext hG hαG hα_len
      (seqNbhd_subset_cons N A G y α) (ih hα_len)
    have hy_sub : seqNbhd N A (actSeq A α G) [y] ⊆ W := by
      rw [seqNbhd_singleton]; exact nbhd_actSeq_subset_seqNbhd_cons N A G y α
    obtain ⟨_, hcomp₂, hy_eq⟩ := actSeq_eq_join_inducePos_of_seqNbhd_subset hS hext
      (actSeq_mem A α hG) (validSeq_singleton_iff.mpr hyM) (Nat.succ_le_succ (Nat.zero_le n))
      hy_sub (isOmegaLocal_singleton N A y)
    have hpos_sub : Name.posSet (actSeq A α (G.inducePos W)).internal ⊆ W :=
      (posSet_internal_actSeq_subset hS A α hGW_mem).trans
        ((G.posSet_internal_inducePos W).trans_subset Set.inter_subset_right)
    have hMW_eq : (actSeq A α G).inducePos W = actSeq A α (G.inducePos W) := by
      rw [hM_eq, CausalGraph.inducePos_join hcomp₁ W,
        ((actSeq A α (G.inducePos W)).inducePos_eq_self_iff W).mpr hpos_sub,
        G.inducePos_inducePos Wᶜ W, Set.compl_inter_self, G.inducePos_empty,
        CausalGraph.join_empty_right]
    have hMWc_eq : (actSeq A α G).inducePos Wᶜ = G.inducePos Wᶜ := by
      rw [hM_eq, CausalGraph.inducePos_join hcomp₁ Wᶜ,
        (actSeq A α (G.inducePos W)).inducePos_eq_empty_of_disjoint
          (Set.disjoint_compl_right_iff_subset.mpr hpos_sub),
        G.inducePos_inducePos Wᶜ Wᶜ, Set.inter_self, CausalGraph.join_empty_left]
    rw [hMW_eq, hMWc_eq, actSeq_singleton, ← actSeq_cons, ← N.seqDisk_def] at hcomp₂
    rw [hMW_eq, hMWc_eq, actSeq_singleton, actSeq_singleton, ← actSeq_cons, ← actSeq_cons,
      ← N.seqDisk_def] at hy_eq
    exact ⟨hcomp₂, hy_eq⟩

end ExtensivityToLocality

/-! ### 7. Unbounded $*$-Locality, $*$-Extensivity, and Sequential Disk Idempotence -/

section StarLocality
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

/-- Every local rule on a closed family `S` over infinite positions `X` and finite port alphabet
`Pi` is simultaneously `n`-local and `n`-extensive for every `n : ℕ`. -/
theorem isNLocal_and_isNExtensive [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) (n : ℕ) :
    IsNLocal N A n ∧ IsNExtensive N A n := by
  induction n with
  | zero => exact ⟨isNLocal_zero N A, isNExtensive_zero N A⟩
  | succ _ ih =>
    have hext := isNExtensive_succ_of_isNLocal hS ih.1
    exact ⟨isNLocal_succ_of_isNExtensive hS hext, hext⟩

/-- Every local rule on a closed family `S` over infinite `X` and finite `Pi` is `*`-local. -/
theorem isStarLocal [Infinite X] [Finite Pi] (hS : IsClosedFamily S) {N : NeighbourhoodScheme S}
    (A : LocalRule N) : IsStarLocal N A :=
  fun ω ↦ (isNLocal_and_isNExtensive hS A ω.length).1 ω le_rfl

/-- Every local rule on a closed family `S` over infinite `X` and finite `Pi` is `*`-extensive. -/
theorem isStarExtensive [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) : IsStarExtensive N A :=
  fun ω ↦ (isNLocal_and_isNExtensive hS A ω.length).2 ω le_rfl

/-- Every local rule on a closed family `S` over infinite `X` and finite `Pi` is both `*`-local
and `*`-extensive. -/
theorem isStarLocal_and_isStarExtensive [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) :
    IsStarLocal N A ∧ IsStarExtensive N A := ⟨isStarLocal hS A, isStarExtensive hS A⟩

theorem seqNbhd_eq_of_le [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {G H : CausalGraph X Pi Sigma} {ω : List X}
    (hG : G ∈ S) (hH : H ∈ S) (hω : ValidSeq N A G ω) (hdisk : N.seqDisk A G ω ≤ H)
    (hle : H ≤ G) : seqNbhd N A G ω = seqNbhd N A H ω := by
  obtain ⟨hωH, hdisk_eq⟩ := isStarExtensive hS A ω hG hH hω hdisk hle
  rw [← posSet_internal_seqDisk hS A hG hω, ← posSet_internal_seqDisk hS A hH hωH, hdisk_eq]
theorem validSeq_seqDisk [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {G : CausalGraph X Pi Sigma} {ω : List X}
    (hG : G ∈ S) (hω : ValidSeq N A G ω) : ValidSeq N A (N.seqDisk A G ω) ω :=
  (isStarExtensive hS A ω hG (N.seqDisk_mem_family hS A hG ω) hω le_rfl (N.seqDisk_le A G ω)).1
@[simp] theorem seqNbhd_seqDisk [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {G : CausalGraph X Pi Sigma} {ω : List X}
    (hG : G ∈ S) (hω : ValidSeq N A G ω) :
    seqNbhd N A (N.seqDisk A G ω) ω = seqNbhd N A G ω :=
  (seqNbhd_eq_of_le hS A hG (N.seqDisk_mem_family hS A hG ω) hω le_rfl (N.seqDisk_le A G ω)).symm
@[simp] theorem seqDisk_seqDisk [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {G : CausalGraph X Pi Sigma} {ω : List X}
    (hG : G ∈ S) (hω : ValidSeq N A G ω) :
    N.seqDisk A (N.seqDisk A G ω) ω = N.seqDisk A G ω :=
  (isStarExtensive hS A ω hG (N.seqDisk_mem_family hS A hG ω) hω le_rfl
    (N.seqDisk_le A G ω)).2.symm

end StarLocality

/-! ### 8. Sequential Position, Border, Boundary, and Interior Preservation -/

section StarPreservation
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

private lemma border_subset_apply [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) (y : X) {K : CausalGraph X Pi Sigma}
    (hK : K ∈ S) : K.border ⊆ (A y K).border := by
  by_cases hdom : K ∈ N.dom y
  · obtain ⟨hcompK, hsplitK⟩ := K.split_inducePos (N.nbhd y K)
    rw [← N.disk_def] at hcompK hsplitK; intro w hwB
    have hwK_verts : w ∈ K.verts := K.mem_verts_iff.mpr (Or.inr hwB)
    have hwK_notI : w ∉ K.internal := K.not_mem_internal_of_mem_border hwB
    rw [← hsplitK, CausalGraph.join_border hcompK] at hwB
    rw [A.apply_of_mem_dom hdom, CausalGraph.join_border (A.compatible_on_dom hdom),
      A.border_eq_on_disk hdom]
    refine ⟨hwB.1, fun hwI ↦ hwI.elim (fun hwAD ↦ hwK_notI (K.mem_internal_of_pos_mem_posSet
      hwK_verts ((N.cone hdom).1 (posSet_internal_apply_disk_subset hS A hdom
        (Name.pos_mem_posSet hwAD))))) (fun hwKc ↦ hwB.2 (Or.inr hwKc))⟩
  · rw [A.apply_of_not_mem_dom hK hdom]

/-- Unconditional forward border inclusion: every border vertex of `K ∈ S` remains a border vertex
of `actSeq A ω K`. -/
theorem border_subset_actSeq [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) (ω : List X) {K : CausalGraph X Pi Sigma}
    (hK : K ∈ S) : K.border ⊆ (actSeq A ω K).border := by
  induction ω with
  | nil => rw [actSeq_nil]
  | cons y α ih =>
    rw [actSeq_cons]; exact ih.trans (border_subset_apply hS A y (actSeq_mem A α hK))

/-- Sequential position preservation on disks: for `G = N.seqDisk A H ω` (`H ∈ S`), every internal
position of `actSeq A ω G` belongs to `Name.posSet G.internal`. -/
theorem posSet_internal_actSeq_seqDisk_subset [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {H G : CausalGraph X Pi Sigma} {ω : List X}
    (hH : H ∈ S) (hGH : N.seqDisk A H ω = G) :
    Name.posSet (actSeq A ω G).internal ⊆ Name.posSet G.internal := by
  subst hGH; exact posSet_internal_actSeq_subset hS A ω (N.seqDisk_mem_family hS A hH ω)

private lemma seqDisk_border_subset_compl_internal {N : NeighbourhoodScheme S} {A : LocalRule N}
    {H : CausalGraph X Pi Sigma} {ω : List X} (hsub : (N.seqDisk A H ω).verts ⊆ H.internal) :
    (N.seqDisk A H ω).border ⊆ (H.inducePos (seqNbhd N A H ω)ᶜ).internal := by
  intro v hvB
  have hvH : v ∈ H.internal := hsub ((N.seqDisk A H ω).mem_verts_iff.mpr (Or.inr hvB))
  have hvNot : v.pos ∉ seqNbhd N A H ω := fun hpos ↦
    (N.seqDisk A H ω).not_mem_internal_of_mem_border hvB (by
      rw [N.seqDisk_def, H.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
      exact ⟨hvH, hpos⟩)
  rw [H.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]; exact ⟨hvH, hvNot⟩

/-- Unconditional sequential boundary-vertex stability for retained positions: for
`G = N.seqDisk A H ω` (`H ∈ S`, `ValidSeq N A H ω`, `G.verts ⊆ H.internal`), any `u ∈ G.internal`
with `u.pos ∈ H.boundary (seqNbhd N A H ω)` and `u.pos ∈ Name.posSet (actSeq A ω G).internal`
satisfies `u ∈ (actSeq A ω G).internal`. -/
theorem mem_internal_actSeq_seqDisk_of_mem_boundary_of_mem_posSet [Infinite X] [Finite Pi]
    (hS : IsClosedFamily S) {N : NeighbourhoodScheme S} (A : LocalRule N)
    {H G : CausalGraph X Pi Sigma} {ω : List X} (hH : H ∈ S) (hω : ValidSeq N A H ω)
    (hGH : N.seqDisk A H ω = G) (hsub : G.verts ⊆ H.internal) {u : Name X} (hu : u ∈ G.internal)
    (hbound : u.pos ∈ H.boundary (seqNbhd N A H ω))
    (hpos : u.pos ∈ Name.posSet (actSeq A ω G).internal) : u ∈ (actSeq A ω G).internal := by
  subst hGH; set W : Set X := seqNbhd N A H ω
  obtain ⟨v, ⟨hvH, hvNotG⟩, e, heDang, huv⟩ :=
    H.exists_internal_danglingEdge_of_mem_boundary
      (seqNbhd_subset_posSet_internal hS A hH hω) hsub hu hbound
  let C : CausalGraph X Pi Sigma := H.inducePos Wᶜ
  have hvCI : v ∈ H.internal ∩ Name.liftPos Wᶜ :=
    ⟨hvH, Name.mem_liftPos_iff.mpr fun hp ↦ hvNotG <| by
      rw [H.inducePos_internal]; exact ⟨hvH, Name.mem_liftPos_iff.mpr hp⟩⟩
  have heH : e ∈ H.edges := CausalGraph.edges_subset_of_le (N.seqDisk_le A H ω)
    ((N.seqDisk A H ω).mem_danglingEdges_iff.mp heDang).1
  have heC : e ∈ C.edges := by
    rw [H.inducePos_edges]
    exact ⟨heH, huv.elim (fun h ↦ Or.inr (h.2.symm ▸ hvCI)) (fun h ↦ Or.inl (h.1.symm ▸ hvCI))⟩
  have huCV : u ∈ C.verts :=
    huv.elim (fun h ↦ h.1 ▸ (C.edges_mem_verts heC).1) (fun h ↦ h.2 ▸ (C.edges_mem_verts heC).2)
  obtain ⟨t', ht'⟩ := Name.mem_posSet_iff.mp hpos
  obtain ⟨hcomp, _⟩ := isStarLocal hS A ω hH hω; rw [CausalGraph.compatible_def] at hcomp
  obtain ⟨K, hAK, hCK⟩ := hcomp
  exact K.unique_pos (CausalGraph.verts_subset_of_le hAK
    ((actSeq A ω (N.seqDisk A H ω)).mem_verts_iff.mpr (Or.inl ht')))
    (CausalGraph.verts_subset_of_le hCK huCV) rfl ▸ ht'

/-- Sequential interior-modification bound: for `G = N.seqDisk A H ω` (`H ∈ S`, `ValidSeq N A H ω`,
and `G.verts ⊆ H.internal`), every newly created internal vertex name in
`(actSeq A ω G).internal \ G.internal` lies at a position in `H.interior (seqNbhd N A H ω)`. -/
theorem posSet_internal_actSeq_seqDisk_sdiff_subset_interior [Infinite X] [Finite Pi]
    (hS : IsClosedFamily S) {N : NeighbourhoodScheme S} (A : LocalRule N)
    {H G : CausalGraph X Pi Sigma} {ω : List X} (hH : H ∈ S) (hω : ValidSeq N A H ω)
    (hGH : N.seqDisk A H ω = G) (hsub : G.verts ⊆ H.internal) :
    Name.posSet ((actSeq A ω G).internal \ G.internal) ⊆ H.interior (seqNbhd N A H ω) := by
  subst hGH; set W : Set X := seqNbhd N A H ω; intro y hyDiff
  obtain ⟨t', ht'A, ht'NotG⟩ := Name.mem_posSet_iff.mp hyDiff
  have hy_posG : y ∈ Name.posSet (N.seqDisk A H ω).internal :=
    posSet_internal_actSeq_seqDisk_subset hS A hH rfl (Name.pos_mem_posSet ht'A)
  have hyW : y ∈ W := (posSet_internal_seqDisk hS A hH hω).subset hy_posG
  rcases ((H.interior_union_boundary W).symm ▸ hyW : y ∈ H.interior W ∪ H.boundary W) with
    hyInt | hyBnd
  · exact hyInt
  · obtain ⟨t, htG⟩ := Name.mem_posSet_iff.mp hy_posG
    have htA : (⟨t, y⟩ : Name X) ∈ (actSeq A ω (N.seqDisk A H ω)).internal :=
      mem_internal_actSeq_seqDisk_of_mem_boundary_of_mem_posSet hS A hH hω rfl hsub htG hyBnd
        (Name.mem_posSet_iff.mpr ⟨t', ht'A⟩)
    have heq : (⟨t', y⟩ : Name X) = ⟨t, y⟩ := (actSeq A ω (N.seqDisk A H ω)).unique_pos
      ((actSeq A ω (N.seqDisk A H ω)).mem_verts_iff.mpr (Or.inl ht'A))
      ((actSeq A ω (N.seqDisk A H ω)).mem_verts_iff.mpr (Or.inl htA)) rfl
    exact absurd (heq ▸ htG) ht'NotG

theorem posSet_internal_actSeq_eq [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} {A : LocalRule N} (hP : A.PreservesInternalPositions)
    (ω : List X) {K : CausalGraph X Pi Sigma} (hK : K ∈ S) :
    Name.posSet (actSeq A ω K).internal = Name.posSet K.internal := by
  have hall := (A.preservesInternalPositions_iff_forall_posSet_eq hS).mp hP
  induction ω with
  | nil => rw [actSeq_nil]
  | cons y α ih => rw [actSeq_cons, hall y (actSeq A α K) (actSeq_mem A α hK), ih]

/-- Under `A.PreservesInternalPositions`, sequential rule application preserves the border vertex
set of every graph `K ∈ S`. -/
theorem border_actSeq_eq [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} {A : LocalRule N} (hP : A.PreservesInternalPositions)
    (ω : List X) {K : CausalGraph X Pi Sigma} (hK : K ∈ S) :
    (actSeq A ω K).border = K.border := by
  have hP' := A.preservesInternalPositions_def ▸ hP
  have hstep : ∀ (y : X) {M : CausalGraph X Pi Sigma}, M ∈ S → (A y M).border = M.border := by
    intro y M hM; refine Set.Subset.antisymm ?_ (border_subset_apply hS A y hM)
    by_cases hdom : M ∈ N.dom y
    · obtain ⟨hcompM, hsplitM⟩ := M.split_inducePos (N.nbhd y M)
      rw [← N.disk_def] at hcompM hsplitM; intro w hwAB
      rw [A.apply_of_mem_dom hdom, CausalGraph.join_border (A.compatible_on_dom hdom),
        A.border_eq_on_disk hdom] at hwAB
      rw [← hsplitM, CausalGraph.join_border hcompM]
      refine ⟨hwAB.1, fun hwI ↦ hwI.elim (fun hwD ↦ ?_) (fun hwMc ↦ hwAB.2 (Or.inr hwMc))⟩
      have hwMcB := hwAB.1.resolve_left ((N.disk y M).not_mem_border_of_mem_internal hwD)
      obtain ⟨t', ht'⟩ := Name.mem_posSet_iff.mp (hP' y M hdom (Name.pos_mem_posSet hwD))
      have hcompA := A.compatible_on_dom hdom; rw [CausalGraph.compatible_def] at hcompA
      obtain ⟨L, hAL, hMcL⟩ := hcompA
      have heq : (⟨t', w.pos⟩ : Name X) = w := L.unique_pos
        (CausalGraph.verts_subset_of_le hAL ((A y (N.disk y M)).mem_verts_iff.mpr (Or.inl ht')))
        (CausalGraph.verts_subset_of_le hMcL
          ((M.inducePos (N.nbhd y M)ᶜ).mem_verts_iff.mpr (Or.inr hwMcB))) rfl
      exact hwAB.2 (Or.inl (heq ▸ ht'))
    · rw [A.apply_of_not_mem_dom hM hdom]
  induction ω with
  | nil => rw [actSeq_nil]
  | cons y α ih => rw [actSeq_cons, hstep y (actSeq_mem A α hK), ih]

/-- Full sequential position, border, boundary-vertex, and dangling-edge preservation for
position-preserving local rules (`A.PreservesInternalPositions`) on sufficiently large sequential
disks (`G = N.seqDisk A H ω` with `H ∈ S`, `ValidSeq N A H ω`, and `G.verts ⊆ H.internal`). -/
theorem seqDisk_boundary_and_danglingEdges_preserved [Infinite X] [Finite Pi]
    (hS : IsClosedFamily S) {N : NeighbourhoodScheme S} {A : LocalRule N}
    (hP : A.PreservesInternalPositions) {H G : CausalGraph X Pi Sigma} {ω : List X}
    (hH : H ∈ S) (hω : ValidSeq N A H ω) (hGH : N.seqDisk A H ω = G)
    (hsub : G.verts ⊆ H.internal) :
    Name.posSet (actSeq A ω G).internal = Name.posSet G.internal ∧
      (actSeq A ω G).border = G.border ∧
      (∀ u ∈ G.internal, u.pos ∈ H.boundary (seqNbhd N A H ω) →
        u ∈ (actSeq A ω G).internal) ∧
      G.danglingEdges = (actSeq A ω G).danglingEdges := by
  subst hGH; set W : Set X := seqNbhd N A H ω
  let D : CausalGraph X Pi Sigma := N.seqDisk A H ω
  let C : CausalGraph X Pi Sigma := H.inducePos Wᶜ
  have hDS : D ∈ S := N.seqDisk_mem_family hS A hH ω
  have hpos_eq := posSet_internal_actSeq_eq hS hP ω hDS
  have hborder_eq := border_actSeq_eq hS hP ω hDS
  have hBnd : ∀ u ∈ D.internal, u.pos ∈ H.boundary W → u ∈ (actSeq A ω D).internal :=
    fun u hu hbound ↦ mem_internal_actSeq_seqDisk_of_mem_boundary_of_mem_posSet hS A hH hω rfl
      hsub hu hbound (hpos_eq.symm ▸ Name.pos_mem_posSet hu)
  have hBsub : D.border ⊆ C.internal := seqDisk_border_subset_compl_internal hsub
  obtain ⟨hcomp, _⟩ := isStarLocal hS A ω hH hω
  let J : CausalGraph X Pi Sigma := (actSeq A ω D).join C
  have hAJ : actSeq A ω D ≤ J := CausalGraph.le_join_left hcomp
  have hCJ : C ≤ J := CausalGraph.le_join_right hcomp
  refine ⟨hpos_eq, hborder_eq, hBnd, Set.Subset.antisymm ?_ ?_⟩
  · intro e heDang; obtain ⟨heD, heB⟩ := D.mem_danglingEdges_iff.mp heDang
    refine (actSeq A ω D).mem_danglingEdges_iff.mpr ⟨?_, hborder_eq.symm ▸ heB⟩
    have heH : e ∈ H.edges := CausalGraph.edges_subset_of_le (N.seqDisk_le A H ω) heD
    have heC : e ∈ C.edges := by
      change e ∈ (H.inducePos Wᶜ).edges
      rw [H.inducePos_edges Wᶜ]
      exact ⟨heH, heB.imp (fun h ↦ H.inducePos_internal Wᶜ ▸ hBsub h)
        (fun h ↦ H.inducePos_internal Wᶜ ▸ hBsub h)⟩
    rw [CausalGraph.le_iff_eq_induce_internal.mp hAJ, J.induce_edges,
      Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hAJ)]
    refine ⟨CausalGraph.edges_subset_of_le hCJ heC, ?_⟩
    have h_end : ∀ {u v : Name X}, u ∈ D.internal → v ∈ D.border →
        ((e.1.vertex = u ∧ e.2.vertex = v) ∨ (e.1.vertex = v ∧ e.2.vertex = u)) →
          u ∈ (actSeq A ω D).internal := fun {u v} huI hvB huv ↦ by
      have huHW : u ∈ H.internal ∧ u.pos ∈ W := by
        change u ∈ (N.seqDisk A H ω).internal at huI
        rw [N.seqDisk_def, H.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff] at huI
        exact huI
      refine hBnd u huI (H.mem_boundary_iff.mpr ⟨huHW.2, fun hInt ↦ ?_⟩)
      have hvC := hBsub hvB; rw [H.inducePos_internal, Set.mem_inter_iff] at hvC
      refine (Name.mem_liftPos_iff.mp hvC.2)
        ((H.mem_interior_iff.mp hInt).2 (Name.pos_mem_posSet ?_))
      have he_u : e ∈ (H.inducePos {u.pos}).edges := by
        rw [H.inducePos_edges {u.pos}]
        exact ⟨heH, huv.elim
          (fun h ↦ Or.inl ⟨h.1 ▸ huHW.1, Name.mem_liftPos_iff.mpr (by simp [h.1])⟩)
          (fun h ↦ Or.inr ⟨h.2 ▸ huHW.1, Name.mem_liftPos_iff.mpr (by simp [h.2])⟩)⟩
      exact huv.elim (fun h ↦ h.2 ▸ ((H.inducePos {u.pos}).edges_mem_verts he_u).2)
        (fun h ↦ h.1 ▸ ((H.inducePos {u.pos}).edges_mem_verts he_u).1)
    exact (D.edges_not_both_border heD).elim
      (fun h1I ↦ Or.inl (h_end h1I
        (heB.resolve_left (D.not_mem_border_of_mem_internal h1I)) (Or.inl ⟨rfl, rfl⟩)))
      (fun h2I ↦ Or.inr (h_end h2I
        (heB.resolve_right (D.not_mem_border_of_mem_internal h2I)) (Or.inr ⟨rfl, rfl⟩)))
  · intro e heDang; obtain ⟨heA, heB⟩ := (actSeq A ω D).mem_danglingEdges_iff.mp heDang
    rw [hborder_eq] at heB; refine D.mem_danglingEdges_iff.mpr ⟨?_, heB⟩
    have heC : e ∈ C.edges := by
      rw [CausalGraph.le_iff_eq_induce_internal.mp hCJ, J.induce_edges,
        Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hCJ)]
      exact ⟨CausalGraph.edges_subset_of_le hAJ heA, heB.imp (fun h ↦ hBsub h) (fun h ↦ hBsub h)⟩
    have heH : e ∈ H.edges := CausalGraph.edges_subset_of_le (H.inducePos_le Wᶜ) heC
    have hW_sub : W ⊆ Name.posSet H.internal := seqNbhd_subset_posSet_internal hS A hH hω
    have hposD : Name.posSet D.internal = W := posSet_internal_seqDisk hS A hH hω
    change e ∈ (N.seqDisk A H ω).edges
    rw [N.seqDisk_def, H.inducePos_edges W]
    refine ⟨heH, ?_⟩
    exact ((actSeq A ω D).edges_not_both_border heA).imp
      (fun h1A ↦ have hp1 := hposD ▸ hpos_eq ▸ Name.pos_mem_posSet h1A
        ⟨H.mem_internal_of_pos_mem_posSet (H.edges_mem_verts heH).1 (hW_sub hp1),
          Name.mem_liftPos_iff.mpr hp1⟩)
      (fun h2A ↦ have hp2 := hposD ▸ hpos_eq ▸ Name.pos_mem_posSet h2A
        ⟨H.mem_internal_of_pos_mem_posSet (H.edges_mem_verts heH).2 (hW_sub hp2),
          Name.mem_liftPos_iff.mpr hp2⟩)

end StarPreservation

end Papers.arxiv_2609_25188
