module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tight Cycles, Vertex Links, and Extremal Bounds (`arXiv:2608.24740v1`)

This module develops unlabeled hypergraph copy counts, `3`-uniform tight cycles, tight cycles
minus an edge, the forbidden hypergraph $K_{1,2,2}$, vertex links, pair neighborhoods, tight
paths, and the foundational extremal bounds for $K_{1,2,2}$-free `3`-uniform hypergraphs from
Section 1 and Section 3 of Basu--Reiher--Rödl--Schacht (`arXiv:2608.24740v1`,
`sparse-removal.tex`), proved under standard Lean axioms.

## Main declarations

- **Unlabeled copy counts**: `copyCount`, `copyCount_def`, `copyCount_eq_zero_iff`,
  `copyCount_pos_iff`, `copyCount_le_injHomCount`, `injHomCount_le_factorial_mul_copyCount`,
  `copyCount_mono`, and `card_disjoint_tuples_le_copyCount`.
- **Tight cycles, minus-cycles, $K_{1,2,2}$, links, and tight paths**: `tightCycleEdge`,
  `tightCycle`, `tightCycleMinus`, `c7Minus`, `k122`, `vertexLink`, `pairNeighborhood`, and
  `IsTightPath`.
- **Link characterization and extremal bounds**: `k122_free_iff_forall_vertexLink_c4_free`,
  `tightPath_mid_unique_of_k122_free`, `injHomCount_c7Minus_le_pow_four`,
  `copyCount_c7Minus_le_pow_four`, `card_edgeFinset_vertexLink`,
  `degree_le_rpow_of_k122_free`, `card_edges_le_one_third_rpow_of_k122_free`,
  `card_edges_le_rpow_of_k122_free`, and `card_induce_edges_le_rpow_of_k122_free`.

## Source correspondence

- Section 1 (`sparse-removal.tex`, lines 359–431, Figures `\label{fig:c7minus}` and
  `\label{fig:K122free}`): `tightCycle`, `tightCycleMinus`, `c7Minus`, `k122`, `vertexLink`,
  `k122_free_iff_forall_vertexLink_c4_free`, `IsTightPath`, `tightPath_mid_unique_of_k122_free`,
  `copyCount_c7Minus_le_pow_four`, `degree_le_rpow_of_k122_free`,
  `card_edges_le_rpow_of_k122_free`.
- Section 2 (`sparse-removal.tex`, lines 760–766): `card_induce_edges_le_rpow_of_k122_free`.
- Section 3 (`sparse-removal.tex`, lines 851–860): `pairNeighborhood`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Unlabeled Subhypergraph Copy Counts -/

section CopyCount

variable {r : ℕ} {U V : Type*}

/-- Number of unlabeled subhypergraphs of `H` isomorphic to `F`, counted as distinct pairs
`(S, E')` of vertex image and hyperedge-set image induced by embeddings `f : U ↪ V`. -/
noncomputable def copyCount [Fintype U] [Fintype V] (F : UniformHypergraph r U)
    (H : UniformHypergraph r V) : ℕ := by
  classical
  exact #((Finset.univ.filter fun f : U ↪ V ↦ F.IsHom H f).image fun f : U ↪ V ↦
    (Finset.univ.image ⇑f, F.edges.image fun e ↦ e.image ⇑f))

/-- Explicit formula for `copyCount F H` under decidable equality on `V`. -/
theorem copyCount_def [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    copyCount F H = #((Finset.univ.filter fun f : U ↪ V ↦ F.IsHom H f).image fun f : U ↪ V ↦
      (Finset.univ.image ⇑f, F.edges.image fun e ↦ e.image ⇑f)) := by
  classical
  unfold copyCount
  congr!

/-- `copyCount F H = 0` if and only if `F` does not embed into `H`. -/
@[simp] theorem copyCount_eq_zero_iff [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    copyCount F H = 0 ↔ ¬ F.Embeds H := by
  classical
  rw [copyCount_def, card_eq_zero, image_eq_empty, filter_eq_empty_iff,
    UniformHypergraph.embeds_iff]
  constructor
  · intro h ⟨f, hf_emb⟩
    rcases UniformHypergraph.isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
    exact h (mem_univ ⟨f, hf_inj⟩) hf_hom
  · intro h f _ hf_hom
    exact h ⟨f, UniformHypergraph.isEmbed_iff.mpr ⟨f.injective, hf_hom⟩⟩

/-- `0 < copyCount F H` if and only if `F` embeds into `H`. -/
theorem copyCount_pos_iff [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    0 < copyCount F H ↔ F.Embeds H := by
  rw [Nat.pos_iff_ne_zero, ne_eq, copyCount_eq_zero_iff, not_not]

/-- The unlabeled copy count never exceeds the labeled injective homomorphism count. -/
theorem copyCount_le_injHomCount [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    copyCount F H ≤ F.injHomCount H := by
  classical
  rw [copyCount_def, UniformHypergraph.injHomCount_def]
  exact card_image_le

/-- Every unlabeled copy of `F` in `H` arises from at most `(|U|)!` labeled embeddings. -/
theorem injHomCount_le_factorial_mul_copyCount [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    F.injHomCount H ≤ (Fintype.card U).factorial * copyCount F H := by
  classical
  rw [copyCount_def, UniformHypergraph.injHomCount_def]
  set A := Finset.univ.filter fun f : U ↪ V ↦ F.IsHom H f
  set π : (U ↪ V) → Finset V × Finset (Finset V) :=
    fun f ↦ (Finset.univ.image (f : U → V), F.edges.image fun e ↦ e.image (f : U → V))
  refine Finset.card_le_mul_card_image A (Fintype.card U).factorial fun y hy ↦ ?_
  rcases mem_image.mp hy with ⟨f₀, _, rfl⟩
  have hsub : ∀ f ∈ A.filter (fun x ↦ π x = π f₀), ∀ u : U, ∃ u' : U, f₀ u' = f u := by
    intro f hf u
    have hEq : Finset.univ.image (f : U → V) = Finset.univ.image (f₀ : U → V) :=
      congrArg Prod.fst (mem_filter.mp hf).2
    have hmem : f u ∈ Finset.univ.image (f₀ : U → V) :=
      hEq ▸ mem_image_of_mem (f : U → V) (mem_univ u)
    rcases mem_image.mp hmem with ⟨u', _, hu'⟩
    exact ⟨u', hu'⟩
  let σ : {f // f ∈ A.filter (fun x ↦ π x = π f₀)} → Equiv.Perm U := fun ⟨f, hf⟩ ↦ by
    let g : U → U := fun u ↦ Classical.choose (hsub f hf u)
    have hg : ∀ u, f₀ (g u) = f u := fun u ↦ Classical.choose_spec (hsub f hf u)
    have hg_inj : Function.Injective g := fun u₁ u₂ hgu ↦
      f.injective (by rw [← hg u₁, ← hg u₂, hgu])
    exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hσ_inj : Function.Injective σ := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
    ext u
    have h₁ : f₀ (σ ⟨f₁, hf₁⟩ u) = f₁ u := Classical.choose_spec (hsub f₁ hf₁ u)
    have h₂ : f₀ (σ ⟨f₂, hf₂⟩ u) = f₂ u := Classical.choose_spec (hsub f₂ hf₂ u)
    rw [← h₁, ← h₂, hEq]
  calc
    #(A.filter (fun x ↦ π x = π f₀))
      = Fintype.card {f // f ∈ A.filter (fun x ↦ π x = π f₀)} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Equiv.Perm U) := Fintype.card_le_of_injective σ hσ_inj
    _ = (Fintype.card U).factorial := Fintype.card_perm

/-- Monotonicity of `copyCount` with respect to hyperedge inclusion. -/
theorem copyCount_mono [Fintype U] [Fintype V] (F : UniformHypergraph r U)
    {H₁ H₂ : UniformHypergraph r V} (h : H₁.edges ⊆ H₂.edges) :
    copyCount F H₁ ≤ copyCount F H₂ := by
  classical
  rw [copyCount_def, copyCount_def]
  refine card_le_card (image_subset_image fun f hf ↦ ?_)
  exact mem_filter.mpr ⟨mem_univ f, (mem_filter.mp hf).2.mono_right h⟩

/-- Pairwise-disjoint vertex-class homomorphisms yield distinct unlabeled copies of `F` in `H`. -/
theorem card_disjoint_tuples_le_copyCount [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {S : U → Finset V} (hS : Pairwise fun u₁ u₂ ↦ Disjoint (S u₁) (S u₂))
    {T : Finset (U → V)} (hT : ∀ g ∈ T, (∀ u, g u ∈ S u) ∧ F.IsHom H g) :
    #T ≤ copyCount F H := by
  classical
  rw [copyCount_def]
  have hinj_map : ∀ g ∈ T, Function.Injective g := by
    intro g hg u₁ u₂ hgu
    by_contra hne
    exact Finset.disjoint_left.mp (hS hne) ((hT g hg).1 u₁) (hgu ▸ (hT g hg).1 u₂)
  let Φ : (U → V) → Finset V × Finset (Finset V) :=
    fun g ↦ (Finset.univ.image g, F.edges.image fun e ↦ e.image g)
  refine Finset.card_le_card_of_injOn Φ (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ hEq ↦ ?_)
  · refine mem_image.mpr ⟨⟨g, hinj_map g hg⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (hT g hg).2⟩
  · funext u
    have himg : Finset.univ.image g₁ = Finset.univ.image g₂ := congrArg Prod.fst hEq
    have hmem : g₁ u ∈ Finset.univ.image g₂ := himg ▸ mem_image_of_mem g₁ (mem_univ u)
    rcases mem_image.mp hmem with ⟨u', _, hu'⟩
    have h_eq_idx : u = u' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hS hne) ((hT g₁ hg₁).1 u) (hu' ▸ (hT g₂ hg₂).1 u')
    subst h_eq_idx
    exact hu'.symm

end CopyCount

/-! ### 2. Tight Cycles, $K_{1,2,2}$, Vertex Links, Tight Paths, and Extremal Bounds -/

section TightCyclesAndLinks

/-- Consecutive triple `{i - 1, i, i + 1}` in `ZMod k`. -/
def tightCycleEdge (k : ℕ) (i : ZMod k) : Finset (ZMod k) := {i - 1, i, i + 1}

/-- Explicit formula for `tightCycleEdge k i`. -/
theorem tightCycleEdge_def (k : ℕ) (i : ZMod k) :
    tightCycleEdge k i = {i - 1, i, i + 1} := by rfl

/-- Membership characterization for `tightCycleEdge k i`. -/
@[simp] theorem mem_tightCycleEdge_iff {k : ℕ} {i x : ZMod k} :
    x ∈ tightCycleEdge k i ↔ x = i - 1 ∨ x = i ∨ x = i + 1 := by
  simp [tightCycleEdge_def]

/-- For `4 ≤ k`, each consecutive triple `{i - 1, i, i + 1}` in `ZMod k` has size `3`. -/
theorem card_tightCycleEdge {k : ℕ} (hk : 4 ≤ k) (i : ZMod k) :
    #(tightCycleEdge k i) = 3 := by
  have h10 : ((1 : ℕ) : ZMod k) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h20 : ((2 : ℕ) : ZMod k) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hne1 : i - 1 ≠ i := by
    intro h
    apply h10
    simpa using sub_eq_zero.mpr h.symm
  have hne2 : i ≠ i + 1 := by
    intro h
    apply h10
    have h' : (i + 1) - i = 0 := sub_eq_zero.mpr h.symm
    simpa using h'
  have hne3 : i - 1 ≠ i + 1 := by
    intro h
    apply h20
    have h' : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr h.symm
    have h2 : (i + 1) - (i - 1) = ((2 : ℕ) : ZMod k) := by
      push_cast
      ring
    exact h2 ▸ h'
  rw [tightCycleEdge_def, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · exact mem_singleton.not.mpr hne2
  · rw [mem_insert, mem_singleton]
    push Not
    exact ⟨hne1, hne3⟩

private lemma mem_image_natCast_range_zmod {k : ℕ} (hk : 1 ≤ k) (i : ZMod k) :
    i ∈ (Finset.range k).image (Nat.cast : ℕ → ZMod k) := by
  have _ : NeZero k := ⟨by omega⟩
  exact mem_image.mpr ⟨i.val, mem_range.mpr (ZMod.val_lt i), ZMod.natCast_zmod_val i⟩

/-- The `3`-uniform tight cycle $\mathcal{C}_k$ on `ZMod k` for `4 ≤ k`. -/
def tightCycle (k : ℕ) (hk : 4 ≤ k) : UniformHypergraph 3 (ZMod k) where
  edges := ((Finset.range k).image (Nat.cast : ℕ → ZMod k)).image (tightCycleEdge k)
  edge_card := by
    intro e he
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact card_tightCycleEdge hk i

/-- Definitional unfolding of `(tightCycle k hk).edges`. -/
theorem tightCycle_def (k : ℕ) (hk : 4 ≤ k) :
    (tightCycle k hk).edges =
      ((Finset.range k).image (Nat.cast : ℕ → ZMod k)).image (tightCycleEdge k) := by rfl

/-- Membership in `(tightCycle k hk).edges`. -/
@[simp] theorem mem_tightCycle_edges_iff {k : ℕ} {hk : 4 ≤ k} {e : Finset (ZMod k)} :
    e ∈ (tightCycle k hk).edges ↔ ∃ i : ZMod k, tightCycleEdge k i = e := by
  rw [tightCycle_def, mem_image]
  exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩,
    fun ⟨i, h⟩ ↦ ⟨i, mem_image_natCast_range_zmod (by omega) i, h⟩⟩

/-- The `3`-uniform tight cycle minus one edge $\mathcal{C}_k^-$ on `ZMod k` for `4 ≤ k`,
obtained by omitting `{-1, 0, 1}`. -/
def tightCycleMinus (k : ℕ) (hk : 4 ≤ k) : UniformHypergraph 3 (ZMod k) where
  edges := (((Finset.range k).image (Nat.cast : ℕ → ZMod k)).filter (· ≠ 0)).image
    (tightCycleEdge k)
  edge_card := by
    intro e he
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact card_tightCycleEdge hk i

/-- Definitional unfolding of `(tightCycleMinus k hk).edges`. -/
theorem tightCycleMinus_def (k : ℕ) (hk : 4 ≤ k) :
    (tightCycleMinus k hk).edges =
      (((Finset.range k).image (Nat.cast : ℕ → ZMod k)).filter (· ≠ 0)).image
        (tightCycleEdge k) := by rfl

/-- Membership in `(tightCycleMinus k hk).edges`. -/
@[simp] theorem mem_tightCycleMinus_edges_iff {k : ℕ} {hk : 4 ≤ k} {e : Finset (ZMod k)} :
    e ∈ (tightCycleMinus k hk).edges ↔ ∃ i : ZMod k, i ≠ 0 ∧ tightCycleEdge k i = e := by
  rw [tightCycleMinus_def, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (mem_filter.mp hi).2, rfl⟩
  · rintro ⟨i, hi0, rfl⟩
    exact ⟨i, mem_filter.mpr ⟨mem_image_natCast_range_zmod (by omega) i, hi0⟩, rfl⟩

/-- The `7`-vertex tight cycle minus one hyperedge $\mathcal{C}_7^-$. -/
abbrev c7Minus : UniformHypergraph 3 (ZMod 7) := tightCycleMinus 7 (by norm_num)

/-- Characterization of the six hyperedges of `c7Minus`. -/
theorem mem_c7Minus_edges_iff {e : Finset (ZMod 7)} :
    e ∈ c7Minus.edges ↔ ∃ i : ZMod 7, i ≠ 0 ∧ tightCycleEdge 7 i = e :=
  mem_tightCycleMinus_edges_iff

private lemma tightCycleEdge_seven_injective : Function.Injective (tightCycleEdge 7) := by
  decide

/-- `c7Minus` has exactly `6` hyperedges. -/
@[simp] theorem card_c7Minus_edges : #c7Minus.edges = 6 := by
  have heq : c7Minus.edges = ((Finset.univ : Finset (ZMod 7)).filter (· ≠ 0)).image
      (tightCycleEdge 7) := by
    ext e
    simp
  have hnz : #((Finset.univ : Finset (ZMod 7)).filter (· ≠ 0)) = 6 := by decide
  rw [heq, card_image_of_injective _ tightCycleEdge_seven_injective, hnz]

/-- `c7Minus` has at least one hyperedge. -/
theorem c7Minus_edges_nonempty : c7Minus.edges.Nonempty :=
  card_pos.mp (by rw [card_c7Minus_edges]; decide)

/-- The complete tripartite `3`-uniform hypergraph $K_{1,2,2}$ on `Fin 5` with vertex classes
`{0}`, `{1, 2}`, and `{3, 4}` and four hyperedges. -/
def k122 : UniformHypergraph 3 (Fin 5) where
  edges := {{0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}}
  edge_card := by decide

/-- Explicit edge set of `k122`. -/
theorem k122_def :
    k122.edges = ({{0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}} : Finset (Finset (Fin 5))) := by
  rfl

/-- `k122` has `4` hyperedges. -/
@[simp] theorem card_k122_edges : #k122.edges = 4 := by decide

/-- The link graph of a vertex `w` in a `3`-uniform hypergraph `H` on `{v : V // v ≠ w}`,
where distinct vertices `x, y` are adjacent iff `{w, x, y} ∈ H.edges`. -/
def vertexLink {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (w : V) :
    SimpleGraph {v : V // v ≠ w} where
  Adj x y := x ≠ y ∧ ({w, x.1, y.1} : Finset V) ∈ H.edges
  symm := ⟨by
    rintro x y ⟨hne, he⟩
    refine ⟨hne.symm, ?_⟩
    have hset : ({w, y.1, x.1} : Finset V) = {w, x.1, y.1} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    exact hset ▸ he⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

/-- Adjacency characterization in `vertexLink H w`. -/
@[simp] theorem vertexLink_adj {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {w : V}
    {x y : {v : V // v ≠ w}} :
    (vertexLink H w).Adj x y ↔ x ≠ y ∧ ({w, x.1, y.1} : Finset V) ∈ H.edges := by rfl

/-- Decidable adjacency instance on `vertexLink H w`. -/
instance instDecidableRelVertexLinkAdj {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (w : V) : DecidableRel (vertexLink H w).Adj :=
  fun _ _ ↦ decidable_of_iff' _ vertexLink_adj

/-- The pair neighborhood `N_H(x, y) = {z : V | {x, y, z} ∈ H.edges}` in a `3`-uniform
hypergraph `H`. -/
def pairNeighborhood {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (x y : V) :
    Finset V :=
  (H.edges.biUnion id).filter fun z ↦ ({x, y, z} : Finset V) ∈ H.edges

/-- Explicit formula for `pairNeighborhood H x y`. -/
theorem pairNeighborhood_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (x y : V) :
    pairNeighborhood H x y =
      (H.edges.biUnion id).filter fun z ↦ ({x, y, z} : Finset V) ∈ H.edges := by rfl

/-- `z ∈ pairNeighborhood H x y` iff `{x, y, z} ∈ H.edges`. -/
@[simp] theorem mem_pairNeighborhood_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {x y z : V} :
    z ∈ pairNeighborhood H x y ↔ ({x, y, z} : Finset V) ∈ H.edges := by
  rw [pairNeighborhood_def, mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [mem_biUnion]
  exact ⟨{x, y, z}, h, by simp⟩

/-- On a finite vertex type, `pairNeighborhood H x y` equals
`{z ∈ univ | {x, y, z} ∈ H.edges}`. -/
theorem pairNeighborhood_eq_filter_univ {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (x y : V) :
    pairNeighborhood H x y = Finset.univ.filter fun z ↦ ({x, y, z} : Finset V) ∈ H.edges := by
  ext z
  simp

/-- Symmetry of `pairNeighborhood` in `x` and `y`. -/
theorem pairNeighborhood_comm {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (x y : V) : pairNeighborhood H x y = pairNeighborhood H y x := by
  ext z
  simp only [mem_pairNeighborhood_iff]
  have hset : ({x, y, z} : Finset V) = {y, x, z} := by
    ext u; simp only [mem_insert, mem_singleton]; tauto
  rw [hset]

/-- For `x ≠ y`, `#(pairNeighborhood H x y)` equals `H.codegree {x, y}`. -/
theorem card_pairNeighborhood_eq_codegree {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {x y : V} (hxy : x ≠ y) :
    #(pairNeighborhood H x y) = H.codegree {x, y} := by
  rw [UniformHypergraph.codegree_def]
  refine card_bij (fun z _ ↦ ({x, y, z} : Finset V))
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ _ hEq ↦ ?_) (fun e he ↦ ?_)
  · rw [mem_filter]
    refine ⟨mem_pairNeighborhood_iff.mp hz, ?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hu'
    · simp
    · rw [mem_singleton.mp hu']; simp
  · have he₁ := H.edge_card _ (mem_pairNeighborhood_iff.mp hz₁)
    have hmem : z₁ ∈ ({x, y, z₂} : Finset V) := by
      rw [← hEq]; simp
    rcases mem_insert.mp hmem with rfl | hmem'
    · exfalso
      have hle : #({z₁, y, z₁} : Finset V) ≤ 2 := by
        have hEqSet : ({z₁, y, z₁} : Finset V) = {z₁, y} := by
          ext u; simp only [mem_insert, mem_singleton]; tauto
        rw [hEqSet]
        exact card_le_two
      omega
    · rcases mem_insert.mp hmem' with rfl | hmem''
      · exfalso
        have hle : #({x, z₁, z₁} : Finset V) ≤ 2 := by
          have hEqSet : ({x, z₁, z₁} : Finset V) = {x, z₁} := by ext u; simp
          rw [hEqSet]
          exact card_le_two
        omega
      · exact mem_singleton.mp hmem''
  · rcases mem_filter.mp he with ⟨heH, hsub⟩
    have hx : x ∈ e := hsub (by simp)
    have hy : y ∈ e := hsub (by simp)
    have hcard : #(e \ {x, y}) = 1 := by
      have hsub' : ({x, y} : Finset V) ⊆ e := hsub
      rw [card_sdiff_of_subset hsub', H.edge_card e heH, card_pair hxy]
    rcases card_eq_one.mp hcard with ⟨z, hz⟩
    have hEqEdge : ({x, y, z} : Finset V) = e := by
      ext u
      have hu_sdiff : u ∈ e \ {x, y} ↔ u = z := by rw [hz, mem_singleton]
      rw [mem_sdiff, mem_insert, mem_singleton] at hu_sdiff
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact hx
        · exact hy
        · exact (hu_sdiff.mpr rfl).1
      · intro hue
        by_cases hux : u = x
        · exact Or.inl hux
        · by_cases huy : u = y
          · exact Or.inr (Or.inl huy)
          · exact Or.inr (Or.inr (hu_sdiff.mp ⟨hue, by tauto⟩))
    exact ⟨z, mem_pairNeighborhood_iff.mpr (hEqEdge.symm ▸ heH), hEqEdge⟩

/-- A `3`-uniform hypergraph `H` is $K_{1,2,2}$-free iff every vertex link is $C_4$-free. -/
theorem k122_free_iff_forall_vertexLink_c4_free {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    ¬ k122.Embeds H ↔ ∀ w : V, (SimpleGraph.cycleGraph 4).Free (vertexLink H w) := by
  simp_rw [SimpleGraph.free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two]
  constructor
  · rintro hfree w ⟨c⟩
    apply hfree
    let f : Fin 5 → V := fun i ↦ match i with
      | 0 => w
      | 1 => (c (.inl 0)).1
      | 2 => (c (.inl 1)).1
      | 3 => (c (.inr 0)).1
      | 4 => (c (.inr 1)).1
    refine UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr ⟨?_, ?_⟩⟩
    · intro i j hij
      have hne_w : ∀ x : Fin 2 ⊕ Fin 2, (c x).1 ≠ w := fun x ↦ (c x).2
      have hc_inj : ∀ x y : Fin 2 ⊕ Fin 2, (c x).1 = (c y).1 → x = y :=
        fun x y h ↦ c.injective (Subtype.ext h)
      fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp only [f] at hij <;> exfalso
      all_goals first
        | exact hne_w _ hij.symm
        | exact hne_w _ hij
        | (have h := hc_inj _ _ hij; revert h; decide)
    · rw [UniformHypergraph.isHom_iff, k122_def]
      have hadj : ∀ (a b : Fin 2), ({w, (c (.inl a)).1, (c (.inr b)).1} : Finset V) ∈ H.edges := by
        intro a b
        have h : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl a) (.inr b) := by simp
        exact (vertexLink_adj.mp (c.toHom.map_adj h)).2
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simpa [f, image_insert, image_singleton] using hadj 0 0
      · simpa [f, image_insert, image_singleton] using hadj 0 1
      · simpa [f, image_insert, image_singleton] using hadj 1 0
      · simpa [f, image_insert, image_singleton] using hadj 1 1
  · intro hlinks emb
    rcases UniformHypergraph.embeds_iff.mp emb with ⟨f, hf_emb⟩
    rcases UniformHypergraph.isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
    let w := f 0
    have hne : ∀ (i : Fin 5), i ≠ 0 → f i ≠ w := fun i hi h ↦ hi (hf_inj h)
    let g : Fin 2 ⊕ Fin 2 → {v : V // v ≠ w} := fun x ↦ match x with
      | .inl 0 => ⟨f 1, hne 1 (by decide)⟩
      | .inl 1 => ⟨f 2, hne 2 (by decide)⟩
      | .inr 0 => ⟨f 3, hne 3 (by decide)⟩
      | .inr 1 => ⟨f 4, hne 4 (by decide)⟩
    have hg_inj : Function.Injective g := by
      rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        intro h <;> (try rfl) <;> exfalso <;> dsimp only [g] at h <;>
        injection h with h' <;> have := hf_inj h' <;> revert this <;> decide
    have hg_hom : ∀ {x y}, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj x y →
        (vertexLink H w).Adj (g x) (g y) := by
      have hedge : ∀ (i j : Fin 5), ({0, i, j} : Finset (Fin 5)) ∈ k122.edges →
          ({w, f i, f j} : Finset V) ∈ H.edges := by
        intro i j hij
        have himg := hf_hom.image_mem hij
        simpa [w, image_insert, image_singleton] using himg
      rintro (a | a) (b | b) hadj
      · simp at hadj
      · have hne_ab : g (.inl a) ≠ g (.inr b) := fun h ↦ Sum.inl_ne_inr (hg_inj h)
        fin_cases a <;> fin_cases b
        · exact vertexLink_adj.mpr ⟨hne_ab, hedge 1 3 (by decide)⟩
        · exact vertexLink_adj.mpr ⟨hne_ab, hedge 1 4 (by decide)⟩
        · exact vertexLink_adj.mpr ⟨hne_ab, hedge 2 3 (by decide)⟩
        · exact vertexLink_adj.mpr ⟨hne_ab, hedge 2 4 (by decide)⟩
      · have hne_ab : g (.inl b) ≠ g (.inr a) := fun h ↦ Sum.inl_ne_inr (hg_inj h)
        fin_cases a <;> fin_cases b
        · exact (vertexLink_adj.mpr ⟨hne_ab, hedge 1 3 (by decide)⟩).symm
        · exact (vertexLink_adj.mpr ⟨hne_ab, hedge 2 3 (by decide)⟩).symm
        · exact (vertexLink_adj.mpr ⟨hne_ab, hedge 1 4 (by decide)⟩).symm
        · exact (vertexLink_adj.mpr ⟨hne_ab, hedge 2 4 (by decide)⟩).symm
      · simp at hadj
    exact hlinks w ⟨⟨⟨g, hg_hom⟩, hg_inj⟩⟩

/-- A quadruple `(w, x, y, z)` forms a tight path in `H` if `{w, x, y} ∈ H.edges` and
`{x, y, z} ∈ H.edges`. -/
def IsTightPath {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (w x y z : V) : Prop :=
  ({w, x, y} : Finset V) ∈ H.edges ∧ ({x, y, z} : Finset V) ∈ H.edges

/-- Definitional unfolding of `IsTightPath H w x y z`. -/
theorem isTightPath_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (w x y z : V) :
    IsTightPath H w x y z =
      (({w, x, y} : Finset V) ∈ H.edges ∧ ({x, y, z} : Finset V) ∈ H.edges) := by rfl

/-- Characterization of `IsTightPath H w x y z`. -/
@[simp] theorem isTightPath_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {w x y z : V} :
    IsTightPath H w x y z ↔
      ({w, x, y} : Finset V) ∈ H.edges ∧ ({x, y, z} : Finset V) ∈ H.edges := by rfl

private lemma distinct_of_triple_mem_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {a b c : V} (h : ({a, b, c} : Finset V) ∈ H.edges) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hcard := H.edge_card _ h
  refine ⟨?_, ?_, ?_⟩ <;> intro hEq <;> subst hEq
  · have : #({a, a, c} : Finset V) ≤ 2 := by
      have hs : ({a, a, c} : Finset V) = {a, c} := by ext u; simp
      rw [hs]; exact card_le_two
    omega
  · have : #({a, b, a} : Finset V) ≤ 2 := by
      have hs : ({a, b, a} : Finset V) = {a, b} := by
        ext u; simp only [mem_insert, mem_singleton]; tauto
      rw [hs]; exact card_le_two
    omega
  · have : #({a, b, b} : Finset V) ≤ 2 := by
      have hs : ({a, b, b} : Finset V) = {a, b} := by ext u; simp
      rw [hs]; exact card_le_two
    omega

/-- In a $K_{1,2,2}$-free `3`-uniform hypergraph, for fixed `w ≠ z` and `y`, there is at most
one vertex `x` completing a tight path `(w, x, y, z)`. -/
theorem tightPath_mid_unique_of_k122_free {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) {w x₁ x₂ y z : V} (hwz : w ≠ z)
    (hp₁ : IsTightPath H w x₁ y z) (hp₂ : IsTightPath H w x₂ y z) :
    x₁ = x₂ := by
  by_contra hx₁₂
  apply hfree
  obtain ⟨hp₁L, hp₁R⟩ := isTightPath_iff.mp hp₁
  obtain ⟨hp₂L, hp₂R⟩ := isTightPath_iff.mp hp₂
  obtain ⟨hwx₁, hwy, hx₁y⟩ := distinct_of_triple_mem_edges hp₁L
  obtain ⟨_, hx₁z, hyz⟩ := distinct_of_triple_mem_edges hp₁R
  obtain ⟨hwx₂, _, hx₂y⟩ := distinct_of_triple_mem_edges hp₂L
  obtain ⟨_, hx₂z, _⟩ := distinct_of_triple_mem_edges hp₂R
  let f : Fin 5 → V := fun i ↦ match i with
    | 0 => y
    | 1 => x₁
    | 2 => x₂
    | 3 => w
    | 4 => z
  refine UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr ⟨?_, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp only [f] at hij <;> exfalso <;> tauto
  · rw [UniformHypergraph.isHom_iff, k122_def]
    have hperm1 : ∀ a b : V, ({y, a, b} : Finset V) = {b, a, y} := by
      intro a b; ext u; simp only [mem_insert, mem_singleton]; tauto
    have hperm2 : ∀ a b : V, ({y, a, b} : Finset V) = {a, y, b} := by
      intro a b; ext u; simp only [mem_insert, mem_singleton]; tauto
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · simpa [f, image_insert, image_singleton, hperm1] using hp₁L
    · simpa [f, image_insert, image_singleton, hperm2] using hp₁R
    · simpa [f, image_insert, image_singleton, hperm1] using hp₂L
    · simpa [f, image_insert, image_singleton, hperm2] using hp₂R

/-- Every $K_{1,2,2}$-free `3`-uniform hypergraph on `V` admits at most `|V| ^ 4` labeled
injective homomorphisms from $\mathcal{C}_7^-$. -/
theorem injHomCount_c7Minus_le_pow_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) :
    c7Minus.injHomCount H ≤ Fintype.card V ^ 4 := by
  rw [UniformHypergraph.injHomCount_def]
  let Φ : (ZMod 7 ↪ V) → V × V × V × V := fun v ↦ (v 0, v 2, v 3, v 5)
  have hcard : #(Finset.univ : Finset (V × V × V × V)) = Fintype.card V ^ 4 := by
    simp [pow_succ, mul_assoc]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn Φ (fun _ _ ↦ mem_univ _) ?_
  intro v hv u hu hEq
  have hv_hom : c7Minus.IsHom H v := (mem_filter.mp hv).2
  have hu_hom : c7Minus.IsHom H u := (mem_filter.mp hu).2
  have hedge : ∀ (f : ZMod 7 ↪ V), c7Minus.IsHom H f → ∀ i : ZMod 7, i ≠ 0 →
      ({f (i - 1), f i, f (i + 1)} : Finset V) ∈ H.edges := by
    intro f hf i hi
    have hmem : tightCycleEdge 7 i ∈ c7Minus.edges :=
      mem_c7Minus_edges_iff.mpr ⟨i, hi, rfl⟩
    simpa [tightCycleEdge_def, image_insert, image_singleton] using hf.image_mem hmem
  have h0 : v 0 = u 0 := congrArg Prod.fst hEq
  have h2 : v 2 = u 2 := congrArg (Prod.fst ∘ Prod.snd) hEq
  have h3 : v 3 = u 3 := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hEq
  have h5 : v 5 = u 5 := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hEq
  have hrev : ∀ a b c : V, ({c, b, a} : Finset V) = {a, b, c} := by
    intro a b c; ext x; simp only [mem_insert, mem_singleton]; tauto
  have hz1 : (1 - 1 : ZMod 7) = 0 ∧ (1 + 1 : ZMod 7) = 2 := by decide
  have hz2 : (2 - 1 : ZMod 7) = 1 ∧ (2 + 1 : ZMod 7) = 3 := by decide
  have hz3 : (3 - 1 : ZMod 7) = 2 ∧ (3 + 1 : ZMod 7) = 4 := by decide
  have hz4 : (4 - 1 : ZMod 7) = 3 ∧ (4 + 1 : ZMod 7) = 5 := by decide
  have hz5 : (5 - 1 : ZMod 7) = 4 ∧ (5 + 1 : ZMod 7) = 6 := by decide
  have hz6 : (6 - 1 : ZMod 7) = 5 ∧ (6 + 1 : ZMod 7) = 0 := by decide
  have h1 : v 1 = u 1 := by
    refine tightPath_mid_unique_of_k122_free hfree (w := v 0) (y := v 2) (z := v 3)
      (fun h ↦ by have := v.injective h; revert this; decide) ?_ ?_
    · rw [isTightPath_iff]
      exact ⟨by simpa [hz1.1, hz1.2] using hedge v hv_hom 1 (by decide),
             by simpa [hz2.1, hz2.2] using hedge v hv_hom 2 (by decide)⟩
    · rw [isTightPath_iff, h0, h2, h3]
      exact ⟨by simpa [hz1.1, hz1.2] using hedge u hu_hom 1 (by decide),
             by simpa [hz2.1, hz2.2] using hedge u hu_hom 2 (by decide)⟩
  have h4 : v 4 = u 4 := by
    refine tightPath_mid_unique_of_k122_free hfree (w := v 5) (y := v 3) (z := v 2)
      (fun h ↦ by have := v.injective h; revert this; decide) ?_ ?_
    · rw [isTightPath_iff]
      exact ⟨by rw [hrev]; simpa [hz4.1, hz4.2] using hedge v hv_hom 4 (by decide),
             by rw [hrev]; simpa [hz3.1, hz3.2] using hedge v hv_hom 3 (by decide)⟩
    · rw [isTightPath_iff, h5, h3, h2]
      exact ⟨by rw [hrev]; simpa [hz4.1, hz4.2] using hedge u hu_hom 4 (by decide),
             by rw [hrev]; simpa [hz3.1, hz3.2] using hedge u hu_hom 3 (by decide)⟩
  have h6 : v 6 = u 6 := by
    refine tightPath_mid_unique_of_k122_free hfree (w := v 0) (y := v 5) (z := v 4)
      (fun h ↦ by have := v.injective h; revert this; decide) ?_ ?_
    · rw [isTightPath_iff]
      exact ⟨by rw [hrev]; simpa [hz6.1, hz6.2] using hedge v hv_hom 6 (by decide),
             by rw [hrev]; simpa [hz5.1, hz5.2] using hedge v hv_hom 5 (by decide)⟩
    · rw [isTightPath_iff, h0, h5, h4]
      exact ⟨by rw [hrev]; simpa [hz6.1, hz6.2] using hedge u hu_hom 6 (by decide),
             by rw [hrev]; simpa [hz5.1, hz5.2] using hedge u hu_hom 5 (by decide)⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- Every $K_{1,2,2}$-free `3`-uniform hypergraph on `V` contains at most `|V| ^ 4` copies of
$\mathcal{C}_7^-$. -/
theorem copyCount_c7Minus_le_pow_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) :
    copyCount c7Minus H ≤ Fintype.card V ^ 4 :=
  (copyCount_le_injHomCount c7Minus H).trans (injHomCount_c7Minus_le_pow_four hfree)

/-- The number of edges in the vertex link `vertexLink H v` equals the hypergraph degree
`H.degree v`. -/
theorem card_edgeFinset_vertexLink {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    #(vertexLink H v).edgeFinset = H.degree v := by
  rw [UniformHypergraph.degree_def]
  refine card_bij
    (fun s _ ↦ insert v ((Sym2.toFinset s).image Subtype.val))
    (fun s hs ↦ ?_)
    (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_)
    (fun e he ↦ ?_)
  · induction s using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, vertexLink_adj] at hs
    rw [Sym2.toFinset_mk_eq, image_insert, image_singleton, UniformHypergraph.mem_incEdges_iff]
    exact ⟨hs.2, mem_insert_self v _⟩
  · induction s₁ using Sym2.ind with | _ x₁ y₁ =>
    induction s₂ using Sym2.ind with | _ x₂ y₂ =>
    rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq, image_insert, image_singleton,
      image_insert, image_singleton] at hEq
    have hEq_erase : ({x₁.1, y₁.1} : Finset V) = {x₂.1, y₂.1} := by
      have hx₁ : v ∉ ({x₁.1, y₁.1} : Finset V) := by
        simp [x₁.2.symm, y₁.2.symm]
      have hx₂ : v ∉ ({x₂.1, y₂.1} : Finset V) := by
        simp [x₂.2.symm, y₂.2.symm]
      calc
        ({x₁.1, y₁.1} : Finset V) =
            Finset.erase (insert v ({x₁.1, y₁.1} : Finset V)) v := (erase_insert hx₁).symm
        _ = Finset.erase (insert v ({x₂.1, y₂.1} : Finset V)) v := by rw [hEq]
        _ = {x₂.1, y₂.1} := erase_insert hx₂
    have hmem₁ : x₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := hEq_erase ▸ mem_insert_self _ _
    have hmem₂ : y₁.1 ∈ ({x₂.1, y₂.1} : Finset V) :=
      hEq_erase ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, vertexLink_adj] at hs₁
    rcases mem_insert.mp hmem₁ with hx₁x₂ | hx₁y₂
    · have hx : x₁ = x₂ := Subtype.ext hx₁x₂
      rcases mem_insert.mp hmem₂ with hy₁x₂ | hy₁y₂
      · exfalso; exact hs₁.1 (hx.trans (Subtype.ext hy₁x₂).symm)
      · rw [hx, Subtype.ext (mem_singleton.mp hy₁y₂)]
    · have hx : x₁ = y₂ := Subtype.ext (mem_singleton.mp hx₁y₂)
      rcases mem_insert.mp hmem₂ with hy₁x₂ | hy₁y₂
      · rw [hx, Subtype.ext hy₁x₂, Sym2.eq_swap]
      · exfalso
        exact hs₁.1 (hx.trans (Subtype.ext (mem_singleton.mp hy₁y₂)).symm)
  · rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hve⟩
    have hcard_erase : #(e.erase v) = 2 := by
      rw [card_erase_of_mem hve, H.edge_card e heH]
    rcases card_eq_two.mp hcard_erase with ⟨a, b, hab, herase⟩
    have hav : a ≠ v := by
      intro rfl
      exact notMem_erase a e (herase ▸ mem_insert_self a {b})
    have hbv : b ≠ v := by
      intro rfl
      exact notMem_erase b e (herase ▸ mem_insert_of_mem (mem_singleton_self b))
    have he_eq : ({v, a, b} : Finset V) = e := by
      calc
        ({v, a, b} : Finset V) = insert v (e.erase v) := by rw [herase]
        _ = e := insert_erase hve
    refine ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, vertexLink_adj]
      exact ⟨fun h ↦ hab (congrArg Subtype.val h), he_eq.symm ▸ heH⟩
    · rw [Sym2.toFinset_mk_eq, image_insert, image_singleton]
      exact he_eq

/-- Every vertex in a $K_{1,2,2}$-free `3`-uniform hypergraph on `V` has degree at most
`|V| ^ (3 / 2)`. -/
theorem degree_le_rpow_of_k122_free {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) (v : V) :
    (H.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
  set n := Fintype.card V
  by_cases hn : n ≤ 2
  · have hdeg : H.degree v = 0 := by
      rw [UniformHypergraph.degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have heH := (UniformHypergraph.mem_incEdges_iff.mp he).1
      have hle : #e ≤ n := card_le_univ e
      have h3 := H.edge_card e heH
      omega
    rw [hdeg, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · push Not at hn
    set m := Fintype.card {u : V // u ≠ v}
    have hm_eq : m + 1 = n := by
      have hm_val : m = #(Finset.univ.erase v) :=
        Fintype.card_of_subtype (Finset.univ.erase v) fun u ↦ by simp
      have herase : #(Finset.univ.erase v) + 1 = n :=
        card_erase_add_one (mem_univ v)
      omega
    have hm_pos : 1 ≤ m := by omega
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlink_free := (k122_free_iff_forall_vertexLink_c4_free H).mp hfree v
    have hreiman := SimpleGraph.card_edgeFinset_le_reiman_of_free_cycleGraph_four hm_pos hlink_free
    rw [card_edgeFinset_vertexLink] at hreiman
    have hsqrt_le : Real.sqrt (4 * (m : ℝ) - 3) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h2 : (2 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (4 * (n : ℝ)) := by
        rw [Real.sqrt_mul (by positivity),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
      rw [h2]
      exact Real.sqrt_le_sqrt (by linarith)
    have hone_le : (1 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hn1
      linarith
    have hnsqrt : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow,
        show (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)
          by rw [Real.rpow_one],
        ← Real.rpow_add (by linarith)]
      norm_num
    have hstep :
        (m : ℝ) / 4 * (1 + Real.sqrt (4 * (m : ℝ) - 3)) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hsum : 1 + Real.sqrt (4 * (m : ℝ) - 3) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
      calc
        (m : ℝ) / 4 * (1 + Real.sqrt (4 * (m : ℝ) - 3))
          ≤ (m : ℝ) / 4 * (4 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (m : ℝ) * Real.sqrt (n : ℝ) := by ring
        _ ≤ (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hm_le (Real.sqrt_nonneg _)
    exact hreiman.trans (hnsqrt ▸ hstep)

/-- Every $K_{1,2,2}$-free `3`-uniform hypergraph on `V` has at most `(1 / 3) * |V| ^ (5 / 2)`
hyperedges. -/
theorem card_edges_le_one_third_rpow_of_k122_free {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) :
    (#H.edges : ℝ) ≤ (1 / 3 : ℝ) * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) := by
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · have hemp : H.edges = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      have hle : #e ≤ n := card_le_univ e
      have h3 := H.edge_card e he
      omega
    simp [hemp, hn0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hsum : (3 : ℝ) * (#H.edges : ℝ) = ∑ v : V, (H.degree v : ℝ) := by
      exact_mod_cast (UniformHypergraph.sum_degree_eq_mul_card_edges H).symm
    have hle_sum : ∑ v : V, (H.degree v : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc
        ∑ v : V, (H.degree v : ℝ)
          ≤ ∑ _v : V, (n : ℝ) ^ ((3 : ℝ) / 2) :=
            sum_le_sum fun v _ ↦ degree_le_rpow_of_k122_free hfree v
        _ = (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by simp [n]
    have hrpow : (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [show (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)
        by rw [Real.rpow_one], ← Real.rpow_add hn_pos]
      norm_num
    linarith

/-- Every $K_{1,2,2}$-free `3`-uniform hypergraph on `V` has at most `|V| ^ (5 / 2)`
hyperedges. -/
theorem card_edges_le_rpow_of_k122_free {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) :
    (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) := by
  have h1 := card_edges_le_one_third_rpow_of_k122_free hfree
  have hnn : 0 ≤ (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith

/-- For any vertex subset `S ⊆ V` in a $K_{1,2,2}$-free `3`-uniform hypergraph `H`,
`#(H.induce S).edges ≤ (1 / 3) * (#S) ^ (5 / 2)`. -/
theorem card_induce_edges_le_rpow_of_k122_free {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) (S : Finset V) :
    (#(H.induce S).edges : ℝ) ≤ (1 / 3 : ℝ) * (#S : ℝ) ^ ((5 : ℝ) / 2) := by
  let H_S : UniformHypergraph 3 S :=
    { edges := (Finset.univ.powersetCard 3).filter fun f ↦ f.image Subtype.val ∈ H.edges
      edge_card := fun _ hf ↦ (mem_powersetCard.mp (mem_filter.mp hf).1).2 }
  have hcard_eq : #(H.induce S).edges = #H_S.edges := by
    refine card_bij (fun e _ ↦ S.attach.filter fun x ↦ x.1 ∈ e)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun f hf ↦ ?_)
    · rcases UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heH, heS⟩
      have himg : (S.attach.filter fun x ↦ x.1 ∈ e).image Subtype.val = e := by
        ext v
        simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨a, _, hae, hav⟩ ↦ hav ▸ hae, fun hve ↦ ⟨v, heS hve, hve, rfl⟩⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · have hcard_img := card_image_of_injective (S.attach.filter fun x ↦ x.1 ∈ e)
          Subtype.val_injective
        rw [himg, H.edge_card e heH] at hcard_img
        exact hcard_img.symm
      · rw [himg]
        exact heH
    · rcases UniformHypergraph.mem_induce_edges_iff.mp he₁ with ⟨_, he₁S⟩
      rcases UniformHypergraph.mem_induce_edges_iff.mp he₂ with ⟨_, he₂S⟩
      ext v
      constructor <;> intro hv
      · have hmem : (⟨v, he₁S hv⟩ : S) ∈ S.attach.filter (fun x ↦ x.1 ∈ e₂) :=
          hEq ▸ mem_filter.mpr ⟨mem_attach _ _, hv⟩
        exact (mem_filter.mp hmem).2
      · have hmem : (⟨v, he₂S hv⟩ : S) ∈ S.attach.filter (fun x ↦ x.1 ∈ e₁) :=
          hEq.symm ▸ mem_filter.mpr ⟨mem_attach _ _, hv⟩
        exact (mem_filter.mp hmem).2
    · rcases mem_filter.mp hf with ⟨_, hfH⟩
      refine ⟨f.image Subtype.val, UniformHypergraph.mem_induce_edges_iff.mpr ⟨hfH, ?_⟩, ?_⟩
      · intro v hv
        rcases mem_image.mp hv with ⟨x, _, rfl⟩
        exact x.2
      · ext x
        simp only [mem_filter, mem_attach, true_and, mem_image]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hfree_S : ¬ k122.Embeds H_S := by
    intro emb
    rcases UniformHypergraph.embeds_iff.mp emb with ⟨f, hf_emb⟩
    rcases UniformHypergraph.isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
    apply hfree
    refine UniformHypergraph.embeds_iff.mpr
      ⟨Subtype.val ∘ f, UniformHypergraph.isEmbed_iff.mpr
        ⟨Subtype.val_injective.comp hf_inj, ?_⟩⟩
    rw [UniformHypergraph.isHom_iff]
    intro e he
    have himg : e.image f ∈ H_S.edges := hf_hom.image_mem he
    have hval := (mem_filter.mp himg).2
    rwa [Finset.image_image] at hval
  rw [hcard_eq]
  simpa [Fintype.card_coe] using card_edges_le_one_third_rpow_of_k122_free hfree_S

end TightCyclesAndLinks

end Papers.arxiv_2608_24740
