module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02166.Defs

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Connecting Sets, Basic Subgraphs, and Permutation Embeddings

This module defines cut-connecting predicates, component-clique graphs, basic graphs and
decompositions, and uniform-permutation embedding identities for finite simple graphs on `Fin n`.

## Main declarations

* **Connecting sets and component cliques**: `ConnectsSets`, `connectsSets_comap`,
  `connectsSets_unionGraph_iff`, `componentClique`, `connectsSets_componentClique_compl_iff`.
* **Basic graphs and deterministic reduction**: `IsBasicGraph`, `IsBasicSubgraph`,
  `canonBasicGraph`, `IsBasicDecomposition`, `exists_basicSubgraph_componentClique`,
  `exists_basicSubgraph_of_minDeg_pos`.
* **Uniform permutation measure**: `permUniformMeasure`, `permUniformMeasure_isProb`,
  `probReal_perm_comp_emb`, `probReal_perm_inv_eq`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 3.2 (`Lemma \ref{basic}`, basic subgraphs and component cliques): `ConnectsSets`,
  `componentClique`, `IsBasicGraph`, `IsBasicDecomposition`,
  `exists_basicSubgraph_componentClique`, `exists_basicSubgraph_of_minDeg_pos`.
* Section 3.2 (uniform random relabelings): `permUniformMeasure`, `probReal_perm_comp_emb`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset

namespace Papers.arxiv_2602_02166


/-! ### 1. Connecting Sets, Component Cliques, and Basic Graphs -/

section ConnectingSetsAndBasicGraphs

/-- A graph `H` connects vertex sets `A` and `B` when it has an edge between `A` and `B`. -/
def ConnectsSets {V : Type*} (H : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, H.Adj u v

/-- Definitional unfolding of `ConnectsSets`. -/
theorem connectsSets_def {V : Type*} (H : SimpleGraph V) (A B : Set V) :
    ConnectsSets H A B = ∃ u ∈ A, ∃ v ∈ B, H.Adj u v := (rfl)

/-- Characterization of `ConnectsSets`. -/
theorem connectsSets_iff {V : Type*} {H : SimpleGraph V} {A B : Set V} :
    ConnectsSets H A B ↔ ∃ u ∈ A, ∃ v ∈ B, H.Adj u v := (Iff.rfl)

/-- Symmetry of `ConnectsSets`. -/
theorem connectsSets_symm {V : Type*} {H : SimpleGraph V} {A B : Set V}
    (h : ConnectsSets H A B) : ConnectsSets H B A := by
  obtain ⟨u, hu, v, hv, huv⟩ := connectsSets_iff.mp h
  exact connectsSets_iff.mpr ⟨v, hv, u, hu, huv.symm⟩

/-- Commutativity of `ConnectsSets`. -/
theorem connectsSets_comm {V : Type*} (H : SimpleGraph V) (A B : Set V) :
    ConnectsSets H A B ↔ ConnectsSets H B A :=
  ⟨connectsSets_symm, connectsSets_symm⟩

/-- Monotonicity of `ConnectsSets` in the graph. -/
theorem connectsSets_mono {V : Type*} {H₁ H₂ : SimpleGraph V} (hH : H₁ ≤ H₂) {A B : Set V}
    (h : ConnectsSets H₁ A B) : ConnectsSets H₂ A B := by
  obtain ⟨u, hu, v, hv, huv⟩ := connectsSets_iff.mp h
  exact connectsSets_iff.mpr ⟨u, hu, v, hv, hH huv⟩

/-- Monotonicity of `ConnectsSets` in the vertex sets. -/
theorem connectsSets_mono_set {V : Type*} {H : SimpleGraph V} {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : ConnectsSets H A₁ B₁) : ConnectsSets H A₂ B₂ := by
  obtain ⟨u, hu, v, hv, huv⟩ := connectsSets_iff.mp h
  exact connectsSets_iff.mpr ⟨u, hA hu, v, hB hv, huv⟩

/-- Pullback behavior of `ConnectsSets` along any map `f : V → W`. -/
@[simp]
theorem connectsSets_comap {V W : Type*} (H : SimpleGraph W) (f : V → W) (A B : Set V) :
    ConnectsSets (H.comap f) A B ↔ ConnectsSets H (f '' A) (f '' B) := by
  rw [connectsSets_iff, connectsSets_iff]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, huv⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ ↦ ⟨u, hu, v, hv, huv⟩⟩

/-- Pullback behavior of `ConnectsSets` on `(S, Sᶜ)` along a permutation. -/
theorem connectsSets_comap_compl {V : Type*} (H : SimpleGraph V) (π : Equiv.Perm V)
    (A : Set V) :
    ConnectsSets (H.comap π) A Aᶜ ↔ ConnectsSets H (π '' A) (π '' A)ᶜ := by
  rw [connectsSets_comap, π.image_compl]

/-- A union graph connects `A` and `B` iff some contributing graph connects `A` and `B`. -/
theorem connectsSets_unionGraph_iff {n m : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (A B : Set (Fin n)) :
    ConnectsSets (unionGraph G) A B ↔ ∃ i, ConnectsSets (G i) A B := by
  simp only [connectsSets_iff, unionGraph_adj]
  exact ⟨fun ⟨u, hu, v, hv, i, hi⟩ ↦ ⟨i, u, hu, v, hv, hi⟩,
    fun ⟨i, u, hu, v, hv, hi⟩ ↦ ⟨u, hu, v, hv, i, hi⟩⟩

/-- No connected component set connects to its complement. -/
theorem not_connectsSets_compl_of_isComponentSet {V : Type*} {H : SimpleGraph V} {U : Finset V}
    (hU : IsComponentSet H U) : ¬ ConnectsSets H (U : Set V) (U : Set V)ᶜ := by
  intro h
  obtain ⟨u, hu, v, hv, huv⟩ := connectsSets_iff.mp h
  exact hv ((isComponentSet_iff.mp hU).2.2 u hu v huv)

/-- A connected graph connects every nonempty proper vertex subset to its complement. -/
theorem connectsSets_compl_of_connected {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    {A : Set V} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) : ConnectsSets H A Aᶜ := by
  obtain ⟨u, hu⟩ := hA; obtain ⟨v, hv⟩ := hAc
  obtain ⟨p⟩ := hconn.preconnected u v; clear hconn
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b _ hab _ ih =>
    by_cases hb : b ∈ A
    · exact ih hb hv
    · exact connectsSets_iff.mpr ⟨a, hu, b, hb, hab⟩

/-- The graph obtained from `H` by replacing each connected component with a clique on its
vertex set. -/
def componentClique {V : Type*} (H : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ H.Reachable u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `componentClique`. -/
@[simp]
theorem componentClique_adj {V : Type*} (H : SimpleGraph V) (u v : V) :
    (componentClique H).Adj u v ↔ u ≠ v ∧ H.Reachable u v := (Iff.rfl)

/-- Every graph is a subgraph of its component clique graph. -/
theorem le_componentClique {V : Type*} (H : SimpleGraph V) : H ≤ componentClique H :=
  fun _ _ hadj ↦ ⟨H.ne_of_adj hadj, hadj.reachable⟩

private lemma walk_connectsSets_compl {V : Type*} {H : SimpleGraph V} {A : Set V} {u v : V}
    (p : H.Walk u v) (hu : u ∈ A) (hv : v ∈ Aᶜ) : ConnectsSets H A Aᶜ := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b _ hab _ ih =>
    by_cases hb : b ∈ A
    · exact ih hb hv
    · exact connectsSets_iff.mpr ⟨a, hu, b, hb, hab⟩

/-- Replacing components by cliques preserves whether `(A, Aᶜ)` is connected by an edge. -/
theorem connectsSets_componentClique_compl_iff {V : Type*} (H : SimpleGraph V) (A : Set V) :
    ConnectsSets (componentClique H) A Aᶜ ↔ ConnectsSets H A Aᶜ := by
  refine ⟨fun h ↦ ?_, connectsSets_mono (le_componentClique H)⟩
  obtain ⟨u, hu, v, hv, _, ⟨p⟩⟩ := connectsSets_iff.mp h
  exact walk_connectsSets_compl p hu hv

/-- Component clique replacement preserves the non-isolated vertex set. -/
theorem nonIsolatedVerts_componentClique {V : Type*} [Fintype V] (H : SimpleGraph V) :
    nonIsolatedVerts (componentClique H) = nonIsolatedVerts H := by
  ext v; simp only [mem_nonIsolatedVerts, vertDeg_pos_iff, componentClique_adj]
  constructor
  · rintro ⟨w, hne, ⟨p⟩⟩
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ u _ hvu _ => exact ⟨u, hvu⟩
  · rintro ⟨w, hvw⟩; exact ⟨w, H.ne_of_adj hvw, hvw.reachable⟩

/-- Component clique replacement preserves `nonIsolatedCount`. -/
theorem nonIsolatedCount_componentClique {V : Type*} [Fintype V] (H : SimpleGraph V) :
    nonIsolatedCount (componentClique H) = nonIsolatedCount H := by
  rw [nonIsolatedCount_def, nonIsolatedCount_def, nonIsolatedVerts_componentClique]

/-- A graph `F` is basic when every non-isolated vertex belongs to an isolated-edge component
or a path-of-length-2 (open-triangle) component. -/
def IsBasicGraph {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ v : V, (∀ w, ¬ F.Adj v w) ∨
    (∃ u, u ≠ v ∧ F.neighborSet v = {u} ∧ F.neighborSet u = {v}) ∨
    (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (v = a ∨ v = b ∨ v = c) ∧
      F.neighborSet a = {b} ∧ F.neighborSet c = {b} ∧ F.neighborSet b = {a, c})

/-- Definitional unfolding of `IsBasicGraph`. -/
theorem isBasicGraph_def {V : Type*} (F : SimpleGraph V) :
    IsBasicGraph F =
      (∀ v : V, (∀ w, ¬ F.Adj v w) ∨
        (∃ u, u ≠ v ∧ F.neighborSet v = {u} ∧ F.neighborSet u = {v}) ∨
        (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (v = a ∨ v = b ∨ v = c) ∧
          F.neighborSet a = {b} ∧ F.neighborSet c = {b} ∧ F.neighborSet b = {a, c})) := (rfl)

/-- Characterization of `IsBasicGraph`. -/
theorem isBasicGraph_iff {V : Type*} {F : SimpleGraph V} :
    IsBasicGraph F ↔
      ∀ v : V, (∀ w, ¬ F.Adj v w) ∨
        (∃ u, u ≠ v ∧ F.neighborSet v = {u} ∧ F.neighborSet u = {v}) ∨
        (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (v = a ∨ v = b ∨ v = c) ∧
          F.neighborSet a = {b} ∧ F.neighborSet c = {b} ∧ F.neighborSet b = {a, c}) := (Iff.rfl)

/-- `F` is a basic subgraph of `H` when `F ≤ H`, `F` is basic, and `F` and `H` have the same
non-isolated vertices. -/
def IsBasicSubgraph {V : Type*} (F H : SimpleGraph V) : Prop :=
  F ≤ H ∧ IsBasicGraph F ∧ ∀ v : V, (∃ w, F.Adj v w) ↔ (∃ w, H.Adj v w)

/-- Definitional unfolding of `IsBasicSubgraph`. -/
theorem isBasicSubgraph_def {V : Type*} (F H : SimpleGraph V) :
    IsBasicSubgraph F H =
      (F ≤ H ∧ IsBasicGraph F ∧ ∀ v : V, (∃ w, F.Adj v w) ↔ (∃ w, H.Adj v w)) := (rfl)

/-- Characterization of `IsBasicSubgraph`. -/
theorem isBasicSubgraph_iff {V : Type*} {F H : SimpleGraph V} :
    IsBasicSubgraph F H ↔
      F ≤ H ∧ IsBasicGraph F ∧ ∀ v : V, (∃ w, F.Adj v w) ↔ (∃ w, H.Adj v w) := (Iff.rfl)

/-- The canonical basic graph consisting of `k` disjoint edges and `l` disjoint 2-paths. -/
def canonBasicGraph (k l : ℕ) : SimpleGraph (Fin k × Fin 2 ⊕ Fin l × Fin 3) where
  Adj x y := match x, y with
    | Sum.inl (i₁, a₁), Sum.inl (i₂, a₂) => i₁ = i₂ ∧ a₁ ≠ a₂
    | Sum.inr (j₁, b₁), Sum.inr (j₂, b₂) =>
        j₁ = j₂ ∧ ((b₁ = 0 ∧ b₂ = 1) ∨ (b₁ = 1 ∧ b₂ = 0) ∨
          (b₁ = 1 ∧ b₂ = 2) ∨ (b₁ = 2 ∧ b₂ = 1))
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl _ => cases y with | inl _ => exact ⟨h.1.symm, h.2.symm⟩ | inr _ => exact h.elim
    | inr _ => cases y with
      | inl _ => exact h.elim
      | inr _ =>
        refine ⟨h.1.symm, ?_⟩
        rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl _ => exact h.2 rfl
    | inr _ =>
      rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact absurd (h1.symm.trans h2) (by decide)⟩

/-- Adjacency characterization for `canonBasicGraph`. -/
theorem canonBasicGraph_adj (k l : ℕ) (x y : Fin k × Fin 2 ⊕ Fin l × Fin 3) :
    (canonBasicGraph k l).Adj x y ↔ match x, y with
      | Sum.inl (i₁, a₁), Sum.inl (i₂, a₂) => i₁ = i₂ ∧ a₁ ≠ a₂
      | Sum.inr (j₁, b₁), Sum.inr (j₂, b₂) =>
          j₁ = j₂ ∧ ((b₁ = 0 ∧ b₂ = 1) ∨ (b₁ = 1 ∧ b₂ = 0) ∨
            (b₁ = 1 ∧ b₂ = 2) ∨ (b₁ = 2 ∧ b₂ = 1))
      | _, _ => False := (Iff.rfl)

/-- `F` admits a `(k, l)`-basic decomposition when it is the pushforward of `canonBasicGraph k l`
along an injective vertex embedding into `V`. -/
def IsBasicDecomposition {V : Type*} (F : SimpleGraph V) (k l : ℕ) : Prop :=
  ∃ e : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ↪ V, F = (canonBasicGraph k l).map e

/-- Definitional unfolding of `IsBasicDecomposition`. -/
theorem isBasicDecomposition_def {V : Type*} (F : SimpleGraph V) (k l : ℕ) :
    IsBasicDecomposition F k l =
      (∃ e : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ↪ V, F = (canonBasicGraph k l).map e) := (rfl)

/-- Characterization of `IsBasicDecomposition`. -/
theorem isBasicDecomposition_iff {V : Type*} {F : SimpleGraph V} {k l : ℕ} :
    IsBasicDecomposition F k l ↔
      ∃ e : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ↪ V, F = (canonBasicGraph k l).map e := (Iff.rfl)

private lemma canonBasicGraph_neighborSet_inl (k l : ℕ) (i : Fin k) (a : Fin 2) :
    (canonBasicGraph k l).neighborSet (Sum.inl (i, a)) = {Sum.inl (i, 1 - a)} := by
  ext y; simp only [SimpleGraph.mem_neighborSet, canonBasicGraph_adj, Set.mem_singleton_iff]
  cases y with
  | inl q =>
    rcases q with ⟨i', a'⟩
    constructor
    · rintro ⟨rfl, hne⟩; fin_cases a <;> fin_cases a' <;> simp_all
    · intro h; injection h with hq
      have hi := (congrArg Prod.fst hq).symm; have ha := (congrArg Prod.snd hq).symm
      subst hi ha; fin_cases a <;> simp
  | inr _ => simp

private lemma canonBasicGraph_neighborSet_inr_leaf (k l : ℕ) (j : Fin l) {b : Fin 3}
    (hb : b = 0 ∨ b = 2) :
    (canonBasicGraph k l).neighborSet (Sum.inr (j, b)) = {Sum.inr (j, 1)} := by
  ext y; simp only [SimpleGraph.mem_neighborSet, canonBasicGraph_adj, Set.mem_singleton_iff]
  cases y with
  | inl _ => simp
  | inr q =>
    rcases q with ⟨j', b'⟩
    constructor
    · rintro ⟨rfl, h⟩; rcases hb with rfl | rfl <;> fin_cases b' <;> simp_all
    · intro h; injection h with hq
      have hj := (congrArg Prod.fst hq).symm; have hb' := (congrArg Prod.snd hq).symm
      subst hj hb'; rcases hb with rfl | rfl <;> simp

private lemma canonBasicGraph_neighborSet_inr1 (k l : ℕ) (j : Fin l) :
    (canonBasicGraph k l).neighborSet (Sum.inr (j, (1 : Fin 3))) =
      {Sum.inr (j, 0), Sum.inr (j, 2)} := by
  ext y; simp only [SimpleGraph.mem_neighborSet, canonBasicGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases y with
  | inl _ => simp
  | inr q =>
    rcases q with ⟨j', b'⟩
    constructor
    · rintro ⟨rfl, h⟩; fin_cases b' <;> simp_all
    · rintro (h | h) <;> injection h with hq
      · have hj := (congrArg Prod.fst hq).symm; have hb := (congrArg Prod.snd hq).symm
        subst hj hb; simp
      · have hj := (congrArg Prod.fst hq).symm; have hb := (congrArg Prod.snd hq).symm
        subst hj hb; simp

/-- Every graph admitting a `(k, l)`-basic decomposition is a basic graph. -/
theorem isBasicGraph_of_isBasicDecomposition {V : Type*} {F : SimpleGraph V} {k l : ℕ}
    (hF : IsBasicDecomposition F k l) : IsBasicGraph F := by
  obtain ⟨e, rfl⟩ := isBasicDecomposition_iff.mp hF
  rw [isBasicGraph_iff]; intro v
  by_cases hv : ∃ x, e x = v
  · obtain ⟨x, rfl⟩ := hv
    cases x with
    | inl p =>
      rcases p with ⟨i, a⟩
      refine Or.inr (Or.inl ⟨e (Sum.inl (i, 1 - a)), e.injective.ne (fun h ↦ by
        injection h with hp; have ha := congrArg Prod.snd hp; fin_cases a <;> simp at ha),
        ?_, ?_⟩)
      · rw [SimpleGraph.neighborSet_map, canonBasicGraph_neighborSet_inl, Set.image_singleton]
      · rw [SimpleGraph.neighborSet_map, canonBasicGraph_neighborSet_inl, Set.image_singleton]
        have h1 : 1 - (1 - a) = a := by fin_cases a <;> rfl
        rw [h1]
    | inr q =>
      rcases q with ⟨j, b⟩
      refine Or.inr (Or.inr ⟨e (Sum.inr (j, 0)), e (Sum.inr (j, 1)), e (Sum.inr (j, 2)),
        e.injective.ne (fun h ↦ by injection h with hp; simp at hp),
        e.injective.ne (fun h ↦ by injection h with hp; simp at hp),
        e.injective.ne (fun h ↦ by injection h with hp; simp at hp),
        by fin_cases b <;> simp, ?_, ?_, ?_⟩)
      · rw [SimpleGraph.neighborSet_map, canonBasicGraph_neighborSet_inr_leaf _ _ _ (Or.inl rfl),
          Set.image_singleton]
      · rw [SimpleGraph.neighborSet_map, canonBasicGraph_neighborSet_inr_leaf _ _ _ (Or.inr rfl),
          Set.image_singleton]
      · rw [SimpleGraph.neighborSet_map, canonBasicGraph_neighborSet_inr1, Set.image_insert_eq,
          Set.image_singleton]
  · left; intro w hadj; rw [SimpleGraph.map_adj] at hadj
    obtain ⟨x, _, _, rfl, _⟩ := hadj; exact hv ⟨x, rfl⟩

/-- The non-isolated vertex count of a `(k, l)`-basic decomposition equals `2 * k + 3 * l`. -/
theorem nonIsolatedCount_of_isBasicDecomposition {V : Type*} [Fintype V] {F : SimpleGraph V}
    {k l : ℕ} (hF : IsBasicDecomposition F k l) : nonIsolatedCount F = 2 * k + 3 * l := by
  classical
  obtain ⟨e, rfl⟩ := isBasicDecomposition_iff.mp hF
  have himg : nonIsolatedVerts ((canonBasicGraph k l).map e) = Finset.univ.image e := by
    ext v; simp only [mem_nonIsolatedVerts, vertDeg_pos_iff, SimpleGraph.map_adj, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, x, y, _, rfl, _⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      cases x with
      | inl p =>
        rcases p with ⟨i, a⟩
        refine ⟨e (Sum.inl (i, 1 - a)), Sum.inl (i, a), Sum.inl (i, 1 - a), ?_, rfl, rfl⟩
        rw [canonBasicGraph_adj]; refine ⟨rfl, ?_⟩; fin_cases a <;> decide
      | inr q =>
        rcases q with ⟨j, b⟩
        fin_cases b
        · exact ⟨e (Sum.inr (j, 1)), _, _, by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
        · exact ⟨e (Sum.inr (j, 0)), _, _, by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
        · exact ⟨e (Sum.inr (j, 1)), _, _, by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
  rw [nonIsolatedCount_def, himg, Finset.card_image_of_injective _ e.injective, Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]; ring

private lemma mem_nonIsolatedVerts_iff_two_le_component_card {V : Type*} [Fintype V]
    (H : SimpleGraph V) (v : V) :
    v ∈ nonIsolatedVerts H ↔
      2 ≤ (Set.toFinite (H.connectedComponentMk v).supp).toFinset.card := by
  classical
  rw [mem_nonIsolatedVerts, vertDeg_pos_iff]
  constructor
  · rintro ⟨w, hvw⟩
    have hsub : ({v, w} : Finset V) ⊆ (Set.toFinite (H.connectedComponentMk v).supp).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq]
      rcases hx with rfl | rfl
      · exact SimpleGraph.Reachable.refl x
      · exact hvw.symm.reachable
    simpa [Finset.card_pair (H.ne_of_adj hvw)] using Finset.card_le_card hsub
  · intro h2
    have hv_mem : v ∈ (Set.toFinite (H.connectedComponentMk v).supp).toFinset := by
      rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hne : ((Set.toFinite (H.connectedComponentMk v).supp).toFinset.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv_mem]; omega
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq] at hw
    obtain ⟨p⟩ := hw.2.symm
    cases p with
    | nil => exact (hw.1 rfl).elim
    | @cons _ u _ hvu _ => exact ⟨u, hvu⟩

/-- Every finite graph `H` admits a basic subgraph of `componentClique H` with `k` disjoint
edges and `l` disjoint 2-paths covering all non-isolated vertices (`2 * k + 3 * l = |X(H)|`). -/
theorem exists_basicSubgraph_componentClique {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ k l : ℕ, 2 * k + 3 * l = nonIsolatedCount H ∧
      ∃ F : SimpleGraph V, IsBasicSubgraph F (componentClique H) ∧
        IsBasicDecomposition F k l := by
  classical
  let 𝒞 : Finset H.ConnectedComponent :=
    Finset.univ.filter fun C ↦ 2 ≤ (Set.toFinite C.supp).toFinset.card
  let kC (C : H.ConnectedComponent) : ℕ :=
    if (Set.toFinite C.supp).toFinset.card % 2 = 0 then (Set.toFinite C.supp).toFinset.card / 2
    else ((Set.toFinite C.supp).toFinset.card - 3) / 2
  let lC (C : H.ConnectedComponent) : ℕ := (Set.toFinite C.supp).toFinset.card % 2
  have hklC : ∀ C ∈ 𝒞, 2 * kC C + 3 * lC C = (Set.toFinite C.supp).toFinset.card := fun C hC ↦ by
    have h2 : 2 ≤ (Set.toFinite C.supp).toFinset.card := (Finset.mem_filter.mp hC).2
    dsimp only [kC, lC]; split_ifs <;> omega
  let k := ∑ C ∈ 𝒞, kC C
  let l := ∑ C ∈ 𝒞, lC C
  have hpart : nonIsolatedVerts H = 𝒞.biUnion fun C ↦ (Set.toFinite C.supp).toFinset := by
    ext v; simp only [𝒞, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
      mem_nonIsolatedVerts_iff_two_le_component_card]
    exact ⟨fun h ↦ ⟨H.connectedComponentMk v, h, rfl⟩, fun ⟨_, hC, hCv⟩ ↦ hCv ▸ hC⟩
  have hdisj : (𝒞 : Set H.ConnectedComponent).PairwiseDisjoint
      fun C ↦ (Set.toFinite C.supp).toFinset := fun C₁ _ C₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex
      ((Set.Finite.mem_toFinset _).mp hv₁) ((Set.Finite.mem_toFinset _).mp hv₂))
  have hsum_card : 2 * k + 3 * l = nonIsolatedCount H := by
    calc 2 * k + 3 * l = ∑ C ∈ 𝒞, (2 * kC C + 3 * lC C) := by
          simp only [k, l, Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ C ∈ 𝒞, (Set.toFinite C.supp).toFinset.card := Finset.sum_congr rfl hklC
      _ = nonIsolatedCount H := by rw [nonIsolatedCount_def, hpart, Finset.card_biUnion hdisj]
  let KDom := Σ C : 𝒞, Fin (kC C.1)
  let LDom := Σ C : 𝒞, Fin (lC C.1)
  have hk_card : Fintype.card KDom = k := by
    simp only [KDom, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach]
    exact Finset.sum_attach 𝒞 kC
  have hl_card : Fintype.card LDom = l := by
    simp only [LDom, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach]
    exact Finset.sum_attach 𝒞 lC
  let eK : Fin k ≃ KDom := Fintype.equivOfCardEq (by simp [hk_card])
  let eL : Fin l ≃ LDom := Fintype.equivOfCardEq (by simp [hl_card])
  let eC : ∀ C : 𝒞,
      (Fin (kC C.1) × Fin 2 ⊕ Fin (lC C.1) × Fin 3) ≃ (Set.toFinite C.1.supp).toFinset :=
    fun C ↦ Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      rw [mul_comm (kC C.1) 2, mul_comm (lC C.1) 3]; exact hklC C.1 C.2)
  let e1 : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ≃ (KDom × Fin 2 ⊕ LDom × Fin 3) :=
    (eK.prodCongr (Equiv.refl _)).sumCongr (eL.prodCongr (Equiv.refl _))
  let e2 : (KDom × Fin 2 ⊕ LDom × Fin 3) ≃
      (Σ C : 𝒞, Fin (kC C.1) × Fin 2 ⊕ Fin (lC C.1) × Fin 3) :=
    { toFun := Sum.elim (fun ⟨⟨C, i⟩, a⟩ ↦ ⟨C, Sum.inl (i, a)⟩)
        (fun ⟨⟨C, j⟩, b⟩ ↦ ⟨C, Sum.inr (j, b)⟩)
      invFun := fun ⟨C, x⟩ ↦ match x with
        | Sum.inl (i, a) => Sum.inl (⟨C, i⟩, a)
        | Sum.inr (j, b) => Sum.inr (⟨C, j⟩, b)
      left_inv := fun x ↦ by rcases x with ⟨⟨C, i⟩, a⟩ | ⟨⟨C, j⟩, b⟩ <;> rfl
      right_inv := fun ⟨C, x⟩ ↦ by rcases x with ⟨i, a⟩ | ⟨j, b⟩ <;> rfl }
  let e4 : (Σ C : 𝒞, (Set.toFinite C.1.supp).toFinset) ≃ nonIsolatedVerts H :=
    { toFun := fun ⟨C, v⟩ ↦ ⟨v.1, hpart ▸ Finset.mem_biUnion.mpr ⟨C.1, C.2, v.2⟩⟩
      invFun := fun v ↦
        ⟨⟨H.connectedComponentMk v.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (mem_nonIsolatedVerts_iff_two_le_component_card H v.1).mp v.2⟩⟩,
          ⟨v.1, (Set.Finite.mem_toFinset _).mpr rfl⟩⟩
      left_inv := fun ⟨C, v⟩ ↦ by
        have hCv : H.connectedComponentMk v.1 = C.1 := by
          have hv := v.2
          simp only [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
          exact hv
        have : ∀ (C' : 𝒞) (hC' : C' = C),
            (⟨C', ⟨v.1, (Set.Finite.mem_toFinset _).mpr (by
              simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]; subst hC'; exact hCv)⟩⟩ :
              Σ C : 𝒞, (Set.toFinite C.1.supp).toFinset) = ⟨C, v⟩ := by
          intro C' hC'; subst hC'; rfl
        exact this _ (Subtype.ext hCv)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ↪ V :=
    (e1.trans (e2.trans ((Equiv.sigmaCongrRight eC).trans e4))).toEmbedding.trans
      (Function.Embedding.subtype _)
  let F : SimpleGraph V := (canonBasicGraph k l).map e
  have hF_decomp : IsBasicDecomposition F k l := ⟨e, rfl⟩
  have hF_le : F ≤ componentClique H := fun u v huv ↦ by
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨x, y, hxy, rfl, rfl⟩ := huv
    refine ⟨e.injective.ne ((canonBasicGraph k l).ne_of_adj hxy), ?_⟩
    have hcomp : ((e1.trans e2) x).1 = ((e1.trans e2) y).1 := by
      cases x with
      | inl p => cases y with
        | inl q =>
          rcases p with ⟨i₁, _⟩; rcases q with ⟨i₂, _⟩
          rw [canonBasicGraph_adj] at hxy; have hi : i₁ = i₂ := hxy.1; subst hi; rfl
        | inr _ => simp [canonBasicGraph_adj] at hxy
      | inr p => cases y with
        | inl _ => simp [canonBasicGraph_adj] at hxy
        | inr q =>
          rcases p with ⟨j₁, _⟩; rcases q with ⟨j₂, _⟩
          rw [canonBasicGraph_adj] at hxy; have hj : j₁ = j₂ := hxy.1; subst hj; rfl
    have hx_mem : e x ∈ ((e1.trans e2) x).1.1.supp :=
      (Set.Finite.mem_toFinset _).mp (eC ((e1.trans e2) x).1 ((e1.trans e2) x).2).2
    have hy_mem : e y ∈ ((e1.trans e2) y).1.1.supp :=
      (Set.Finite.mem_toFinset _).mp (eC ((e1.trans e2) y).1 ((e1.trans e2) y).2).2
    rw [← hcomp] at hy_mem
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx_mem hy_mem
    exact SimpleGraph.ConnectedComponent.eq.mp (hx_mem.trans hy_mem.symm)
  have hF_vert : ∀ v : V, (∃ w, F.Adj v w) ↔ (∃ w, (componentClique H).Adj v w) := fun v ↦ by
    have hv1 : (∃ w, F.Adj v w) ↔ v ∈ nonIsolatedVerts F := by
      simp [mem_nonIsolatedVerts, vertDeg_pos_iff]
    have hv2 : (∃ w, (componentClique H).Adj v w) ↔ v ∈ nonIsolatedVerts H := by
      rw [← nonIsolatedVerts_componentClique H]; simp [mem_nonIsolatedVerts, vertDeg_pos_iff]
    rw [hv1, hv2]
    have he_range : Set.range e = (nonIsolatedVerts H : Set V) := by
      ext u; simp only [Set.mem_range, Finset.mem_coe, e, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ((e1.trans (e2.trans ((Equiv.sigmaCongrRight eC).trans e4))) x).2,
        fun hu ↦ ⟨(e1.trans (e2.trans ((Equiv.sigmaCongrRight eC).trans e4))).symm ⟨u, hu⟩,
          by simp⟩⟩
    have hF_nonIso : (nonIsolatedVerts F : Set V) = Set.range e := by
      ext u; simp only [Finset.mem_coe, mem_nonIsolatedVerts, vertDeg_pos_iff, Set.mem_range, F,
        SimpleGraph.map_adj]
      constructor
      · rintro ⟨w, x, y, _, rfl, _⟩; exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        cases x with
        | inl p =>
          rcases p with ⟨i, a⟩
          refine ⟨e (Sum.inl (i, 1 - a)), Sum.inl (i, a), Sum.inl (i, 1 - a), ?_, rfl, rfl⟩
          rw [canonBasicGraph_adj]; refine ⟨rfl, ?_⟩; fin_cases a <;> decide
        | inr q =>
          rcases q with ⟨j, b⟩
          fin_cases b
          · exact ⟨e (Sum.inr (j, 1)), _, _, by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
          · exact ⟨e (Sum.inr (j, 0)), _, _, by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
          · exact ⟨e (Sum.inr (j, 1)), _, _, by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
    rw [← Finset.mem_coe, hF_nonIso, he_range, Finset.mem_coe]
  exact ⟨k, l, hsum_card, F, ⟨hF_le, isBasicGraph_of_isBasicDecomposition hF_decomp, hF_vert⟩,
    hF_decomp⟩

/-- Every graph on `Fin x` with positive minimum degree contains a spanning basic subgraph inside
its component clique graph `componentClique H`. -/
theorem exists_basicSubgraph_of_minDeg_pos {x : ℕ} (H : SimpleGraph (Fin x))
    (hmin : 1 ≤ minDeg H) :
    ∃ k l : ℕ, 2 * k + 3 * l = x ∧
      ∃ F : SimpleGraph (Fin x), IsBasicSubgraph F (componentClique H) ∧
        IsBasicDecomposition F k l := by
  obtain ⟨k, l, hkl, F, hsub, hdecomp⟩ := exists_basicSubgraph_componentClique H
  have hcount : nonIsolatedCount H = x := by
    rw [nonIsolatedCount_def]
    have huniv : nonIsolatedVerts H = Finset.univ := by
      ext v; simp only [mem_nonIsolatedVerts, Finset.mem_univ, iff_true]
      exact lt_of_lt_of_le Nat.zero_lt_one (hmin.trans (minDeg_le_vertDeg H v))
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  exact ⟨k, l, hkl.trans hcount, F, hsub, hdecomp⟩

end ConnectingSetsAndBasicGraphs

/-! ### 2. Uniform Permutation Measure and Embedding Probabilities -/

section UniformPermAndEmbeddings

/-- The uniform probability measure on permutations of `Fin n`. -/
noncomputable def permUniformMeasure (n : ℕ) : @Measure (Equiv.Perm (Fin n)) ⊤ :=
  @Measure.uniformOfFinset (Equiv.Perm (Fin n)) ⊤ Finset.univ

/-- Definitional unfolding of `permUniformMeasure`. -/
theorem permUniformMeasure_def (n : ℕ) :
    permUniformMeasure n = @Measure.uniformOfFinset (Equiv.Perm (Fin n)) ⊤ Finset.univ := (rfl)

/-- Real-valued event probability under `permUniformMeasure n`. -/
theorem permUniformMeasure_real_apply (n : ℕ) (A : Set (Equiv.Perm (Fin n))) :
    (permUniformMeasure n).real A = (Nat.card A : ℝ) / (n.factorial : ℝ) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hm : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [permUniformMeasure_def, measureReal_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  congr 2; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]


/-- `permUniformMeasure n` is a probability measure on `Equiv.Perm (Fin n)` with `⊤` measurable
space. -/
theorem permUniformMeasure_isProb (n : ℕ) :
    @IsProbabilityMeasure (Equiv.Perm (Fin n)) ⊤ (permUniformMeasure n) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  refine ⟨?_⟩
  rw [permUniformMeasure_def, Measure.uniformOfFinset_apply, Finset.card_filter]
  simp only [Set.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (ENNReal.natCast_ne_top _)

private lemma card_perm_fiber_eq_factorial {m n : ℕ} (f g : Fin m ↪ Fin n) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      fun π ↦ f.trans π.symm.toEmbedding = g).card = (n - m).factorial := by
  classical
  let U : Finset (Fin n) := Finset.univ.image f
  let W : Finset (Fin n) := Finset.univ.image g
  have hU_card : U.card = m := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hW_card : W.card = m := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  have hUc_card : Fintype.card {x : Fin n // x ∉ U} = n - m := by
    simp [Fintype.card_subtype_compl, hU_card]
  have hWc_card : Fintype.card {y : Fin n // y ∉ W} = n - m := by
    simp [Fintype.card_subtype_compl, hW_card]
  let equivSymm :
      {π : Equiv.Perm (Fin n) // f.trans π.symm.toEmbedding = g} ≃
        {ψ : Equiv.Perm (Fin n) // f.trans ψ.toEmbedding = g} :=
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨π.symm, hπ⟩, invFun := fun ⟨ψ, hψ⟩ ↦ ⟨ψ.symm, by simp [hψ]⟩,
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.symm_symm π),
      right_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext (Equiv.symm_symm ψ) }
  let eU : {x : Fin n // x ∈ U} ≃ Fin m :=
    { toFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
      invFun := fun i ↦ ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2
      right_inv := fun i ↦ f.injective
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))).2 }
  let eW : {y : Fin n // y ∈ W} ≃ Fin m :=
    { toFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
      invFun := fun i ↦ ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2
      right_inv := fun i ↦ g.injective
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))).2 }
  let equivFiber :
      {ψ : Equiv.Perm (Fin n) // f.trans ψ.toEmbedding = g} ≃
        ({x : Fin n // x ∉ U} ≃ {y : Fin n // y ∉ W}) :=
    { toFun := fun ⟨ψ, hψ⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨ψ x, fun hy ↦ by
            simp only [W, Finset.mem_image, Finset.mem_univ, true_and] at hy
            obtain ⟨i, hi⟩ := hy
            have heq : f i = x := ψ.injective ((DFunLike.congr_fun hψ i).trans hi)
            exact hx (heq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨ψ.symm y, fun hx ↦ by
            simp only [U, Finset.mem_image, Finset.mem_univ, true_and] at hx
            obtain ⟨i, hi⟩ := hx
            have hi' : ψ (f i) = g i := DFunLike.congr_fun hψ i
            have heq : g i = y := by rw [← hi', hi, ψ.apply_symm_apply]
            exact hy (heq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply y) }
      invFun := fun e ↦
        let ψ : Equiv.Perm (Fin n) :=
          (Equiv.sumCompl (fun x ↦ x ∈ U)).symm.trans
            (((eU.trans eW.symm).sumCongr e).trans (Equiv.sumCompl (fun y ↦ y ∈ W)))
        ⟨ψ, by
          ext i
          have hfi : f i ∈ U := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have heUi : eU ⟨f i, hfi⟩ = i := eU.eq_symm_apply.mp (Subtype.ext rfl)
          simp [ψ, Equiv.sumCompl_apply_inl, hfi, heUi, eW]⟩
      left_inv := fun ⟨ψ, hψ⟩ ↦ by
        apply Subtype.ext; apply Equiv.ext; intro x
        dsimp only
        by_cases hx : x ∈ U
        · have hsc : (Equiv.sumCompl (fun x ↦ x ∈ U)).symm x = Sum.inl ⟨x, hx⟩ :=
            (Equiv.symm_apply_eq _).mpr rfl
          simp only [Equiv.trans_apply, hsc, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.sumCompl_apply_inl]
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
          have heUi : eU ⟨x, hx⟩ = i := eU.eq_symm_apply.mp (Subtype.ext hi.symm)
          rw [heUi]
          simpa [eW, hi] using (DFunLike.congr_fun hψ i).symm
        · have hsc : (Equiv.sumCompl (fun x ↦ x ∈ U)).symm x = Sum.inr ⟨x, hx⟩ :=
            (Equiv.symm_apply_eq _).mpr rfl
          simp only [Equiv.trans_apply, hsc, Equiv.sumCongr_apply, Sum.map_inr,
            Equiv.sumCompl_apply_inr]; rfl
      right_inv := fun e ↦ by
        apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        have hsc : (Equiv.sumCompl (fun x ↦ x ∈ U)).symm x = Sum.inr ⟨x, hx⟩ :=
          (Equiv.symm_apply_eq _).mpr rfl
        change (Equiv.sumCompl (fun y ↦ y ∈ W))
          (Sum.map (⇑(eU.trans eW.symm)) (⇑e) ((Equiv.sumCompl (fun x ↦ x ∈ U)).symm x)) =
          (e ⟨x, hx⟩).1
        rw [hsc, Sum.map_inr, Equiv.sumCompl_apply_inr] }
  have hc : Fintype.card {π : Equiv.Perm (Fin n) // f.trans π.symm.toEmbedding = g} =
      Fintype.card ({x : Fin n // x ∉ U} ≃ {y : Fin n // y ∉ W}) :=
    Fintype.card_congr (equivSymm.trans equivFiber)
  rw [Fintype.card_subtype] at hc; rw [hc]
  let eqCW : {y : Fin n // y ∉ W} ≃ {x : Fin n // x ∉ U} :=
    Fintype.equivOfCardEq (by rw [hWc_card, hUc_card])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eqCW), Fintype.card_perm, hUc_card]

/-- Under uniform random permutation `π`, the induced embedding `f.trans π.symm.toEmbedding` is
uniform over all embeddings `Fin m ↪ Fin n`. -/
theorem probReal_perm_comp_emb {m n : ℕ} (hm : m ≤ n) (f : Fin m ↪ Fin n)
    (P : (Fin m ↪ Fin n) → Prop) :
    (permUniformMeasure n).real {π : Equiv.Perm (Fin n) | P (f.trans π.symm.toEmbedding)} =
      (Nat.card {g : Fin m ↪ Fin n | P g} : ℝ) / (n.descFactorial m : ℝ) := by
  classical
  let A : Set (Equiv.Perm (Fin n)) :=
    {π : Equiv.Perm (Fin n) | P (f.trans π.symm.toEmbedding)}
  let B : Set (Fin m ↪ Fin n) := {g : Fin m ↪ Fin n | P g}
  rw [permUniformMeasure_real_apply]
  have hcardA : Nat.card A = ((Finset.univ : Finset (Fin m ↪ Fin n)).filter P).card *
      (n - m).factorial := by
    let S : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π ↦ P (f.trans π.symm.toEmbedding)
    have hcardS : Nat.card A = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    have hmaps : ∀ π ∈ S, f.trans π.symm.toEmbedding ∈
        (Finset.univ : Finset (Fin m ↪ Fin n)).filter P := fun π hπ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
    rw [hcardS, Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ g ∈ (Finset.univ : Finset (Fin m ↪ Fin n)).filter P,
        (S.filter fun π ↦ f.trans π.symm.toEmbedding = g).card = (n - m).factorial := by
      intro g hg
      have hPg : P g := (Finset.mem_filter.mp hg).2
      have hfilt : (S.filter fun π ↦ f.trans π.symm.toEmbedding = g) =
          Finset.univ.filter fun π ↦ f.trans π.symm.toEmbedding = g := by
        ext π; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hPg, h⟩⟩
      rw [hfilt]; exact card_perm_fiber_eq_factorial f g
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hcardB : Nat.card B = ((Finset.univ : Finset (Fin m ↪ Fin n)).filter P).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hfac : n.descFactorial m * (n - m).factorial = n.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    calc m.factorial * n.choose m * (n - m).factorial
        = n.choose m * m.factorial * (n - m).factorial := by ring
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hm
  rw [hcardA, hcardB, ← hfac, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Inversion symmetry of the uniform permutation measure on `Equiv.Perm (Fin n)`. -/
theorem probReal_perm_inv_eq (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) :
    (permUniformMeasure n).real {π : Equiv.Perm (Fin n) | P π} =
      (permUniformMeasure n).real {π : Equiv.Perm (Fin n) | P π.symm} := by
  classical
  rw [permUniformMeasure_real_apply, permUniformMeasure_real_apply]
  congr 1
  exact congrArg Nat.cast (Nat.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨π.symm, by simpa using hπ⟩
      invFun := fun ⟨π, hπ⟩ ↦ ⟨π.symm, hπ⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.symm_symm π)
      right_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.symm_symm π) })

end UniformPermAndEmbeddings

end Papers.arxiv_2602_02166

end
