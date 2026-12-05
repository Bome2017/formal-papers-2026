module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Bitonti, Emma Hogan, and Tommy Walker
Mackay, "Sharp bounds for covering with large cliques and independent sets", arXiv:2604.20962v1,
https://arxiv.org/abs/2604.20962v1. Original paper copyright (c) 2026 Veronica Bitonti, Emma
Hogan, and Tommy Walker Mackay, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Enabling Graphs, Extremal Covering Orders, and Multicolor Edge-Labelings

This module defines the two-color and multicolor clique/independent-set covering predicates and
extremal functions studied in Veronica Bitonti, Emma Hogan, and Tommy Walker Mackay,
*Sharp bounds for covering with large cliques and independent sets* (`arXiv:2604.20962v1`),
together with basic structural properties, monotonicity, boundary values, trivial bounds, and the
asymptotic multicolor conjecture.

## Main declarations

* `Papers.arxiv_2604_20962.IsBiEnabling`: Predicate that a simple graph on a nonempty vertex type
  covers every vertex with both a clique of size $k_1$ and an independent set of size $k_2$.
* `Papers.arxiv_2604_20962.IsEnabling`: Symmetric specialization `IsBiEnabling G k k`
  ($k$-enabling graphs).
* `Papers.arxiv_2604_20962.exists_fin_isBiEnabling_of_le`: Vertex-blowup extension of a
  $(k_1, k_2)$-enabling graph from `Fin m` ($m > 0$) to `Fin n` ($n \ge m$).
* `Papers.arxiv_2604_20962.maxEnablingSize`: Extremal function $k(n)$ giving the maximum $k$ for
  which an $n$-vertex $k$-enabling graph exists, with attainment and monotonicity
  `maxEnablingSize_mono`.
* `Papers.arxiv_2604_20962.biEnablingOrder`: Extremal function $n(k_1, k_2)$ giving the minimum
  order $n$ of a $(k_1, k_2)$-enabling graph, with attainment, positivity, symmetry
  `biEnablingOrder_comm`, monotonicity `biEnablingOrder_mono`, and boundary values
  `biEnablingOrder_one_left` and `biEnablingOrder_one_right`.
* `Papers.arxiv_2604_20962.TopEdgeLabeling.IsMulticolorEnabling`: Predicate that an edge-labeling
  of a complete graph on a nonempty vertex type covers every vertex with a monochromatic
  $k$-clique of every color.
* `Papers.arxiv_2604_20962.multicolorEnablingOrder`: Extremal function $n_r(k)$ giving the minimum
  order $n$ of an $r$-edge-colored complete graph that is multicolor $k$-enabling, with attainment,
  two-color specialization `multicolorEnablingOrder_two`, and lower bound
  `trivial_multicolorEnablingOrder_lower_bound`.
* `Papers.arxiv_2604_20962.MulticolorEnablingConjectureFor`,
  `Papers.arxiv_2604_20962.MulticolorEnablingConjecture`: Asymptotic tightness conjecture
  $n_r(k) = 2r(k - 1)$ for sufficiently large $k$ relative to $r \ge 2$.

## Source correspondence

* Section 1 (`\label{sec:introduction}`, `main.tex` lines 111–122): $k$-enabling and
  $(k_1, k_2)$-enabling graphs (`Papers.arxiv_2604_20962.IsEnabling`,
  `Papers.arxiv_2604_20962.IsBiEnabling`), extremal functions $k(n)$
  (`Papers.arxiv_2604_20962.maxEnablingSize`) and $n(k_1, k_2)$
  (`Papers.arxiv_2604_20962.biEnablingOrder`), monotonicity
  (`Papers.arxiv_2604_20962.maxEnablingSize_mono`, `Papers.arxiv_2604_20962.biEnablingOrder_mono`),
  and boundary identities $n(1, k_2) = k_2$ and $n(k_1, 1) = k_1$
  (`Papers.arxiv_2604_20962.biEnablingOrder_one_left`,
  `Papers.arxiv_2604_20962.biEnablingOrder_one_right`).
* Section 1 (`\label{sec:introduction}`, `main.tex` lines 131–140): $r$-colored $k$-enabling
  complete graphs (`Papers.arxiv_2604_20962.TopEdgeLabeling.IsMulticolorEnabling`), extremal
  function $n_r(k)$ (`Papers.arxiv_2604_20962.multicolorEnablingOrder`), two-color reduction
  (`Papers.arxiv_2604_20962.toTopEdgeLabeling_isMulticolorEnabling_iff_isEnabling`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_two`), and trivial lower bound
  $n_r(k) \ge r(k - 1) + 1$ (`Papers.arxiv_2604_20962.trivial_multicolorEnablingOrder_lower_bound`).
* Conjecture 1.4 (`\label{conj:main}`, `main.tex` lines 141–145 and 506):
  `Papers.arxiv_2604_20962.MulticolorEnablingConjectureFor` and
  `Papers.arxiv_2604_20962.MulticolorEnablingConjecture`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_20962

/-! ### Two-color and single-graph enabling predicates -/

section IsBiEnabling

/-- A simple graph $G$ on a nonempty vertex type $V$ is $(k_1, k_2)$-enabling if every vertex of
$G$ belongs to both a clique of size $k_1$ and an independent set of size $k_2$. -/
def IsBiEnabling {V : Type*} (G : SimpleGraph V) (k₁ k₂ : ℕ) : Prop :=
  Nonempty V ∧
    ∀ v : V, (∃ C : Finset V, v ∈ C ∧ G.IsNClique k₁ C) ∧
      (∃ I : Finset V, v ∈ I ∧ G.IsNIndepSet k₂ I)

/-- Definitional unfolding of `Papers.arxiv_2604_20962.IsBiEnabling`. -/
theorem isBiEnabling_def {V : Type*} (G : SimpleGraph V) (k₁ k₂ : ℕ) :
    IsBiEnabling G k₁ k₂ =
      (Nonempty V ∧
        ∀ v : V, (∃ C : Finset V, v ∈ C ∧ G.IsNClique k₁ C) ∧
          (∃ I : Finset V, v ∈ I ∧ G.IsNIndepSet k₂ I)) := by
  rfl

@[grind =]
theorem isBiEnabling_iff {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} :
    IsBiEnabling G k₁ k₂ ↔
      Nonempty V ∧
        ∀ v : V, (∃ C : Finset V, v ∈ C ∧ G.IsNClique k₁ C) ∧
          (∃ I : Finset V, v ∈ I ∧ G.IsNIndepSet k₂ I) := by
  rfl

/-- Characterization of `Papers.arxiv_2604_20962.IsBiEnabling` on a nonempty vertex type. -/
theorem isBiEnabling_iff_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V} {k₁ k₂ : ℕ} :
    IsBiEnabling G k₁ k₂ ↔
      ∀ v : V, (∃ C : Finset V, v ∈ C ∧ G.IsNClique k₁ C) ∧
        (∃ I : Finset V, v ∈ I ∧ G.IsNIndepSet k₂ I) := by
  simp [isBiEnabling_iff, ‹Nonempty V›]

/-- A $(k_1, k_2)$-enabling graph has a nonempty vertex type. -/
theorem IsBiEnabling.nonempty {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsBiEnabling G k₁ k₂) : Nonempty V :=
  h.1

/-- Every vertex in a $(k_1, k_2)$-enabling graph lies in a clique of size $k_1$. -/
theorem IsBiEnabling.exists_isNClique {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsBiEnabling G k₁ k₂) (v : V) :
    ∃ C : Finset V, v ∈ C ∧ G.IsNClique k₁ C :=
  (h.2 v).1

/-- Every vertex in a $(k_1, k_2)$-enabling graph lies in an independent set of size $k_2$. -/
theorem IsBiEnabling.exists_isNIndepSet {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsBiEnabling G k₁ k₂) (v : V) :
    ∃ I : Finset V, v ∈ I ∧ G.IsNIndepSet k₂ I :=
  (h.2 v).2

/-- In any $(k_1, k_2)$-enabling graph, the clique size parameter satisfies $1 \le k_1$. -/
theorem IsBiEnabling.one_le_left {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsBiEnabling G k₁ k₂) : 1 ≤ k₁ := by
  obtain ⟨v⟩ := h.nonempty
  obtain ⟨C, hv, hC⟩ := h.exists_isNClique v
  rw [← hC.card_eq]
  exact Finset.one_le_card.mpr ⟨v, hv⟩

/-- In any $(k_1, k_2)$-enabling graph, the independent-set size parameter satisfies $1 \le k_2$. -/
theorem IsBiEnabling.one_le_right {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsBiEnabling G k₁ k₂) : 1 ≤ k₂ := by
  obtain ⟨v⟩ := h.nonempty
  obtain ⟨I, hv, hI⟩ := h.exists_isNIndepSet v
  rw [← hI.card_eq]
  exact Finset.one_le_card.mpr ⟨v, hv⟩

/-- On a finite vertex type, a $(k_1, k_2)$-enabling graph has at least $k_1$ vertices. -/
theorem IsBiEnabling.le_card_left {V : Type*} [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsBiEnabling G k₁ k₂) : k₁ ≤ Fintype.card V := by
  obtain ⟨v⟩ := h.nonempty
  obtain ⟨C, -, hC⟩ := h.exists_isNClique v
  exact hC.card_eq ▸ C.card_le_univ

/-- On a finite vertex type, a $(k_1, k_2)$-enabling graph has at least $k_2$ vertices. -/
theorem IsBiEnabling.le_card_right {V : Type*} [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsBiEnabling G k₁ k₂) : k₂ ≤ Fintype.card V := by
  obtain ⟨v⟩ := h.nonempty
  obtain ⟨I, -, hI⟩ := h.exists_isNIndepSet v
  exact hI.card_eq ▸ I.card_le_univ

/-- Graph complementation swaps the clique and independent-set parameters in `IsBiEnabling`. -/
@[simp, grind =]
theorem isBiEnabling_compl {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} :
    IsBiEnabling Gᶜ k₁ k₂ ↔ IsBiEnabling G k₂ k₁ := by
  simp only [isBiEnabling_def, isNClique_compl, isNIndepSet_compl]
  exact and_congr_right' (forall_congr' fun _ ↦ and_comm)

private lemma iso_exists_isNClique {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {v : V} {C : Finset V} (hv : v ∈ C) (hC : G.IsNClique k C) :
    ∃ C' : Finset W, e v ∈ C' ∧ H.IsNClique k C' := by
  refine ⟨C.map e.toEquiv.toEmbedding, Finset.mem_map_of_mem _ hv, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact e.map_adj_iff.mpr (hC.isClique ha hb fun hab ↦ hxy (congrArg e hab))
  · simpa using hC.card_eq

private lemma iso_isBiEnabling_imp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k₁ k₂ : ℕ} (h : IsBiEnabling G k₁ k₂) :
    IsBiEnabling H k₁ k₂ := by
  refine ⟨h.nonempty.map e, fun w ↦ ?_⟩
  obtain ⟨C, hvC, hC⟩ := h.exists_isNClique (e.symm w)
  obtain ⟨I, hvI, hI⟩ := h.exists_isNIndepSet (e.symm w)
  let eCompl : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by simp [compl_adj, e.map_adj_iff] }
  obtain ⟨C', hwC', hC'⟩ := iso_exists_isNClique e hvC hC
  obtain ⟨I', hwI', hI'⟩ := iso_exists_isNClique eCompl hvI (G.isNClique_compl.mpr hI)
  rw [e.apply_symm_apply] at hwC'
  have hwI'' : w ∈ I' := by simpa [eCompl] using hwI'
  exact ⟨⟨C', hwC', hC'⟩, ⟨I', hwI'', H.isNClique_compl.mp hI'⟩⟩

/-- Graph isomorphisms preserve `Papers.arxiv_2604_20962.IsBiEnabling`. -/
theorem Iso.isBiEnabling_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k₁ k₂ : ℕ} :
    IsBiEnabling G k₁ k₂ ↔ IsBiEnabling H k₁ k₂ :=
  ⟨iso_isBiEnabling_imp e, iso_isBiEnabling_imp e.symm⟩

private lemma exists_subset_mem_isNClique {V : Type*} {G : SimpleGraph V} {k k' : ℕ} {v : V}
    {C : Finset V} (hv : v ∈ C) (hC : G.IsNClique k C) (hk' : 1 ≤ k') (hle : k' ≤ k) :
    ∃ C' : Finset V, v ∈ C' ∧ G.IsNClique k' C' := by
  classical
  have hcard : k' - 1 ≤ (C.erase v).card := by
    rw [Finset.card_erase_of_mem hv, hC.card_eq]
    omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hcard
  have hvS : v ∉ S := fun hmem ↦ Finset.notMem_erase v C (hS hmem)
  have hsub : ((insert v S : Finset V) : Set V) ⊆ C :=
    Finset.coe_subset.mpr (Finset.insert_subset_iff.mpr ⟨hv, hS.trans (Finset.erase_subset v C)⟩)
  refine ⟨insert v S, Finset.mem_insert_self v S, hC.isClique.subset hsub, ?_⟩
  rw [Finset.card_insert_of_notMem hvS, hScard]
  omega

/-- Downward monotonicity of `IsBiEnabling` in both size parameters down to $1$. -/
theorem IsBiEnabling.anti {V : Type*} {G : SimpleGraph V} {k₁ k₂ k₁' k₂' : ℕ}
    (h : IsBiEnabling G k₁ k₂) (hk₁ : 1 ≤ k₁') (hle₁ : k₁' ≤ k₁)
    (hk₂ : 1 ≤ k₂') (hle₂ : k₂' ≤ k₂) :
    IsBiEnabling G k₁' k₂' := by
  refine ⟨h.nonempty, fun v ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨C, hvC, hC⟩ := h.exists_isNClique v
    exact exists_subset_mem_isNClique hvC hC hk₁ hle₁
  · obtain ⟨I, hvI, hI⟩ := h.exists_isNIndepSet v
    obtain ⟨I', hvI', hI'⟩ := exists_subset_mem_isNClique (G := Gᶜ) hvI
      (G.isNClique_compl.mpr hI) hk₂ hle₂
    exact ⟨I', hvI', G.isNClique_compl.mp hI'⟩

private lemma lift_fin_isNClique {m n k : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {G : SimpleGraph (Fin m)} (x : Fin n) {C : Finset (Fin m)}
    (hxC : (if h : x.val < m then ⟨x.val, h⟩ else ⟨0, hm⟩) ∈ C)
    (hC : G.IsNClique k C) :
    let π : Fin n → Fin m := fun y ↦ if h : y.val < m then ⟨y.val, h⟩ else ⟨0, hm⟩
    ∃ C' : Finset (Fin n), x ∈ C' ∧ (G.comap π).IsNClique k C' := by
  intro π
  have hπ_cast : ∀ u : Fin m, π (Fin.castLEEmb hmn u) = u := fun u ↦ by
    simp [π, u.isLt]
  let S : Finset (Fin n) := (C.erase (π x)).map (Fin.castLEEmb hmn)
  have hxS : x ∉ S := by
    intro hx
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact (Finset.mem_erase.mp hu).1 (hπ_cast u).symm
  refine ⟨insert x S, Finset.mem_insert_self x S, ?_, ?_⟩
  · intro a ha b hb hab
    have hmem : ∀ z ∈ insert x S, π z ∈ C := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact hxC
      · rcases Finset.mem_map.mp hzS with ⟨u, hu, rfl⟩
        rw [hπ_cast]
        exact Finset.erase_subset _ _ hu
    have hinj : ∀ z₁ ∈ insert x S, ∀ z₂ ∈ insert x S, π z₁ = π z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      rcases Finset.mem_insert.mp hz₁ with rfl | hz₁S <;>
        rcases Finset.mem_insert.mp hz₂ with rfl | hz₂S
      · rfl
      · rcases Finset.mem_map.mp hz₂S with ⟨u, hu, rfl⟩
        rw [hπ_cast] at heq
        exact False.elim ((Finset.mem_erase.mp hu).1 heq.symm)
      · rcases Finset.mem_map.mp hz₁S with ⟨u, hu, rfl⟩
        rw [hπ_cast] at heq
        exact False.elim ((Finset.mem_erase.mp hu).1 heq)
      · rcases Finset.mem_map.mp hz₁S with ⟨u₁, -, rfl⟩
        rcases Finset.mem_map.mp hz₂S with ⟨u₂, -, rfl⟩
        rw [hπ_cast, hπ_cast] at heq
        exact congrArg (Fin.castLEEmb hmn) heq
    exact hC.isClique (hmem a ha) (hmem b hb) fun hπeq ↦ hab (hinj a ha b hb hπeq)
  · have hpos : 1 ≤ k := by
      rw [← hC.card_eq]
      exact Finset.one_le_card.mpr ⟨π x, hxC⟩
    rw [Finset.card_insert_of_notMem hxS, Finset.card_map, Finset.card_erase_of_mem hxC,
      hC.card_eq]
    omega

/-- Any $(k_1, k_2)$-enabling graph on $m > 0$ vertices extends by vertex blowup to a
$(k_1, k_2)$-enabling graph on $n \ge m$ vertices. -/
theorem exists_fin_isBiEnabling_of_le {m n k₁ k₂ : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {G : SimpleGraph (Fin m)} (hG : IsBiEnabling G k₁ k₂) :
    ∃ G' : SimpleGraph (Fin n), IsBiEnabling G' k₁ k₂ := by
  let π : Fin n → Fin m := fun x ↦ if h : x.val < m then ⟨x.val, h⟩ else ⟨0, hm⟩
  refine ⟨G.comap π, Fin.pos_iff_nonempty.mp (hm.trans_le hmn), fun x ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨C, hxC, hC⟩ := hG.exists_isNClique (π x)
    exact lift_fin_isNClique hm hmn x hxC hC
  · obtain ⟨I, hxI, hI⟩ := hG.exists_isNIndepSet (π x)
    obtain ⟨I', hxI', hI'⟩ := lift_fin_isNClique (G := Gᶜ) hm hmn x hxI (G.isNClique_compl.mpr hI)
    exact ⟨I', hxI', fun a ha b hb hab ↦ (hI'.isClique ha hb hab).2, hI'.card_eq⟩

/-- A simple graph $G$ on a nonempty vertex type $V$ is $k$-enabling if every vertex of $G$ lies
in both a clique of size $k$ and an independent set of size $k$. -/
def IsEnabling {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsBiEnabling G k k

/-- Definitional unfolding of `Papers.arxiv_2604_20962.IsEnabling`. -/
theorem isEnabling_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsEnabling G k = IsBiEnabling G k k := by
  rfl

@[grind =]
theorem isEnabling_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsEnabling G k ↔ IsBiEnabling G k k := by
  rfl

/-- Characterization of `Papers.arxiv_2604_20962.IsEnabling` on a nonempty vertex type. -/
theorem isEnabling_iff_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    IsEnabling G k ↔
      ∀ v : V, (∃ C : Finset V, v ∈ C ∧ G.IsNClique k C) ∧
        (∃ I : Finset V, v ∈ I ∧ G.IsNIndepSet k I) := by
  exact isBiEnabling_iff_of_nonempty

/-- Graph complementation preserves `Papers.arxiv_2604_20962.IsEnabling`. -/
@[simp, grind =]
theorem isEnabling_compl {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsEnabling Gᶜ k ↔ IsEnabling G k := by
  exact isBiEnabling_compl

/-- Graph isomorphisms preserve `Papers.arxiv_2604_20962.IsEnabling`. -/
theorem Iso.isEnabling_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} :
    IsEnabling G k ↔ IsEnabling H k := by
  exact Iso.isBiEnabling_iff e

/-- Downward monotonicity of `Papers.arxiv_2604_20962.IsEnabling` down to $1$. -/
theorem IsEnabling.anti {V : Type*} {G : SimpleGraph V} {k k' : ℕ}
    (h : IsEnabling G k) (hk' : 1 ≤ k') (hle : k' ≤ k) :
    IsEnabling G k' := by
  exact IsBiEnabling.anti h hk' hle hk' hle

/-- Every graph on a nonempty vertex type is $1$-enabling. -/
theorem isEnabling_one {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    IsEnabling G 1 := by
  refine ⟨‹Nonempty V›, fun v ↦ ⟨⟨{v}, Finset.mem_singleton_self v, by simp⟩,
    ⟨{v}, Finset.mem_singleton_self v, ?_⟩⟩⟩
  rw [← isNClique_compl]
  simp

end IsBiEnabling

/-! ### Extremal functions `maxEnablingSize` and `biEnablingOrder` -/

section ExtremalTwoColor

/-- The maximum integer $k$ for which there exists a $k$-enabling graph on $n$ vertices
($k(n)$ in Bitonti, Hogan, and Mackay, `arXiv:2604.20962v1`). -/
noncomputable def maxEnablingSize (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), IsEnabling G k}

/-- Definitional unfolding of `Papers.arxiv_2604_20962.maxEnablingSize`. -/
theorem maxEnablingSize_def (n : ℕ) :
    maxEnablingSize n = sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), IsEnabling G k} := by
  rfl

private lemma bddAbove_enablingSet (n : ℕ) :
    BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin n), IsEnabling G k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨G, hG⟩
  simpa using hG.le_card_left

/-- For every $n > 0$, there exists an $n$-vertex graph achieving `maxEnablingSize n`. -/
theorem exists_isEnabling_maxEnablingSize {n : ℕ} (hn : 0 < n) :
    ∃ G : SimpleGraph (Fin n), IsEnabling G (maxEnablingSize n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hne : {k : ℕ | ∃ G : SimpleGraph (Fin n), IsEnabling G k}.Nonempty :=
    ⟨1, ⟨⊥, isEnabling_one ⊥⟩⟩
  exact Nat.sSup_mem hne (bddAbove_enablingSet n)

/-- Any finite $k$-enabling graph on $V$ satisfies $k \le \mathrm{maxEnablingSize}(|V|)$. -/
theorem IsEnabling.le_maxEnablingSize {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsEnabling G k) :
    k ≤ maxEnablingSize (Fintype.card V) := by
  let e := Fintype.equivFin V
  have iso : G ≃g G.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by simp }
  exact le_csSup (bddAbove_enablingSet (Fintype.card V))
    ⟨G.comap e.symm, (Iso.isEnabling_iff iso).mp hG⟩

/-- For $n > 0$ and $k \ge 1$, $k \le \mathrm{maxEnablingSize}(n)$ if and only if an $n$-vertex
$k$-enabling graph exists. -/
theorem le_maxEnablingSize_iff {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    k ≤ maxEnablingSize n ↔ ∃ G : SimpleGraph (Fin n), IsEnabling G k := by
  refine ⟨fun hle ↦ ?_, fun ⟨G, hG⟩ ↦ ?_⟩
  · obtain ⟨G, hG⟩ := exists_isEnabling_maxEnablingSize hn
    exact ⟨G, hG.anti hk hle⟩
  · simpa using hG.le_maxEnablingSize

/-- For $n > 0$, $\mathrm{maxEnablingSize}(n) \le k$ if and only if no $n$-vertex graph is
$(k + 1)$-enabling. -/
theorem maxEnablingSize_le_iff {n k : ℕ} (hn : 0 < n) :
    maxEnablingSize n ≤ k ↔ ∀ G : SimpleGraph (Fin n), ¬ IsEnabling G (k + 1) := by
  rw [← not_iff_not]
  push Not
  simpa only [Nat.lt_iff_add_one_le] using le_maxEnablingSize_iff hn (Nat.le_add_left 1 k)

/-- The maximum enabling parameter `maxEnablingSize` is non-decreasing on positive graph orders. -/
theorem maxEnablingSize_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    maxEnablingSize m ≤ maxEnablingSize n := by
  obtain ⟨G, hG⟩ := exists_isEnabling_maxEnablingSize hm
  obtain ⟨G', hG'⟩ := exists_fin_isBiEnabling_of_le hm hmn hG
  exact (le_maxEnablingSize_iff (hm.trans_le hmn) hG.one_le_left).mpr ⟨G', hG'⟩

/-- The minimum number of vertices $n$ for which there exists a $(k_1, k_2)$-enabling graph on
$n$ vertices ($n(k_1, k_2)$ in Bitonti, Hogan, and Mackay, `arXiv:2604.20962v1`). -/
noncomputable def biEnablingOrder (k₁ k₂ : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), IsBiEnabling G k₁ k₂}

/-- Definitional unfolding of `Papers.arxiv_2604_20962.biEnablingOrder`. -/
theorem biEnablingOrder_def (k₁ k₂ : ℕ) :
    biEnablingOrder k₁ k₂ = sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), IsBiEnabling G k₁ k₂} := by
  rfl

/-- For all $k_1, k_2 \ge 1$, the disjoint union of $k_2$ cliques of size $k_1$ yields a
$(k_1, k_2)$-enabling graph on $k_1 k_2$ vertices. -/
theorem exists_fin_isBiEnabling {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    ∃ G : SimpleGraph (Fin (k₁ * k₂)), IsBiEnabling G k₁ k₂ := by
  let H : SimpleGraph (Fin k₁ × Fin k₂) :=
    { Adj := fun p q ↦ p.2 = q.2 ∧ p.1 ≠ q.1
      symm := ⟨fun _ _ ⟨h₂, h₁⟩ ↦ ⟨h₂.symm, h₁.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  have hH : IsBiEnabling H k₁ k₂ := by
    refine ⟨⟨(⟨0, hk₁⟩, ⟨0, hk₂⟩)⟩, fun ⟨a, b⟩ ↦ ⟨?_, ?_⟩⟩
    · let embC : Fin k₁ ↪ Fin k₁ × Fin k₂ :=
        ⟨fun i ↦ (i, b), fun _ _ h ↦ congrArg Prod.fst h⟩
      refine ⟨Finset.univ.map embC, Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_, by simp⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, -, rfl⟩
      exact ⟨rfl, fun hij ↦ hxy (congrArg embC hij)⟩
    · let embI : Fin k₂ ↪ Fin k₁ × Fin k₂ :=
        ⟨fun j ↦ (a, j), fun _ _ h ↦ congrArg Prod.snd h⟩
      refine ⟨Finset.univ.map embI, Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩, ?_, by simp⟩
      intro x hx y hy _ hadj
      rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, -, rfl⟩
      exact hadj.2 rfl
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) :=
    (Fintype.equivFin (Fin k₁ × Fin k₂)).trans
      (finCongr (by simp [Fintype.card_prod]))
  have iso : H ≃g H.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by simp }
  exact ⟨H.comap e.symm, (Iso.isBiEnabling_iff iso).mp hH⟩

/-- For all $k_1, k_2 \ge 1$, there exists a $(k_1, k_2)$-enabling graph on
`biEnablingOrder k₁ k₂` vertices. -/
theorem exists_isBiEnabling_biEnablingOrder {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    ∃ G : SimpleGraph (Fin (biEnablingOrder k₁ k₂)), IsBiEnabling G k₁ k₂ := by
  have hne : {n : ℕ | ∃ G : SimpleGraph (Fin n), IsBiEnabling G k₁ k₂}.Nonempty :=
    ⟨k₁ * k₂, exists_fin_isBiEnabling hk₁ hk₂⟩
  exact Nat.sInf_mem hne

/-- For all $k_1, k_2 \ge 1$, the minimum enabling order `biEnablingOrder k₁ k₂` is positive. -/
theorem biEnablingOrder_pos {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    0 < biEnablingOrder k₁ k₂ := by
  obtain ⟨G, hG⟩ := exists_isBiEnabling_biEnablingOrder hk₁ hk₂
  exact Fin.pos_iff_nonempty.mpr hG.nonempty

/-- Every finite $(k_1, k_2)$-enabling graph has at least `biEnablingOrder k₁ k₂` vertices. -/
theorem IsBiEnabling.biEnablingOrder_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k₁ k₂ : ℕ} (hG : IsBiEnabling G k₁ k₂) :
    biEnablingOrder k₁ k₂ ≤ Fintype.card V := by
  let e := Fintype.equivFin V
  have iso : G ≃g G.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by simp }
  exact Nat.sInf_le ⟨G.comap e.symm, (Iso.isBiEnabling_iff iso).mp hG⟩

/-- For $k_1, k_2 \ge 1$, $\mathrm{biEnablingOrder}(k_1, k_2) \le n$ if and only if an $n$-vertex
$(k_1, k_2)$-enabling graph exists. -/
theorem biEnablingOrder_le_iff {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    biEnablingOrder k₁ k₂ ≤ n ↔ ∃ G : SimpleGraph (Fin n), IsBiEnabling G k₁ k₂ := by
  refine ⟨fun hle ↦ ?_, fun ⟨G, hG⟩ ↦ Nat.sInf_le ⟨G, hG⟩⟩
  obtain ⟨G, hG⟩ := exists_isBiEnabling_biEnablingOrder hk₁ hk₂
  exact exists_fin_isBiEnabling_of_le (biEnablingOrder_pos hk₁ hk₂) hle hG

/-- Symmetry of `Papers.arxiv_2604_20962.biEnablingOrder` via graph complementation. -/
theorem biEnablingOrder_comm (k₁ k₂ : ℕ) :
    biEnablingOrder k₁ k₂ = biEnablingOrder k₂ k₁ := by
  rw [biEnablingOrder_def, biEnablingOrder_def]
  congr 1
  ext n
  exact ⟨fun ⟨G, hG⟩ ↦ ⟨Gᶜ, isBiEnabling_compl.mpr hG⟩,
    fun ⟨G, hG⟩ ↦ ⟨Gᶜ, isBiEnabling_compl.mpr hG⟩⟩

/-- Monotonicity of `biEnablingOrder` in both parameters for $k_1, k_2 \ge 1$. -/
theorem biEnablingOrder_mono {k₁ k₂ k₁' k₂' : ℕ} (hk₁ : 1 ≤ k₁) (hle₁ : k₁ ≤ k₁')
    (hk₂ : 1 ≤ k₂) (hle₂ : k₂ ≤ k₂') :
    biEnablingOrder k₁ k₂ ≤ biEnablingOrder k₁' k₂' := by
  obtain ⟨G, hG⟩ := exists_isBiEnabling_biEnablingOrder (hk₁.trans hle₁) (hk₂.trans hle₂)
  exact Nat.sInf_le ⟨G, hG.anti hk₁ hle₁ hk₂ hle₂⟩

/-- For $k_2 \ge 1$, the minimum order of a $(1, k_2)$-enabling graph is $k_2$, achieved by the
empty graph on $k_2$ vertices. -/
theorem biEnablingOrder_one_left {k₂ : ℕ} (hk₂ : 1 ≤ k₂) :
    biEnablingOrder 1 k₂ = k₂ := by
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨⊥, Fin.pos_iff_nonempty.mp hk₂, fun v ↦ ⟨?_, ?_⟩⟩
    · exact ⟨{v}, Finset.mem_singleton_self v, by simp⟩
    · exact ⟨Finset.univ, Finset.mem_univ v, fun _ _ _ _ _ h ↦ h, by simp⟩
  · obtain ⟨G, hG⟩ := exists_isBiEnabling_biEnablingOrder le_rfl hk₂
    simpa using hG.le_card_right

/-- For $k_1 \ge 1$, the minimum order of a $(k_1, 1)$-enabling graph is $k_1$, achieved by the
complete graph on $k_1$ vertices. -/
theorem biEnablingOrder_one_right {k₁ : ℕ} (hk₁ : 1 ≤ k₁) :
    biEnablingOrder k₁ 1 = k₁ := by
  rw [biEnablingOrder_comm, biEnablingOrder_one_left hk₁]

end ExtremalTwoColor

/-! ### Multicolor enabling complete graphs, `multicolorEnablingOrder`, and Conjecture 1.4 -/

section Multicolor

/-- An edge-labeling $C$ of the complete graph on a nonempty vertex type $V$ with palette $\kappa$
is multicolor $k$-enabling if for every color $i : \kappa$ and every vertex $v : V$, there exists
a monochromatic clique of size $k$ in color $i$ containing $v$. -/
def TopEdgeLabeling.IsMulticolorEnabling {V κ : Type*} (C : TopEdgeLabeling V κ) (k : ℕ) :
    Prop :=
  Nonempty V ∧ ∀ i : κ, ∀ v : V, ∃ S : Finset V, v ∈ S ∧ (C.labelGraph i).IsNClique k S

/-- Definitional unfolding of `Papers.arxiv_2604_20962.TopEdgeLabeling.IsMulticolorEnabling`. -/
theorem TopEdgeLabeling.isMulticolorEnabling_def {V κ : Type*} (C : TopEdgeLabeling V κ)
    (k : ℕ) :
    TopEdgeLabeling.IsMulticolorEnabling C k =
      (Nonempty V ∧ ∀ i : κ, ∀ v : V, ∃ S : Finset V, v ∈ S ∧ (C.labelGraph i).IsNClique k S) := by
  rfl

@[simp, grind =]
theorem TopEdgeLabeling.isMulticolorEnabling_iff {V κ : Type*} {C : TopEdgeLabeling V κ}
    {k : ℕ} :
    TopEdgeLabeling.IsMulticolorEnabling C k ↔
      Nonempty V ∧ ∀ i : κ, ∀ v : V, ∃ S : Finset V, v ∈ S ∧ (C.labelGraph i).IsNClique k S := by
  rfl

/-- Characterization of `Papers.arxiv_2604_20962.TopEdgeLabeling.IsMulticolorEnabling` on a
nonempty vertex type. -/
theorem TopEdgeLabeling.isMulticolorEnabling_iff_of_nonempty {V κ : Type*} [Nonempty V]
    {C : TopEdgeLabeling V κ} {k : ℕ} :
    TopEdgeLabeling.IsMulticolorEnabling C k ↔
      ∀ i : κ, ∀ v : V, ∃ S : Finset V, v ∈ S ∧ (C.labelGraph i).IsNClique k S := by
  simp [‹Nonempty V›]

/-- Any multicolor $k$-enabling complete-graph edge-labeling has a nonempty vertex type. -/
theorem TopEdgeLabeling.IsMulticolorEnabling.nonempty {V κ : Type*} {C : TopEdgeLabeling V κ}
    {k : ℕ} (h : TopEdgeLabeling.IsMulticolorEnabling C k) : Nonempty V :=
  h.1

/-- Every vertex in a multicolor $k$-enabling complete-graph edge-labeling lies in a monochromatic
clique of size $k$ for each color $i$. -/
theorem TopEdgeLabeling.IsMulticolorEnabling.exists_isNClique {V κ : Type*}
    {C : TopEdgeLabeling V κ} {k : ℕ} (h : TopEdgeLabeling.IsMulticolorEnabling C k)
    (i : κ) (v : V) :
    ∃ S : Finset V, v ∈ S ∧ (C.labelGraph i).IsNClique k S :=
  h.2 i v

private def pullbackLabelGraphIso {V V' κ : Type*} (C : TopEdgeLabeling V κ) (e : V' ≃ V)
    (i : κ) :
    (C.pullback e.toEmbedding).labelGraph i ≃g C.labelGraph i where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    simp only [TopEdgeLabeling.labelGraph_adj, EdgeLabeling.get_eq]
    refine ⟨fun ⟨hne, hget⟩ ↦ ⟨fun hxy ↦ hne (congrArg e hxy), hget⟩,
      fun ⟨hne, hget⟩ ↦ ⟨e.injective.ne hne, hget⟩⟩

/-- Pulling back a complete-graph edge-labeling along a vertex equivalence preserves
`TopEdgeLabeling.IsMulticolorEnabling`. -/
theorem TopEdgeLabeling.isMulticolorEnabling_pullback_iff {V V' κ : Type*}
    {C : TopEdgeLabeling V κ} (e : V' ≃ V) {k : ℕ} :
    TopEdgeLabeling.IsMulticolorEnabling (C.pullback e.toEmbedding) k ↔
      TopEdgeLabeling.IsMulticolorEnabling C k := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne.map e, fun i v ↦ ?_⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne.map e.symm, fun i v' ↦ ?_⟩⟩
  · obtain ⟨S, hvS, hS⟩ := h i (e.symm v)
    obtain ⟨S', hvS', hS'⟩ := iso_exists_isNClique (pullbackLabelGraphIso C e i) hvS hS
    have hvS'' : v ∈ S' := by simpa [pullbackLabelGraphIso] using hvS'
    exact ⟨S', hvS'', hS'⟩
  · obtain ⟨S, hvS, hS⟩ := h i (e v')
    obtain ⟨S', hvS', hS'⟩ := iso_exists_isNClique (pullbackLabelGraphIso C e i).symm hvS hS
    have hvS'' : v' ∈ S' := by simpa [pullbackLabelGraphIso] using hvS'
    exact ⟨S', hvS'', hS'⟩

private lemma compRight_labelGraph_eq {V κ κ' : Type*} (C : TopEdgeLabeling V κ) (e : κ ≃ κ')
    (i' : κ') :
    (C.compRight e : TopEdgeLabeling V κ').labelGraph i' = C.labelGraph (e.symm i') := by
  ext x y
  simp [TopEdgeLabeling.labelGraph_adj, ← Equiv.eq_symm_apply]

/-- Relabeling the color palette along an equivalence preserves
`TopEdgeLabeling.IsMulticolorEnabling`. -/
theorem TopEdgeLabeling.isMulticolorEnabling_compRight_iff {V κ κ' : Type*}
    {C : TopEdgeLabeling V κ} (e : κ ≃ κ') {k : ℕ} :
    TopEdgeLabeling.IsMulticolorEnabling (C.compRight e) k ↔
      TopEdgeLabeling.IsMulticolorEnabling C k := by
  simp only [TopEdgeLabeling.isMulticolorEnabling_def, compRight_labelGraph_eq]
  exact and_congr_right' ⟨fun h i ↦ by simpa using h (e i), fun h i' ↦ h (e.symm i')⟩

/-- The canonical `Fin 2`-edge-labeling of a simple graph $G$ is multicolor $k$-enabling if and
only if $G$ is $k$-enabling. -/
theorem toTopEdgeLabeling_isMulticolorEnabling_iff_isEnabling {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} :
    TopEdgeLabeling.IsMulticolorEnabling G.toTopEdgeLabeling k ↔ IsEnabling G k := by
  rw [TopEdgeLabeling.isMulticolorEnabling_def, isEnabling_def, isBiEnabling_def]
  refine and_congr_right' ?_
  rw [Fin.forall_fin_two, toTopEdgeLabeling_labelGraph, toTopEdgeLabeling_labelGraph_compl]
  simp only [isNClique_compl]
  exact ⟨fun ⟨h0, h1⟩ v ↦ ⟨h1 v, h0 v⟩, fun h ↦ ⟨fun v ↦ (h v).2, fun v ↦ (h v).1⟩⟩

/-- For any two distinct colors $i \ne j$ in a multicolor $k$-enabling complete-graph
edge-labeling, the color-$i$ subgraph `C.labelGraph i` is $(k, k)$-enabling. -/
theorem TopEdgeLabeling.IsMulticolorEnabling.isBiEnabling_labelGraph {V κ : Type*}
    {C : TopEdgeLabeling V κ} {k : ℕ} (h : TopEdgeLabeling.IsMulticolorEnabling C k)
    {i j : κ} (hij : i ≠ j) :
    IsBiEnabling (C.labelGraph i) k k := by
  refine ⟨h.nonempty, fun v ↦ ⟨h.exists_isNClique i v, ?_⟩⟩
  obtain ⟨T, hvT, hT⟩ := h.exists_isNClique j v
  have hdisj := EdgeLabeling.pairwise_disjoint_labelGraph (C := C) hij.symm
  refine ⟨T, hvT, ?_, hT.card_eq⟩
  intro x hx y hy hxy hadj
  exact disjoint_left.mp hdisj x y (hT.isClique hx hy hxy) hadj

/-- The minimum number of vertices $n$ for which there exists an $r$-edge-colored complete graph
on $n$ vertices that is multicolor $k$-enabling ($n_r(k)$ in Bitonti, Hogan, and Mackay,
`arXiv:2604.20962v1`). -/
noncomputable def multicolorEnablingOrder (r k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ C : TopEdgeLabeling (Fin n) (Fin r),
    TopEdgeLabeling.IsMulticolorEnabling C k}

/-- Definitional unfolding of `Papers.arxiv_2604_20962.multicolorEnablingOrder`. -/
theorem multicolorEnablingOrder_def (r k : ℕ) :
    multicolorEnablingOrder r k =
      sInf {n : ℕ | ∃ C : TopEdgeLabeling (Fin n) (Fin r),
        TopEdgeLabeling.IsMulticolorEnabling C k} := by
  rfl

/-- For all $r, k \ge 1$, the first-coordinate-difference $r$-coloring on $(\mathrm{Fin}\,r \to
\mathrm{Fin}\,k)$ yields a multicolor $k$-enabling complete graph on $k^r$ vertices. -/
theorem exists_fin_isMulticolorEnabling {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (k ^ r)) (Fin r), TopEdgeLabeling.IsMulticolorEnabling C k := by
  classical
  let W := Fin r → Fin k
  let diffSet (f g : W) : Finset (Fin r) := Finset.univ.filter fun i ↦ f i ≠ g i
  let firstDiff (f g : W) : Fin r :=
    if h : (diffSet f g).Nonempty then (diffSet f g).min' h else ⟨0, hr⟩
  have hdiff_symm : ∀ f g : W, firstDiff g f = firstDiff f g := by
    intro f g
    have hset : diffSet g f = diffSet f g := by
      ext i
      simp [diffSet, ne_comm]
    simp only [firstDiff, hset]
  let C₀ : TopEdgeLabeling W (Fin r) :=
    EdgeLabeling.mk (fun f g _ ↦ firstDiff f g) (fun f g _ ↦ hdiff_symm f g)
  have hC₀ : TopEdgeLabeling.IsMulticolorEnabling C₀ k := by
    refine ⟨⟨fun _ ↦ ⟨0, hk⟩⟩, fun i f ↦ ?_⟩
    let emb : Fin k ↪ W := ⟨fun a ↦ Function.update f i a, Function.update_injective f i⟩
    refine ⟨Finset.univ.map emb, ?_, ?_, by simp⟩
    · refine Finset.mem_map.mpr ⟨f i, Finset.mem_univ (f i), ?_⟩
      simp [emb]
    · intro g₁ hg₁ g₂ hg₂ hne
      rcases Finset.mem_map.mp hg₁ with ⟨a₁, -, rfl⟩
      rcases Finset.mem_map.mp hg₂ with ⟨a₂, -, rfl⟩
      have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg emb h)
      have hds : diffSet (emb a₁) (emb a₂) = {i} := by
        ext j
        simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, emb,
          Function.Embedding.coeFn_mk]
        by_cases hji : j = i
        · subst hji
          simp [ha]
        · simp [hji]
      rw [TopEdgeLabeling.labelGraph_adj]
      refine ⟨hne, ?_⟩
      change firstDiff (emb a₁) (emb a₂) = i
      simp [firstDiff, hds]
  let e : Fin (k ^ r) ≃ W :=
    (finCongr (by simp [W])).symm.trans (Fintype.equivFin W).symm
  exact ⟨C₀.pullback e.toEmbedding, (TopEdgeLabeling.isMulticolorEnabling_pullback_iff e).mpr hC₀⟩

/-- For all $r, k \ge 1$, there exists a multicolor $k$-enabling $r$-edge-colored complete graph
on `multicolorEnablingOrder r k` vertices. -/
theorem exists_isMulticolorEnabling_multicolorEnablingOrder {r k : ℕ} (hr : 1 ≤ r)
    (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (multicolorEnablingOrder r k)) (Fin r),
      TopEdgeLabeling.IsMulticolorEnabling C k := by
  have hne :
      {n : ℕ | ∃ C : TopEdgeLabeling (Fin n) (Fin r),
        TopEdgeLabeling.IsMulticolorEnabling C k}.Nonempty :=
    ⟨k ^ r, exists_fin_isMulticolorEnabling hr hk⟩
  exact Nat.sInf_mem hne

/-- For all $r, k \ge 1$, the minimum multicolor enabling order `multicolorEnablingOrder r k` is
positive. -/
theorem multicolorEnablingOrder_pos {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    0 < multicolorEnablingOrder r k := by
  obtain ⟨C, hC⟩ := exists_isMulticolorEnabling_multicolorEnablingOrder hr hk
  exact Fin.pos_iff_nonempty.mpr hC.nonempty

/-- Any finite multicolor $k$-enabling complete-graph edge-labeling on vertex type $V$ with finite
palette $\kappa$ satisfies $\mathrm{multicolorEnablingOrder}(|\kappa|, k) \le |V|$. -/
theorem TopEdgeLabeling.IsMulticolorEnabling.multicolorEnablingOrder_le_card {V κ : Type*}
    [Fintype V] [Fintype κ] {C : TopEdgeLabeling V κ} {k : ℕ}
    (hC : TopEdgeLabeling.IsMulticolorEnabling C k) :
    multicolorEnablingOrder (Fintype.card κ) k ≤ Fintype.card V := by
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let C' : TopEdgeLabeling (Fin (Fintype.card V)) (Fin (Fintype.card κ)) :=
    (C.pullback eV.toEmbedding).compRight eκ
  have hC' : TopEdgeLabeling.IsMulticolorEnabling C' k := by
    rw [TopEdgeLabeling.isMulticolorEnabling_compRight_iff,
      TopEdgeLabeling.isMulticolorEnabling_pullback_iff]
    exact hC
  exact Nat.sInf_le ⟨C', hC'⟩

/-- For $k \ge 1$, the two-color multicolor enabling order agrees with the symmetric two-color
enabling order: $n_2(k) = n(k, k)$. -/
theorem multicolorEnablingOrder_two {k : ℕ} (hk : 1 ≤ k) :
    multicolorEnablingOrder 2 k = biEnablingOrder k k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hG⟩ := exists_isBiEnabling_biEnablingOrder hk hk
    exact Nat.sInf_le
      ⟨G.toTopEdgeLabeling, (toTopEdgeLabeling_isMulticolorEnabling_iff_isEnabling G).mpr hG⟩
  · obtain ⟨C, hC⟩ := exists_isMulticolorEnabling_multicolorEnablingOrder (r := 2) (by decide) hk
    exact Nat.sInf_le ⟨C.labelGraph 1, hC.isBiEnabling_labelGraph (by decide : (1 : Fin 2) ≠ 0)⟩

/-- For all $r, k \ge 1$, the $r$ monochromatic $k$-cliques containing a fixed vertex intersect
only at that vertex, giving the lower bound
$r(k - 1) + 1 \le \mathrm{multicolorEnablingOrder}(r, k)$. -/
theorem trivial_multicolorEnablingOrder_lower_bound {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    r * (k - 1) + 1 ≤ multicolorEnablingOrder r k := by
  classical
  obtain ⟨C, hC⟩ := exists_isMulticolorEnabling_multicolorEnablingOrder hr hk
  obtain ⟨v⟩ := hC.nonempty
  choose S hvS hS using fun i : Fin r ↦ hC.exists_isNClique i v
  let T : Fin r → Finset (Fin (multicolorEnablingOrder r k)) := fun i ↦ (S i).erase v
  have hdisj : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint T := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hwi hwj
    have hne : v ≠ w := (Finset.mem_erase.mp hwi).1.symm
    have hadj_i : (C.labelGraph i).Adj v w :=
      (hS i).isClique (hvS i) (Finset.erase_subset v (S i) hwi) hne
    have hadj_j : (C.labelGraph j).Adj v w :=
      (hS j).isClique (hvS j) (Finset.erase_subset v (S j) hwj) hne
    exact disjoint_left.mp (EdgeLabeling.pairwise_disjoint_labelGraph hij) v w hadj_i hadj_j
  have hv_notMem : v ∉ (Finset.univ : Finset (Fin r)).biUnion T := by
    simp [T]
  have hcard : (insert v ((Finset.univ : Finset (Fin r)).biUnion T)).card = r * (k - 1) + 1 := by
    rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_biUnion hdisj]
    have hTcard : ∀ i : Fin r, (T i).card = k - 1 := fun i ↦ by
      rw [Finset.card_erase_of_mem (hvS i), (hS i).card_eq]
    simp [hTcard]
  have hle := (insert v ((Finset.univ : Finset (Fin r)).biUnion T)).card_le_univ
  simpa [hcard] using hle

/-- Open conjecture of Bitonti, Hogan, and Mackay (`arXiv:2604.20962v1`) at a fixed palette size
$r$: there exists a threshold $k_0 \ge r$ such that for all $k \ge k_0$, the minimum order of an
$r$-edge-colored $k$-enabling complete graph is $2r(k - 1)$. -/
def MulticolorEnablingConjectureFor (r : ℕ) : Prop :=
  ∃ k₀ ≥ r, ∀ k ≥ k₀, multicolorEnablingOrder r k = 2 * r * (k - 1)

/-- Definitional unfolding of `Papers.arxiv_2604_20962.MulticolorEnablingConjectureFor`. -/
theorem multicolorEnablingConjectureFor_def (r : ℕ) :
    MulticolorEnablingConjectureFor r =
      (∃ k₀ ≥ r, ∀ k ≥ k₀, multicolorEnablingOrder r k = 2 * r * (k - 1)) := by
  rfl

@[simp, grind =]
theorem multicolorEnablingConjectureFor_iff {r : ℕ} :
    MulticolorEnablingConjectureFor r ↔
      ∃ k₀ ≥ r, ∀ k ≥ k₀, multicolorEnablingOrder r k = 2 * r * (k - 1) := by
  rfl

/-- Open conjecture of Bitonti, Hogan, and Mackay (`arXiv:2604.20962v1`): for every number of
colors $r \ge 2$, `MulticolorEnablingConjectureFor r` holds. -/
def MulticolorEnablingConjecture : Prop :=
  ∀ r ≥ 2, MulticolorEnablingConjectureFor r

/-- Definitional unfolding of `Papers.arxiv_2604_20962.MulticolorEnablingConjecture`. -/
theorem multicolorEnablingConjecture_def :
    MulticolorEnablingConjecture = (∀ r ≥ 2, MulticolorEnablingConjectureFor r) := by
  rfl

@[simp, grind =]
theorem multicolorEnablingConjecture_iff :
    MulticolorEnablingConjecture ↔ ∀ r ≥ 2, MulticolorEnablingConjectureFor r := by
  rfl

end Multicolor

end Papers.arxiv_2604_20962

end
