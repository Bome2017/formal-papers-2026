module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation (no endorsement implied). -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Basic Definitions for Bipartite Hypotraceable Graphs

This module introduces traceable graphs, hypotraceable graphs, Hamiltonian paths with prescribed
endpoints, vertex-disjoint two-path covers, bipartite walk-parity lemmas, and path-lifting/gluing
helpers on Mathlib's `SimpleGraph` carrier.

## Main declarations

* `Papers.arxiv_2611_23018.IsTraceable`: predicate asserting that a simple graph admits a spanning
  path.
* `Papers.arxiv_2611_23018.IsHypotraceable`: predicate asserting that a simple graph has at least
  three vertices, is not traceable, and every single-vertex deletion is traceable.
* `Papers.arxiv_2611_23018.HasHamPathBetween`: predicate asserting that a simple graph admits a
  spanning path between two prescribed endpoints.
* `Papers.arxiv_2611_23018.HasDisjointTwoPathCover`: predicate asserting that a simple graph is
  covered by two vertex-disjoint paths with prescribed pairs of endpoints.
* `Papers.arxiv_2611_23018.IsHypotraceable.even_card_of_isBipartite`: every finite bipartite
  hypotraceable graph has equal-sized partite sets and even order.

## Source correspondence

* Section 1 (`sec:intro`, `arXiv:2611.23018v1`): definitions of traceable and hypotraceable graphs
  (with footnote 1 requiring `|V(G)| ≥ 3`), and the observation that any finite bipartite
  hypotraceable graph has equal-sized partite sets and even order.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph

variable {V W : Type*} {G H : SimpleGraph V}

section Traceable

/-- A simple graph `G` is *traceable* if it contains a Hamiltonian (spanning) path. -/
def IsTraceable (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ ∀ v : V, v ∈ p.support

theorem isTraceable_def :
    IsTraceable G ↔ ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ ∀ v : V, v ∈ p.support :=
  Iff.rfl

theorem isTraceable_iff_exists_isHamiltonian [DecidableEq V] :
    IsTraceable G ↔ ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  simp only [isTraceable_def, Walk.isHamiltonian_iff_isPath_and_forall_mem_support]

/-- A traceable graph has finitely many vertices. -/
theorem IsTraceable.finite (hG : IsTraceable G) : Finite V := by
  classical
  obtain ⟨_, _, p, hp, hmem⟩ := hG
  exact (hp.isHamiltonian_of_mem hmem).finite

/-- A traceable graph has a nonempty vertex set. -/
theorem IsTraceable.nonempty (hG : IsTraceable G) : Nonempty V :=
  let ⟨a, _⟩ := hG
  ⟨a⟩

/-- A traceable graph is connected. -/
theorem IsTraceable.connected (hG : IsTraceable G) : G.Connected := by
  classical
  obtain ⟨_, _, p, hp, hmem⟩ := hG
  exact (hp.isHamiltonian_of_mem hmem).connected

/-- Traceability is monotone under adding edges on the same vertex type. -/
theorem IsTraceable.mono (hGH : G ≤ H) (hG : IsTraceable G) : IsTraceable H := by
  obtain ⟨a, b, p, hp, hmem⟩ := hG
  exact ⟨a, b, p.mapLe hGH, hp.mapLe hGH, by simpa using hmem⟩

/-- Transporting traceability along a graph isomorphism. -/
theorem Equiv.isTraceable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsTraceable G ↔ IsTraceable H := by
  constructor
  · rintro ⟨a, b, p, hp, hmem⟩
    refine ⟨e a, e b, p.map e.toHom, hp.map e.injective, fun w ↦ ?_⟩
    simpa [Walk.support_map] using ⟨e.symm w, hmem (e.symm w), e.apply_symm_apply w⟩
  · rintro ⟨a, b, p, hp, hmem⟩
    refine ⟨e.symm a, e.symm b, p.map e.symm.toHom, hp.map e.symm.injective, fun v ↦ ?_⟩
    simpa [Walk.support_map] using ⟨e v, hmem (e v), e.symm_apply_apply v⟩

end Traceable

section HasHamPathBetween

/-- `HasHamPathBetween G a b` means `G` contains a Hamiltonian path with endpoints `a` and `b`. -/
def HasHamPathBetween (G : SimpleGraph V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ ∀ v : V, v ∈ p.support

theorem hasHamPathBetween_def {a b : V} :
    HasHamPathBetween G a b ↔ ∃ p : G.Walk a b, p.IsPath ∧ ∀ v : V, v ∈ p.support :=
  Iff.rfl

theorem hasHamPathBetween_iff_exists_isHamiltonian [DecidableEq V] {a b : V} :
    HasHamPathBetween G a b ↔ ∃ p : G.Walk a b, p.IsHamiltonian := by
  simp only [hasHamPathBetween_def, Walk.isHamiltonian_iff_isPath_and_forall_mem_support]

theorem isTraceable_iff_exists_hasHamPathBetween :
    IsTraceable G ↔ ∃ a b : V, HasHamPathBetween G a b :=
  Iff.rfl

/-- Having a Hamiltonian path between two vertices implies the graph is traceable. -/
theorem HasHamPathBetween.isTraceable {a b : V} (h : HasHamPathBetween G a b) : IsTraceable G :=
  ⟨a, b, h⟩

/-- Having a Hamiltonian path between `a` and `b` implies the vertex set is finite. -/
theorem HasHamPathBetween.finite {a b : V} (h : HasHamPathBetween G a b) : Finite V :=
  h.isTraceable.finite

/-- Reversing a Hamiltonian path swaps its endpoints. -/
theorem HasHamPathBetween.symm {a b : V} (h : HasHamPathBetween G a b) :
    HasHamPathBetween G b a := by
  obtain ⟨p, hp, hmem⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa using hmem⟩

/-- Adding edges preserves the existence of a Hamiltonian path between prescribed endpoints. -/
theorem HasHamPathBetween.mono {a b : V} (hGH : G ≤ H) (hG : HasHamPathBetween G a b) :
    HasHamPathBetween H a b := by
  obtain ⟨p, hp, hmem⟩ := hG
  exact ⟨p.mapLe hGH, hp.mapLe hGH, by simpa using hmem⟩

/-- A graph isomorphism maps a Hamiltonian `ab`-path to a Hamiltonian `(e a)(e b)`-path. -/
theorem HasHamPathBetween.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b : V} (h : HasHamPathBetween G a b) : HasHamPathBetween H (e a) (e b) := by
  obtain ⟨p, hp, hmem⟩ := h
  refine ⟨p.map e.toHom, hp.map e.injective, fun w ↦ ?_⟩
  simpa [Walk.support_map] using ⟨e.symm w, hmem (e.symm w), e.apply_symm_apply w⟩

/-- A Hamiltonian path in `G - z` with prescribed endpoints witnesses traceability of `G - z`. -/
theorem IsTraceable.induce_compl_of_hasHamPathBetween {z a b : V} (ha : a ≠ z) (hb : b ≠ z)
    (h : HasHamPathBetween (G.induce {v : V | v ≠ z}) ⟨a, ha⟩ ⟨b, hb⟩) :
    IsTraceable (G.induce {v : V | v ≠ z}) :=
  h.isTraceable

end HasHamPathBetween

section Hypotraceable

/-- A simple graph `G` is *hypotraceable* if it has at least three vertices, is not traceable, and
every single-vertex-deleted subgraph `G - z` is traceable. -/
def IsHypotraceable (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ¬ IsTraceable G ∧ ∀ z : V, IsTraceable (G.induce {v : V | v ≠ z})

theorem isHypotraceable_def :
    IsHypotraceable G ↔
      3 ≤ Nat.card V ∧ ¬ IsTraceable G ∧ ∀ z : V, IsTraceable (G.induce {v : V | v ≠ z}) :=
  Iff.rfl

/-- A hypotraceable graph has at least three vertices. -/
theorem IsHypotraceable.three_le_card (hG : IsHypotraceable G) : 3 ≤ Nat.card V :=
  hG.1

/-- A hypotraceable graph has finitely many vertices. -/
theorem IsHypotraceable.finite (hG : IsHypotraceable G) : Finite V :=
  Nat.finite_of_card_ne_zero (by have := hG.three_le_card; omega)

/-- A hypotraceable graph is not traceable. -/
theorem IsHypotraceable.not_isTraceable (hG : IsHypotraceable G) : ¬ IsTraceable G :=
  hG.2.1

/-- Deleting any vertex from a hypotraceable graph yields a traceable graph. -/
theorem IsHypotraceable.induce_ne_isTraceable (hG : IsHypotraceable G) (z : V) :
    IsTraceable (G.induce {v : V | v ≠ z}) :=
  hG.2.2 z

private def isoInduceNe {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (z : V) :
    G.induce {v : V | v ≠ z} ≃g H.induce {w : W | w ≠ e z} where
  toFun v := ⟨e v.1, e.injective.ne v.2⟩
  invFun w := ⟨e.symm w.1, fun h ↦ w.2 (by simp [← h])⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := by
    intro u v
    exact e.map_rel_iff

/-- Transporting hypotraceability along a graph isomorphism. -/
theorem Equiv.isHypotraceable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsHypotraceable G ↔ IsHypotraceable H := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have htr : IsTraceable G ↔ IsTraceable H := Equiv.isTraceable_iff e
  have hind : (∀ z : V, IsTraceable (G.induce {v : V | v ≠ z})) ↔
      (∀ w : W, IsTraceable (H.induce {v : W | v ≠ w})) := by
    constructor
    · intro h w
      rw [← e.apply_symm_apply w]
      exact (Equiv.isTraceable_iff (isoInduceNe e (e.symm w))).mp (h (e.symm w))
    · intro h z
      exact (Equiv.isTraceable_iff (isoInduceNe e z)).mpr (h (e z))
  simp only [isHypotraceable_def, hcard, htr, hind]

/-- The empty graph on `2` vertices is not hypotraceable, justifying the `3 ≤ Nat.card V`
condition in `Papers.arxiv_2611_23018.IsHypotraceable`. -/
theorem not_isHypotraceable_bot_fin2 : ¬ IsHypotraceable (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  have hcard := h.three_le_card
  simp at hcard

end Hypotraceable

section TwoPathCover

/-- `HasDisjointTwoPathCover G a b c d` means `G` contains an `ab`-path and a `cd`-path that are
vertex-disjoint and together cover every vertex of `G`. -/
def HasDisjointTwoPathCover (G : SimpleGraph V) (a b c d : V) : Prop :=
  ∃ (p : G.Walk a b) (q : G.Walk c d),
    p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ ∀ v : V, v ∈ p.support ∨ v ∈ q.support

theorem hasDisjointTwoPathCover_def {a b c d : V} :
    HasDisjointTwoPathCover G a b c d ↔
      ∃ (p : G.Walk a b) (q : G.Walk c d),
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧
          ∀ v : V, v ∈ p.support ∨ v ∈ q.support :=
  Iff.rfl

/-- Reversing the first path of a disjoint two-path cover swaps its left endpoints. -/
theorem HasDisjointTwoPathCover.symm_left {a b c d : V}
    (h : HasDisjointTwoPathCover G a b c d) : HasDisjointTwoPathCover G b a c d := by
  obtain ⟨p, q, hp, hq, hdisj, hcov⟩ := h
  refine ⟨p.reverse, q, hp.reverse, hq, ?_, ?_⟩
  · simpa using hdisj
  · simpa using hcov

/-- Reversing the second path of a disjoint two-path cover swaps its right endpoints. -/
theorem HasDisjointTwoPathCover.symm_right {a b c d : V}
    (h : HasDisjointTwoPathCover G a b c d) : HasDisjointTwoPathCover G a b d c := by
  obtain ⟨p, q, hp, hq, hdisj, hcov⟩ := h
  refine ⟨p, q.reverse, hp, hq.reverse, ?_, ?_⟩
  · simpa using hdisj
  · simpa using hcov

/-- Swapping the two paths of a disjoint two-path cover exchanges the endpoint pairs. -/
theorem HasDisjointTwoPathCover.swap {a b c d : V}
    (h : HasDisjointTwoPathCover G a b c d) : HasDisjointTwoPathCover G c d a b := by
  obtain ⟨p, q, hp, hq, hdisj, hcov⟩ := h
  exact ⟨q, p, hq, hp, hdisj.symm, fun v ↦ (hcov v).symm⟩

/-- Adding edges preserves disjoint two-path covers. -/
theorem HasDisjointTwoPathCover.mono {a b c d : V} (hGH : G ≤ H)
    (hG : HasDisjointTwoPathCover G a b c d) : HasDisjointTwoPathCover H a b c d := by
  obtain ⟨p, q, hp, hq, hdisj, hcov⟩ := hG
  exact ⟨p.mapLe hGH, q.mapLe hGH, hp.mapLe hGH, hq.mapLe hGH, by simpa using hdisj,
    by simpa using hcov⟩

/-- A graph isomorphism transports a disjoint two-path cover to the image endpoints. -/
theorem HasDisjointTwoPathCover.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b c d : V} (h : HasDisjointTwoPathCover G a b c d) :
    HasDisjointTwoPathCover H (e a) (e b) (e c) (e d) := by
  obtain ⟨p, q, hp, hq, hdisj, hcov⟩ := h
  refine ⟨p.map e.toHom, q.map e.toHom, hp.map e.injective, hq.map e.injective, ?_, ?_⟩
  · simp only [Walk.support_map]
    exact List.disjoint_map e.injective hdisj
  · intro w
    rcases hcov (e.symm w) with hw | hw
    · left
      simpa [Walk.support_map] using ⟨e.symm w, hw, e.apply_symm_apply w⟩
    · right
      simpa [Walk.support_map] using ⟨e.symm w, hw, e.apply_symm_apply w⟩

end TwoPathCover

section WalkHelpers

/-- Concatenating two walks across an edge `G.Adj b c` yields a path if and only if both
subwalks are paths with vertex-disjoint supports. -/
@[simp]
theorem Walk.isPath_append_cons {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hadj : G.Adj b c) :
    (p.append (.cons hadj q)).IsPath ↔ p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support := by
  simp [Walk.isPath_append]

@[simp]
theorem Walk.support_append_cons {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hadj : G.Adj b c) :
    (p.append (.cons hadj q)).support = p.support ++ q.support := by
  simp [Walk.support_append]

/-- Joining the two paths of a disjoint two-path cover across an edge `G.Adj b c` produces a
Hamiltonian `ad`-path. -/
theorem HasHamPathBetween.of_hasDisjointTwoPathCover_adj {a b c d : V}
    (h : HasDisjointTwoPathCover G a b c d) (hadj : G.Adj b c) :
    HasHamPathBetween G a d := by
  obtain ⟨p, q, hp, hq, hdisj, hcov⟩ := h
  refine ⟨p.append (.cons hadj q), (Walk.isPath_append_cons p q hadj).mpr ⟨hp, hq, hdisj⟩,
    fun v ↦ ?_⟩
  simpa [Walk.support_append_cons] using hcov v

/-- A path in `G` whose support is contained in and covers `s` induces a Hamiltonian path in
`G.induce s`. -/
theorem HasHamPathBetween.induce_of_walk {s : Set V} {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hs : ∀ x ∈ p.support, x ∈ s) (hcov : ∀ x ∈ s, x ∈ p.support) :
    HasHamPathBetween (G.induce s) ⟨a, hs _ p.start_mem_support⟩ ⟨b, hs _ p.end_mem_support⟩ := by
  refine ⟨p.induce s hs, Walk.IsPath.of_map (f := (Embedding.induce s).toHom) (by simpa using hp),
    fun ⟨v, hv⟩ ↦ ?_⟩
  rw [Walk.support_induce, List.mem_attachWith]
  exact hcov v hv

/-- A path in `G` avoiding `z` and visiting every other vertex witnesses traceability of `G - z`. -/
theorem IsTraceable.induce_ne_of_walk {z a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hz : z ∉ p.support) (hcov : ∀ v : V, v ≠ z → v ∈ p.support) :
    IsTraceable (G.induce {v : V | v ≠ z}) :=
  (HasHamPathBetween.induce_of_walk hp (fun _ hx hxz ↦ hz (by rw [← hxz]; exact hx))
    hcov).isTraceable

/-- Pushing a Hamiltonian path along an injective graph homomorphism yields a path in the
target graph whose support is the range of the homomorphism. -/
theorem HasHamPathBetween.exists_path_map {G' : SimpleGraph W} {f : G' →g G}
    (hf : Function.Injective f) {a b : W} (h : HasHamPathBetween G' a b) :
    ∃ p : G.Walk (f a) (f b), p.IsPath ∧ ∀ v : V, v ∈ p.support ↔ v ∈ Set.range f := by
  obtain ⟨p, hp, hmem⟩ := h
  refine ⟨p.map f, hp.map hf, fun v ↦ ?_⟩
  simp only [Walk.support_map, List.mem_map, Set.mem_range]
  exact ⟨fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, hmem w, hw⟩⟩

/-- Pushing a Hamiltonian path along an embedding `f : W ↪ V` with `G' ≤ G.comap f` yields a path
in `G` whose support is `Set.range f`. -/
theorem HasHamPathBetween.exists_path_of_le_comap {G' : SimpleGraph W} {f : W ↪ V}
    (hf : G' ≤ G.comap f) {a b : W} (h : HasHamPathBetween G' a b) :
    ∃ p : G.Walk (f a) (f b), p.IsPath ∧ ∀ v : V, v ∈ p.support ↔ v ∈ Set.range f :=
  h.exists_path_map (f := ⟨f, fun hadj ↦ hf hadj⟩) f.injective

/-- Lifting a Hamiltonian path from an induced subgraph `G.induce s` back into `G` yields a path in
`G` whose support is `s`. -/
theorem HasHamPathBetween.exists_path_induce {s : Set V} {a b : s}
    (h : HasHamPathBetween (G.induce s) a b) :
    ∃ p : G.Walk a.1 b.1, p.IsPath ∧ ∀ v : V, v ∈ p.support ↔ v ∈ s := by
  obtain ⟨p, hp, hsupp⟩ := h.exists_path_map (f := (Embedding.induce s).toHom) Subtype.val_injective
  refine ⟨p, hp, fun v ↦ (hsupp v).trans ?_⟩
  simp

end WalkHelpers

section BipartiteParity

private theorem bipartite_walk_parity {A B : Set V} (hAB : G.IsBipartiteWith A B)
    {a b : V} (p : G.Walk a b) :
    (Even p.length → (a ∈ A ↔ b ∈ A) ∧ (a ∈ B ↔ b ∈ B)) ∧
    (Odd p.length → (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) := by
  induction p with
  | nil =>
    exact ⟨fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩, fun h ↦ by simp at h⟩
  | @cons u v w hadj q ih =>
    constructor
    · intro hp
      rw [Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at hp
      rcases ih.2 hp with ⟨hvA, hwB⟩ | ⟨hvB, hwA⟩ <;>
        rcases hAB.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact absurd hvA (Set.disjoint_right.mp hAB.disjoint hvB)
      · have huA : u ∉ A := Set.disjoint_right.mp hAB.disjoint huB
        have hwA : w ∉ A := Set.disjoint_right.mp hAB.disjoint hwB
        exact ⟨by simp [huA, hwA], by simp [huB, hwB]⟩
      · have huB : u ∉ B := Set.disjoint_left.mp hAB.disjoint huA
        have hwB : w ∉ B := Set.disjoint_left.mp hAB.disjoint hwA
        exact ⟨by simp [huA, hwA], by simp [huB, hwB]⟩
      · exact absurd hvA (Set.disjoint_right.mp hAB.disjoint hvB)
    · intro hp
      rw [Walk.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even] at hp
      obtain ⟨hA, hB⟩ := ih.1 hp
      rcases hAB.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact Or.inl ⟨huA, hB.mp hvB⟩
      · exact Or.inr ⟨huB, hA.mp hvA⟩

/-- An even-length walk in a bipartite graph `G.IsBipartiteWith A B` begins and ends in the same
membership status with respect to `A` and `B`. -/
theorem IsBipartiteWith.mem_iff_of_even_length {A B : Set V} (hAB : G.IsBipartiteWith A B)
    {a b : V} (p : G.Walk a b) (hp : Even p.length) :
    (a ∈ A ↔ b ∈ A) ∧ (a ∈ B ↔ b ∈ B) :=
  (bipartite_walk_parity hAB p).1 hp

/-- A walk in a bipartite graph `G.IsBipartiteWith A B` has odd length if and only if its endpoints
lie in opposite parts `A` and `B`. -/
theorem IsBipartiteWith.odd_length_iff_diff_part {A B : Set V} (hAB : G.IsBipartiteWith A B)
    {a b : V} (p : G.Walk a b) :
    Odd p.length ↔ (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A) := by
  constructor
  · exact (bipartite_walk_parity hAB p).2
  · intro hpart
    rw [← Nat.not_even_iff_odd]
    intro hev
    obtain ⟨hA, hB⟩ := IsBipartiteWith.mem_iff_of_even_length hAB p hev
    rcases hpart with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
    · exact Set.disjoint_left.mp hAB.disjoint (hA.mp haA) hbB
    · exact Set.disjoint_left.mp hAB.disjoint (hA.mpr hbA) haB

/-- A walk in a bipartite graph `G.IsBipartiteWith A B` starting in `A ∪ B` has even length if and
only if its endpoints lie in the same part. -/
theorem IsBipartiteWith.even_length_iff_same_part {A B : Set V} (hAB : G.IsBipartiteWith A B)
    {a b : V} (p : G.Walk a b) (ha : a ∈ A ∪ B) :
    Even p.length ↔ (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
  constructor
  · intro hp
    obtain ⟨hA, hB⟩ := IsBipartiteWith.mem_iff_of_even_length hAB p hp
    rcases ha with haA | haB
    · exact Or.inl ⟨haA, hA.mp haA⟩
    · exact Or.inr ⟨haB, hB.mp haB⟩
  · intro hsame
    rw [← Nat.not_odd_iff_even, IsBipartiteWith.odd_length_iff_diff_part hAB]
    rintro (⟨haA, hbB⟩ | ⟨haB, hbA⟩) <;> rcases hsame with ⟨haA', hbA⟩ | ⟨haB', hbB'⟩
    · exact Set.disjoint_left.mp hAB.disjoint hbA hbB
    · exact Set.disjoint_left.mp hAB.disjoint haA haB'
    · exact Set.disjoint_left.mp hAB.disjoint haA' haB
    · exact Set.disjoint_left.mp hAB.disjoint hbA hbB'

/-- In a finite bipartite graph with equal-sized partite sets partitioning all vertices, every
Hamiltonian path has one endpoint in each part. -/
theorem IsBipartiteWith.diff_part_of_hasHamPathBetween_finset [Fintype V] [DecidableEq V]
    {A B : Finset V} (hAB : G.IsBipartiteWith ↑A ↑B) (huniv : A ∪ B = Finset.univ)
    (hcard : A.card = B.card) {a b : V} (hp : HasHamPathBetween G a b) :
    (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A) := by
  obtain ⟨p, hpath, hmem⟩ := hp
  have hham : p.IsHamiltonian := hpath.isHamiltonian_of_mem hmem
  have : Nonempty V := ⟨a⟩
  have hlen : p.length + 1 = Fintype.card V := by
    rw [hham.length_eq, Nat.sub_add_cancel Fintype.card_pos]
  have hcardV : Fintype.card V = 2 * A.card := by
    rw [← Finset.card_univ, ← huniv,
      Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hAB.disjoint), ← hcard, two_mul]
  have hodd : Odd p.length := by
    rw [hcardV] at hlen
    exact Nat.odd_iff.mpr (by omega)
  simpa using (IsBipartiteWith.odd_length_iff_diff_part hAB p).mp hodd

/-- In a finite bipartite graph with equal-sized partite sets partitioning all vertices, every
Hamiltonian path has one endpoint in each part. -/
theorem IsBipartiteWith.diff_part_of_hasHamPathBetween {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ) (hcard : A.ncard = B.ncard)
    {a b : V} (hp : HasHamPathBetween G a b) : (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A) := by
  classical
  have : Finite V := hp.finite
  let _ : Fintype V := Fintype.ofFinite V
  have hfinA : A.toFinset.card = A.ncard := (Set.ncard_eq_toFinset_card' A).symm
  have hfinB : B.toFinset.card = B.ncard := (Set.ncard_eq_toFinset_card' B).symm
  have huniv' : A.toFinset ∪ B.toFinset = Finset.univ := by
    ext v
    have hv : v ∈ A ∪ B := by rw [huniv]; trivial
    simpa using hv
  have hAB' : G.IsBipartiteWith ↑A.toFinset ↑B.toFinset := by simpa using hAB
  simpa using IsBipartiteWith.diff_part_of_hasHamPathBetween_finset hAB' huniv' (by omega) hp

/-- In a finite balanced bipartite graph, no Hamiltonian path can have both endpoints in the first
partite set. -/
theorem IsBipartiteWith.not_hasHamPathBetween_of_mem_left {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ) (hcard : A.ncard = B.ncard)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) : ¬ HasHamPathBetween G a b := by
  intro hp
  rcases IsBipartiteWith.diff_part_of_hasHamPathBetween hAB huniv hcard hp with
    ⟨_, hbB⟩ | ⟨haB, _⟩
  · exact Set.disjoint_left.mp hAB.disjoint hb hbB
  · exact Set.disjoint_left.mp hAB.disjoint ha haB

/-- In a finite balanced bipartite graph, no Hamiltonian path can have both endpoints in the second
partite set. -/
theorem IsBipartiteWith.not_hasHamPathBetween_of_mem_right {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ) (hcard : A.ncard = B.ncard)
    {a b : V} (ha : a ∈ B) (hb : b ∈ B) : ¬ HasHamPathBetween G a b :=
  IsBipartiteWith.not_hasHamPathBetween_of_mem_left hAB.symm (Set.union_comm A B ▸ huniv)
    hcard.symm ha hb

private theorem walk_countP_bipartite [DecidableEq V] {A B : Finset V}
    (hAB : G.IsBipartiteWith ↑A ↑B) {a b : V} (p : G.Walk a b) :
    (a ∈ A →
      p.support.countP (fun v ↦ decide (v ∈ A)) = p.support.countP (fun v ↦ decide (v ∈ B)) ∨
      p.support.countP (fun v ↦ decide (v ∈ A)) =
        p.support.countP (fun v ↦ decide (v ∈ B)) + 1) ∧
    (a ∈ B →
      p.support.countP (fun v ↦ decide (v ∈ B)) = p.support.countP (fun v ↦ decide (v ∈ A)) ∨
      p.support.countP (fun v ↦ decide (v ∈ B)) =
        p.support.countP (fun v ↦ decide (v ∈ A)) + 1) := by
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hAB.disjoint
  induction p with
  | @nil u =>
    constructor
    · intro huA
      have huB : u ∉ B := Finset.disjoint_left.mp hdisj huA
      simp [huA, huB]
    · intro huB
      have huA : u ∉ A := Finset.disjoint_right.mp hdisj huB
      simp [huA, huB]
  | @cons u v w hadj q ih =>
    constructor
    · intro huA
      have huB : u ∉ B := Finset.disjoint_left.mp hdisj huA
      have hvB : v ∈ B := hAB.mem_of_mem_adj huA hadj
      simp only [Walk.support_cons, List.countP_cons, huA, huB, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases ih.2 hvB with h | h <;> omega
    · intro huB
      have huA : u ∉ A := Finset.disjoint_right.mp hdisj huB
      have hvA : v ∈ A := hAB.mem_of_mem_adj' huB hadj.symm
      simp only [Walk.support_cons, List.countP_cons, huA, huB, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases ih.1 hvA with h | h <;> omega

/-- In a finite traceable bipartite graph, the sizes of the two partite sets differ by at most
one. -/
theorem IsBipartiteWith.card_diff_le_one_of_isTraceable [Fintype V] [DecidableEq V]
    {A B : Finset V} (hAB : G.IsBipartiteWith ↑A ↑B) (huniv : A ∪ B = Finset.univ)
    (hG : IsTraceable G) : A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := by
  obtain ⟨a, b, p, hpath, hmem⟩ := hG
  have hcount (S : Finset V) : p.support.countP (fun v ↦ decide (v ∈ S)) = S.card := by
    rw [List.countP_eq_length_filter]
    have hnodup : (p.support.filter (fun v ↦ decide (v ∈ S))).Nodup :=
      hpath.support_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext v
    simp [hmem v]
  have ha : a ∈ A ∨ a ∈ B := by
    have : a ∈ A ∪ B := by rw [huniv]; exact Finset.mem_univ a
    exact Finset.mem_union.mp this
  have hbounds := walk_countP_bipartite hAB p
  rw [hcount A, hcount B] at hbounds
  rcases ha with haA | haB
  · rcases hbounds.1 haA with h | h <;> omega
  · rcases hbounds.2 haB with h | h <;> omega

/-- In a finite bipartite hypotraceable graph, any two partite sets covering all vertices have equal
cardinality. -/
theorem IsBipartiteWith.card_eq_of_isHypotraceable [Fintype V] [DecidableEq V]
    {A B : Finset V} (hAB : G.IsBipartiteWith ↑A ↑B) (huniv : A ∪ B = Finset.univ)
    (hG : IsHypotraceable G) : A.card = B.card := by
  have hcard3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hG.three_le_card
  have hsum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hAB.disjoint), huniv,
      Finset.card_univ]
  have hdel (z : V) :
      let Az : Finset {v : V | v ≠ z} := Finset.univ.filter (fun v ↦ v.1 ∈ A)
      let Bz : Finset {v : V | v ≠ z} := Finset.univ.filter (fun v ↦ v.1 ∈ B)
      Az.card ≤ Bz.card + 1 ∧ Bz.card ≤ Az.card + 1 := by
    intro Az Bz
    have hABz : (G.induce {v : V | v ≠ z}).IsBipartiteWith ↑Az ↑Bz := by
      refine ⟨?_, fun u v huv ↦ ?_⟩
      · rw [Finset.disjoint_coe, Finset.disjoint_left]
        intro u huA huB
        simp only [Az, Bz, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
        exact Set.disjoint_left.mp hAB.disjoint huA huB
      · rcases hAB.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · left
          simpa [Az, Bz] using ⟨huA, hvB⟩
        · right
          simpa [Az, Bz] using ⟨huB, hvA⟩
    have hunivz : Az ∪ Bz = Finset.univ := by
      ext ⟨u, hu⟩
      have huAB : u ∈ A ∨ u ∈ B := by
        have : u ∈ A ∪ B := by rw [huniv]; exact Finset.mem_univ u
        exact Finset.mem_union.mp this
      simpa [Az, Bz] using huAB
    exact IsBipartiteWith.card_diff_le_one_of_isTraceable hABz hunivz
      (hG.induce_ne_isTraceable z)
  have hcard_filter (S : Finset V) (z : V) :
      (Finset.univ.filter (fun v : {v : V | v ≠ z} ↦ v.1 ∈ S)).card =
        if z ∈ S then S.card - 1 else S.card := by
    have hbij : (Finset.univ.filter (fun v : {v : V | v ≠ z} ↦ v.1 ∈ S)).card =
        (S.erase z).card := by
      refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun u _ v _ huv ↦ Subtype.ext huv)
        (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_erase.mpr ⟨v.2, hv⟩
      · obtain ⟨hwz, hwS⟩ := Finset.mem_erase.mp hw
        exact ⟨⟨w, hwz⟩, by simp [hwS], rfl⟩
    rw [hbij]
    split_ifs with hz
    · exact Finset.card_erase_of_mem hz
    · rw [Finset.erase_eq_self.mpr hz]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hBpos : 0 < B.card := by omega
    by_cases hA0 : A.card = 0
    · obtain ⟨z, hzB⟩ := Finset.card_pos.mp hBpos
      have hzA : z ∉ A := Finset.disjoint_right.mp (Finset.disjoint_coe.mp hAB.disjoint) hzB
      have hd := hdel z
      dsimp only at hd
      rw [hcard_filter A z, hcard_filter B z] at hd
      simp only [hzA, ↓reduceIte, hzB] at hd
      omega
    · obtain ⟨z, hzA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
      have hzB : z ∉ B := Finset.disjoint_left.mp (Finset.disjoint_coe.mp hAB.disjoint) hzA
      have hd := hdel z
      dsimp only at hd
      rw [hcard_filter A z, hcard_filter B z] at hd
      simp only [hzA, ↓reduceIte, hzB] at hd
      omega
  · have hApos : 0 < A.card := by omega
    by_cases hB0 : B.card = 0
    · obtain ⟨z, hzA⟩ := Finset.card_pos.mp hApos
      have hzB : z ∉ B := Finset.disjoint_left.mp (Finset.disjoint_coe.mp hAB.disjoint) hzA
      have hd := hdel z
      dsimp only at hd
      rw [hcard_filter A z, hcard_filter B z] at hd
      simp only [hzA, ↓reduceIte, hzB] at hd
      omega
    · obtain ⟨z, hzB⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
      have hzA : z ∉ A := Finset.disjoint_right.mp (Finset.disjoint_coe.mp hAB.disjoint) hzB
      have hd := hdel z
      dsimp only at hd
      rw [hcard_filter A z, hcard_filter B z] at hd
      simp only [hzA, ↓reduceIte, hzB] at hd
      omega

/-- Every finite bipartite hypotraceable graph has an even number of vertices. -/
theorem IsHypotraceable.even_card_of_isBipartite [Fintype V] (hG : IsHypotraceable G)
    (hbip : G.IsBipartite) : Even (Fintype.card V) := by
  classical
  obtain ⟨c⟩ := hbip
  let A : Finset V := Finset.univ.filter (fun v ↦ c v = 0)
  let B : Finset V := Finset.univ.filter (fun v ↦ c v = 1)
  have hAB : G.IsBipartiteWith ↑A ↑B := by
    refine ⟨?_, fun u v hadj ↦ ?_⟩
    · rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro u huA huB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
      omega
    · have hne : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid hadj)
      have hu : (c u).val < 2 := (c u).isLt
      have hv : (c v).val < 2 := (c v).isLt
      simp only [Finset.mem_coe, A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
  have huniv : A ∪ B = Finset.univ := by
    ext v
    have hv := (c v).isLt
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B,
      Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  have heq : A.card = B.card := IsBipartiteWith.card_eq_of_isHypotraceable hAB huniv hG
  have hsum : Fintype.card V = A.card + A.card := by
    rw [← Finset.card_univ, ← huniv,
      Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hAB.disjoint), ← heq]
  exact hsum ▸ Even.add_self A.card

end BipartiteParity

end Papers.arxiv_2611_23018
