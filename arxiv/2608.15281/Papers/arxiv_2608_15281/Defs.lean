module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek R. Srivastava, "A Ten-Vertex
   Counterexample to a Conjecture on Unstable Graphs", arXiv:2608.15281,
   https://arxiv.org/abs/2608.15281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.DoubleCover
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Definitions, Two-Fold Automorphisms, and the Ten-Vertex Counterexample Graph

Foundational definitions and structural API for `arXiv:2608.15281` (*A Ten-Vertex Counterexample
to a Conjecture on Unstable Graphs*):

1. General open-neighborhood characterization `β(N(v)) = N(α(v))` for two-fold automorphisms
   (`SimpleGraph.IsDoubleCoverPairAut`) and the canonical-double-cover instability criterion for
   nontrivial two-fold automorphisms (`α ≠ β`).
2. The predicate `IsNontriviallyUnstable` (unstable, connected, nonbipartite, twin-free) together
   with isomorphism invariance and concrete separation witnesses (`K_4`, `K_2`, `\overline{K_2}`).
3. Simple cycle containment `HasCycleOfLength` (bridging `SimpleGraph.cycleGraph k ⊑ G`,
   `SimpleGraph.Walk.IsCycle`, and `SimpleGraph.SimpleCycle`) and the odd-double cycle-pair
   predicate `HasOddCycleAndDouble`.
4. Explicit construction of the ten-vertex graph both on `Fin 10` (`tenVertexGraph`) and on the
   literal vertex set `Finset.Icc (1 : ℕ) 10` (`tenVertexGraphIcc`), their explicit graph
   isomorphism `tenVertexGraphIsoIcc`, the exact open neighborhood table `N(v)`, and the
   transpositions `alphaPerm` and `betaPerm`.

## Main declarations

- `Papers.arxiv_2608_15281.isDoubleCoverPairAut_iff_forall_neighborSet_eq`,
  `Papers.arxiv_2608_15281.isDoubleCoverPairAut_iff_forall_neighborFinset`,
  `Papers.arxiv_2608_15281.doubleCoverPairAut_notMem_canonicalDoubleCoverAut`,
  `Papers.arxiv_2608_15281.not_isStable_of_isDoubleCoverPairAut_ne`
- `Papers.arxiv_2608_15281.IsNontriviallyUnstable`,
  `Papers.arxiv_2608_15281.isNontriviallyUnstable_iff_of_iso`,
  `Papers.arxiv_2608_15281.not_isNontriviallyUnstable_completeGraph_fin_four`,
  `Papers.arxiv_2608_15281.not_isNontriviallyUnstable_completeGraph_fin_two`,
  `Papers.arxiv_2608_15281.not_isNontriviallyUnstable_bot_fin_two`
- `Papers.arxiv_2608_15281.HasCycleOfLength`,
  `Papers.arxiv_2608_15281.hasCycleOfLength_iff_exists_isCycle`,
  `Papers.arxiv_2608_15281.hasCycleOfLength_iff_exists_simpleCycle`,
  `Papers.arxiv_2608_15281.HasCycleOfLength.card_le`,
  `Papers.arxiv_2608_15281.HasOddCycleAndDouble`
- `Papers.arxiv_2608_15281.tenVertexEdges`,
  `Papers.arxiv_2608_15281.tenVertexGraph`,
  `Papers.arxiv_2608_15281.tenVertexEdgesNat`,
  `Papers.arxiv_2608_15281.tenVertexGraphIcc`,
  `Papers.arxiv_2608_15281.tenVertexGraphIsoIcc`,
  `Papers.arxiv_2608_15281.neighborFinset_tenVertexGraph_0` .. `9`,
  `Papers.arxiv_2608_15281.alphaPerm`,
  `Papers.arxiv_2608_15281.betaPerm`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15281`):
- Section 1, lines 31–60: two-fold automorphism, `\eqref{eq:tf}`, nontrivial instability via the
  canonical double cover, Mizzi's odd-double cycle property, and edge set `\eqref{eq:edges}` of
  `\ref{thm:main}`.
- Section 2, lines 67–83: open neighborhood table `N(1), ..., N(10)` and transpositions
  `α = (1 6)`, `β = (2 3)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15281

open Finset Function SimpleGraph

/-! ### 1. Two-Fold Automorphisms and Canonical Double Cover Instability -/

section TwoFoldAut

variable {V : Type*}

/-- A pair of vertex permutations `(α, β)` is a two-fold automorphism of `G` if and only if
`β '' G.neighborSet v = G.neighborSet (α v)` for every vertex `v`. -/
theorem isDoubleCoverPairAut_iff_forall_neighborSet_eq (G : SimpleGraph V)
    (α β : Equiv.Perm V) :
    G.IsDoubleCoverPairAut α β ↔ ∀ v : V, β '' G.neighborSet v = G.neighborSet (α v) := by
  refine ⟨fun h v ↦ (h.neighborSet_apply_left v).symm, fun h u v ↦ ?_⟩
  have hu := Set.ext_iff.mp (h u) (β v)
  simp only [mem_neighborSet, Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hu
  exact hu.symm

/-- Finite-neighborhood characterization of a two-fold automorphism: `(α, β)` satisfies
`G.IsDoubleCoverPairAut α β` if and only if `(G.neighborFinset v).image β = G.neighborFinset (α v)`
for every vertex `v`. -/
theorem isDoubleCoverPairAut_iff_forall_neighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : Equiv.Perm V) :
    G.IsDoubleCoverPairAut α β ↔
      ∀ v : V, (G.neighborFinset v).image β = G.neighborFinset (α v) := by
  rw [isDoubleCoverPairAut_iff_forall_neighborSet_eq]
  refine forall_congr' fun v ↦ ?_
  constructor <;> intro hv
  · ext w
    have hmem := Set.ext_iff.mp hv w
    simp only [Set.mem_image, mem_neighborSet, Finset.mem_image, mem_neighborFinset] at hmem ⊢
    exact hmem
  · ext w
    have hmem := Finset.ext_iff.mp hv w
    simp only [Finset.mem_image, mem_neighborFinset, Set.mem_image, mem_neighborSet] at hmem ⊢
    exact hmem

/-- Any nontrivial two-fold automorphism (`α ≠ β`) induces an automorphism of
`G.bipartiteDoubleCover` outside `G.canonicalDoubleCoverAut`. -/
theorem doubleCoverPairAut_notMem_canonicalDoubleCoverAut {G : SimpleGraph V}
    {α β : Equiv.Perm V} (h : G.IsDoubleCoverPairAut α β) (hne : α ≠ β) :
    G.doubleCoverPairAut h ∉ G.canonicalDoubleCoverAut := by
  have hneV : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hne (Equiv.ext fun v ↦ isEmptyElim v)
  rw [G.mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff h]
  exact hne

/-- Any graph admitting a nontrivial two-fold automorphism (`α ≠ β`) is unstable. -/
theorem not_isStable_of_isDoubleCoverPairAut_ne {G : SimpleGraph V}
    {α β : Equiv.Perm V} (h : G.IsDoubleCoverPairAut α β) (hne : α ≠ β) : ¬ G.IsStable :=
  fun hstab ↦ doubleCoverPairAut_notMem_canonicalDoubleCoverAut h hne
    ((SimpleGraph.isStable_iff.mp hstab) _)

end TwoFoldAut

/-! ### 2. Nontrivially Unstable Graphs and Separation Witnesses -/

section NontrivialInstability

variable {V W : Type*}

/-- A simple graph `G` is *nontrivially unstable* if it is unstable, connected, nonbipartite, and
twin-free (vertex-determining). -/
def IsNontriviallyUnstable (G : SimpleGraph V) : Prop :=
  ¬ G.IsStable ∧ G.Connected ∧ ¬ G.IsBipartite ∧ G.IsTwinFree

lemma isNontriviallyUnstable_def (G : SimpleGraph V) :
    IsNontriviallyUnstable G = (¬ G.IsStable ∧ G.Connected ∧ ¬ G.IsBipartite ∧ G.IsTwinFree) := by
  rfl

@[simp]
theorem isNontriviallyUnstable_iff {G : SimpleGraph V} :
    IsNontriviallyUnstable G ↔ ¬ G.IsStable ∧ G.Connected ∧ ¬ G.IsBipartite ∧ G.IsTwinFree := by
  rfl

/-- Graph isomorphisms preserve and reflect `IsNontriviallyUnstable`. -/
theorem isNontriviallyUnstable_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsNontriviallyUnstable G ↔ IsNontriviallyUnstable H := by
  have hbip : G.IsBipartite ↔ H.IsBipartite :=
    ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩
  rw [isNontriviallyUnstable_iff, isNontriviallyUnstable_iff, e.isStable_iff, e.connected_iff,
    hbip, e.isTwinFree_iff]

/-- Separation witness: the complete graph `K_4` is connected, nonbipartite, and twin-free, yet
stable, hence not nontrivially unstable. -/
theorem not_isNontriviallyUnstable_completeGraph_fin_four :
    ¬ IsNontriviallyUnstable (completeGraph (Fin 4)) := fun h ↦
  (isNontriviallyUnstable_iff.mp h).1 SimpleGraph.isStable_completeGraph_fin_four

/-- Separation witness: the complete graph `K_2` is unstable, connected, and twin-free, yet
bipartite, hence not nontrivially unstable. -/
theorem not_isNontriviallyUnstable_completeGraph_fin_two :
    ¬ IsNontriviallyUnstable (completeGraph (Fin 2)) := fun h ↦
  (isNontriviallyUnstable_iff.mp h).2.2.1 ⟨id, fun {_ _} hadj ↦ hadj⟩

/-- Separation witness: the edgeless two-vertex graph `⊥` on `Fin 2` is unstable yet disconnected
and has twin vertices, hence is not nontrivially unstable. -/
theorem not_isNontriviallyUnstable_bot_fin_two :
    ¬ IsNontriviallyUnstable (⊥ : SimpleGraph (Fin 2)) := fun h ↦
  ((SimpleGraph.isTwinFree_iff_not_hasTwins _).mp (isNontriviallyUnstable_iff.mp h).2.2.2)
    SimpleGraph.hasTwins_bot_fin_two

end NontrivialInstability

/-! ### 3. Simple Cycle Containment and Odd-Double Cycle Property -/

section CycleContainment

variable {V W : Type*}

/-- A simple graph `G` *contains a simple cycle of length `k`* (`C_k`) if `3 ≤ k` and
`cycleGraph k ⊑ G`. -/
def HasCycleOfLength (G : SimpleGraph V) (k : ℕ) : Prop :=
  3 ≤ k ∧ cycleGraph k ⊑ G

lemma hasCycleOfLength_def (G : SimpleGraph V) (k : ℕ) :
    HasCycleOfLength G k = (3 ≤ k ∧ cycleGraph k ⊑ G) := by rfl

@[simp]
theorem hasCycleOfLength_iff {G : SimpleGraph V} {k : ℕ} :
    HasCycleOfLength G k ↔ 3 ≤ k ∧ cycleGraph k ⊑ G := by rfl

/-- `G` contains a simple cycle of length `k` if and only if `G` admits a closed cycle walk
`c : G.Walk v v` of length `k`. -/
theorem hasCycleOfLength_iff_exists_isCycle {G : SimpleGraph V} {k : ℕ} :
    HasCycleOfLength G k ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k := by
  rw [hasCycleOfLength_iff]
  constructor
  · rintro ⟨hk, hsub⟩
    exact (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hsub
  · rintro ⟨v, c, hc, rfl⟩
    have h3 : 3 ≤ c.length := hc.three_le_length
    exact ⟨h3, (SimpleGraph.cycleGraph_isContained_iff (by omega)).mpr ⟨v, c, hc, rfl⟩⟩

/-- `G` contains a simple cycle of length `k` if and only if `G` has an unoriented `SimpleCycle`
of length `k`. -/
theorem hasCycleOfLength_iff_exists_simpleCycle {G : SimpleGraph V} {k : ℕ} :
    HasCycleOfLength G k ↔ ∃ γ : G.SimpleCycle, γ.length = k := by
  rw [hasCycleOfLength_iff_exists_isCycle]
  constructor
  · rintro ⟨v, c, hc, rfl⟩
    exact ⟨SimpleCycle.ofWalk c hc, SimpleCycle.length_ofWalk c hc⟩
  · rintro ⟨γ, rfl⟩
    obtain ⟨v, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    exact ⟨v, c, hc, (SimpleCycle.length_ofWalk c hc).symm⟩

/-- Every simple cycle length in a finite graph is bounded above by the number of vertices. -/
theorem HasCycleOfLength.card_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasCycleOfLength G k) : k ≤ Fintype.card V := by
  obtain ⟨γ, rfl⟩ := hasCycleOfLength_iff_exists_simpleCycle.mp h
  exact γ.length_le_card

/-- Graph isomorphisms preserve and reflect `HasCycleOfLength`. -/
theorem hasCycleOfLength_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : HasCycleOfLength G k ↔ HasCycleOfLength H k := by
  rw [hasCycleOfLength_iff, hasCycleOfLength_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.toCopy.comp f⟩, fun ⟨f⟩ ↦ ⟨e.symm.toCopy.comp f⟩⟩

/-- The odd-double cycle property for a graph `G`: there exists an odd integer `k` such that `G`
contains both `C_k` and `C_{2k}`. -/
def HasOddCycleAndDouble (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, Odd k ∧ HasCycleOfLength G k ∧ HasCycleOfLength G (2 * k)

lemma hasOddCycleAndDouble_def (G : SimpleGraph V) :
    HasOddCycleAndDouble G =
      (∃ k : ℕ, Odd k ∧ HasCycleOfLength G k ∧ HasCycleOfLength G (2 * k)) := by rfl

@[simp]
theorem hasOddCycleAndDouble_iff {G : SimpleGraph V} :
    HasOddCycleAndDouble G ↔
      ∃ k : ℕ, Odd k ∧ HasCycleOfLength G k ∧ HasCycleOfLength G (2 * k) := by rfl

/-- Graph isomorphisms preserve and reflect `HasOddCycleAndDouble`. -/
theorem hasOddCycleAndDouble_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasOddCycleAndDouble G ↔ HasOddCycleAndDouble H := by
  simp only [hasOddCycleAndDouble_iff, hasCycleOfLength_iff_of_iso e]

end CycleContainment

/-! ### 4. The Ten-Vertex Counterexample Graph, Neighborhoods, and Permutations -/

section TenVertexGraph

/-- The `11`-edge finset of the ten-vertex counterexample graph on `Fin 10`, where `0, ..., 9`
correspond to `1, ..., 10` via `v ↦ v + 1`:
`{12, 1 10, 24, 34, 36, 45, 57, 5 10, 6 10, 79, 8 10}`. -/
@[expose]
def tenVertexEdges : Finset (Sym2 (Fin 10)) :=
  {s(0, 1), s(0, 9), s(1, 3), s(2, 3), s(2, 5), s(3, 4),
    s(4, 6), s(4, 9), s(5, 9), s(6, 8), s(7, 9)}

lemma tenVertexEdges_def :
    tenVertexEdges =
      {s(0, 1), s(0, 9), s(1, 3), s(2, 3), s(2, 5), s(3, 4),
        s(4, 6), s(4, 9), s(5, 9), s(6, 8), s(7, 9)} := rfl

/-- The ten-vertex simple graph `G` on `Fin 10` defined by `tenVertexEdges`. -/
@[expose]
def tenVertexGraph : SimpleGraph (Fin 10) where
  Adj u v := s(u, v) ∈ tenVertexEdges
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun v h ↦ (by decide : ∀ x : Fin 10, s(x, x) ∉ tenVertexEdges) v h⟩

@[simp, grind =]
theorem tenVertexGraph_adj_iff (u v : Fin 10) :
    tenVertexGraph.Adj u v ↔ s(u, v) ∈ tenVertexEdges := Iff.rfl

/-- Decidable adjacency instance for `tenVertexGraph`. -/
instance instDecidableRelTenVertexGraphAdj : DecidableRel tenVertexGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ tenVertexEdges))

/-- The edge finset of `tenVertexGraph` coincides with `tenVertexEdges`. -/
theorem edgeFinset_tenVertexGraph : tenVertexGraph.edgeFinset = tenVertexEdges := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp

/-- The ten-vertex counterexample graph has `11` edges. -/
theorem card_edgeFinset_tenVertexGraph : tenVertexGraph.edgeFinset.card = 11 := by
  rw [edgeFinset_tenVertexGraph]
  decide

/-- The `11`-edge finset in `1`-based vertex labels `{1, ..., 10}`:
`{12, 1 10, 24, 34, 36, 45, 57, 5 10, 6 10, 79, 8 10}`. -/
@[expose]
def tenVertexEdgesNat : Finset (Sym2 ℕ) :=
  {s(1, 2), s(1, 10), s(2, 4), s(3, 4), s(3, 6), s(4, 5),
    s(5, 7), s(5, 10), s(6, 10), s(7, 9), s(8, 10)}

/-- The ten-vertex counterexample graph stated directly on the `1`-based vertex set
`Finset.Icc (1 : ℕ) 10` (`{1, ..., 10}`). -/
@[expose]
def tenVertexGraphIcc : SimpleGraph (Finset.Icc (1 : ℕ) 10) where
  Adj u v := s((u : ℕ), (v : ℕ)) ∈ tenVertexEdgesNat
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun ⟨v, hv⟩ h ↦ by
    have hdiag : ∀ e ∈ tenVertexEdgesNat, ¬ e.IsDiag := by decide
    exact hdiag _ h (Sym2.mk_isDiag_iff.mpr rfl)⟩

@[simp, grind =]
theorem tenVertexGraphIcc_adj_iff (u v : Finset.Icc (1 : ℕ) 10) :
    tenVertexGraphIcc.Adj u v ↔ s((u : ℕ), (v : ℕ)) ∈ tenVertexEdgesNat := Iff.rfl

/-- Decidable adjacency instance for `tenVertexGraphIcc`. -/
instance instDecidableRelTenVertexGraphIccAdj : DecidableRel tenVertexGraphIcc.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s((u : ℕ), (v : ℕ)) ∈ tenVertexEdgesNat))

/-- The canonical bijection `i ↦ i + 1` between `Fin 10` (`{0, ..., 9}`) and
`Finset.Icc (1 : ℕ) 10` (`{1, ..., 10}`). -/
def finTenEquivIcc : Fin 10 ≃ Finset.Icc (1 : ℕ) 10 where
  toFun i := ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun u := ⟨u.1 - 1, by have hu := Finset.mem_Icc.mp u.2; omega⟩
  left_inv i := by ext; simp
  right_inv u := by
    have hu := Finset.mem_Icc.mp u.2
    ext; dsimp; omega

@[simp]
theorem coe_finTenEquivIcc_apply (i : Fin 10) : ((finTenEquivIcc i : Finset.Icc 1 10) : ℕ) =
    i.1 + 1 := by rfl

/-- Explicit graph isomorphism between `tenVertexGraph` on `Fin 10` and `tenVertexGraphIcc` on
`{1, ..., 10}`. -/
def tenVertexGraphIsoIcc : tenVertexGraph ≃g tenVertexGraphIcc where
  toEquiv := finTenEquivIcc
  map_rel_iff' := by
    intro i j
    change s(i.1 + 1, j.1 + 1) ∈ tenVertexEdgesNat ↔ s(i, j) ∈ tenVertexEdges
    revert i j
    decide

/-- Open neighborhood of vertex `0` (vertex `1` in `{1, ..., 10}`): `{1, 9}` (`{2, 10}`). -/
theorem neighborFinset_tenVertexGraph_0 : tenVertexGraph.neighborFinset 0 = {1, 9} := by
  decide

/-- Open neighborhood of vertex `1` (vertex `2` in `{1, ..., 10}`): `{0, 3}` (`{1, 4}`). -/
theorem neighborFinset_tenVertexGraph_1 : tenVertexGraph.neighborFinset 1 = {0, 3} := by
  decide

/-- Open neighborhood of vertex `2` (vertex `3` in `{1, ..., 10}`): `{3, 5}` (`{4, 6}`). -/
theorem neighborFinset_tenVertexGraph_2 : tenVertexGraph.neighborFinset 2 = {3, 5} := by
  decide

/-- Open neighborhood of vertex `3` (vertex `4` in `{1, ..., 10}`): `{1, 2, 4}` (`{2, 3, 5}`). -/
theorem neighborFinset_tenVertexGraph_3 : tenVertexGraph.neighborFinset 3 = {1, 2, 4} := by
  decide

/-- Open neighborhood of vertex `4` (vertex `5` in `{1, ..., 10}`): `{3, 6, 9}` (`{4, 7, 10}`). -/
theorem neighborFinset_tenVertexGraph_4 : tenVertexGraph.neighborFinset 4 = {3, 6, 9} := by
  decide

/-- Open neighborhood of vertex `5` (vertex `6` in `{1, ..., 10}`): `{2, 9}` (`{3, 10}`). -/
theorem neighborFinset_tenVertexGraph_5 : tenVertexGraph.neighborFinset 5 = {2, 9} := by
  decide

/-- Open neighborhood of vertex `6` (vertex `7` in `{1, ..., 10}`): `{4, 8}` (`{5, 9}`). -/
theorem neighborFinset_tenVertexGraph_6 : tenVertexGraph.neighborFinset 6 = {4, 8} := by
  decide

/-- Open neighborhood of vertex `7` (vertex `8` in `{1, ..., 10}`): `{9}` (`{10}`). -/
theorem neighborFinset_tenVertexGraph_7 : tenVertexGraph.neighborFinset 7 = {9} := by
  decide

/-- Open neighborhood of vertex `8` (vertex `9` in `{1, ..., 10}`): `{6}` (`{7}`). -/
theorem neighborFinset_tenVertexGraph_8 : tenVertexGraph.neighborFinset 8 = {6} := by
  decide

/-- Open neighborhood of vertex `9` (vertex `10` in `{1, ..., 10}`): `{0, 4, 5, 7}`
(`{1, 5, 6, 8}`). -/
theorem neighborFinset_tenVertexGraph_9 : tenVertexGraph.neighborFinset 9 = {0, 4, 5, 7} := by
  decide

/-- Vertex `7` (`8` in `{1, ..., 10}`) has degree `1`. -/
theorem degree_tenVertexGraph_7 : tenVertexGraph.degree 7 = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_tenVertexGraph_7, Finset.card_singleton]

/-- Vertex `8` (`9` in `{1, ..., 10}`) has degree `1`. -/
theorem degree_tenVertexGraph_8 : tenVertexGraph.degree 8 = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_tenVertexGraph_8, Finset.card_singleton]

/-- The transposition `α` on `Fin 10` swapping `0` and `5` (`(1 6)` on `{1, ..., 10}`). -/
@[expose]
def alphaPerm : Equiv.Perm (Fin 10) :=
  Equiv.swap 0 5

lemma alphaPerm_def : alphaPerm = Equiv.swap (0 : Fin 10) 5 := rfl

@[simp, grind =]
theorem alphaPerm_apply (v : Fin 10) : alphaPerm v = Equiv.swap (0 : Fin 10) 5 v := rfl

/-- The transposition `β` on `Fin 10` swapping `1` and `2` (`(2 3)` on `{1, ..., 10}`). -/
@[expose]
def betaPerm : Equiv.Perm (Fin 10) :=
  Equiv.swap 1 2

lemma betaPerm_def : betaPerm = Equiv.swap (1 : Fin 10) 2 := rfl

@[simp, grind =]
theorem betaPerm_apply (v : Fin 10) : betaPerm v = Equiv.swap (1 : Fin 10) 2 v := rfl

end TenVertexGraph

end Papers.arxiv_2608_15281
