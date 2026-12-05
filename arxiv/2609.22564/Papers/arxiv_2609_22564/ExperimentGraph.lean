module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, "Generating Dicke State
   Graphs", arXiv:2609.22564 (v1), https://arxiv.org/abs/2609.22564. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import TauCeti.Combinatorics.Graph.EdgeEnds
public import TauCeti.Combinatorics.Graph.Matching.Basic

/-!
# Photonic Experiment Graphs, Coincidences, and Excitation Accounting

This module formalizes the foundational framework of photonic quantum experiment graphs:
1. Emitted arm photon modes (`PhotonMode`) and a constructor `graphOfEndpoints` for multigraphs
   from endpoint pairs.
2. Loopless multigraph experiment graphs with half-edge photon mode colorings (`ExperimentGraph`),
   excited arm sets $R(e)$ (`excitedArms`), crystal excitation yields $\rho(e)$
   (`excitationYield`), and single-excitation and excitation-balanced setup predicates
   (`IsSingleExcitation`, `IsExcitationBalanced`).
3. Coincidences (`Coincidence`), unique feeding crystals (`feedingCrystal`), registered excitation
   sets $\sigma(M)$ (`registeredSet`), Boolean bitstrings (`registeredBits`, `registeredWord`),
   pattern multiplicities $\mu(x)$ (`multiplicity`), and post-selected quantum states
   $|\psi_G\rangle$ (`postSelectedState`).
4. Disjointness of excited arms across a coincidence (`pairwiseDisjoint_excitedArms`), additive
   excitation accounting (`ncard_registeredSet_eq_sum_excitationYield`,
   `wordWeight_registeredWord_eq_sum_excitationYield`), mode-number parity
   (`even_ncard_vertexSet_of_nonempty_coincidence`, `isEmpty_coincidence_of_odd_ncard`), and the
   single-excitation ceiling and equality characterization (`ncard_registeredSet_le`,
   `forall_ncard_registeredSet_eq_iff`, `two_mul_le_of_wordWeight_eq`), proved in Lean with
   standard axioms.

## Main declarations

- `Papers.arxiv_2609_22564.PhotonMode`, `Papers.arxiv_2609_22564.PhotonMode.toBool`:
  ground-state and excited-state half-edge photon modes and their Boolean indicator.
- `Papers.arxiv_2609_22564.graphOfEndpoints`: multigraph constructed from an endpoint pair map.
- `Papers.arxiv_2609_22564.ExperimentGraph`: loopless multigraph equipped with a half-edge
  photon mode coloring vanishing outside incident arms.
- `Papers.arxiv_2609_22564.ExperimentGraph.excitedArms`,
  `Papers.arxiv_2609_22564.ExperimentGraph.excitationYield`,
  `Papers.arxiv_2609_22564.ExperimentGraph.IsSingleExcitation`,
  `Papers.arxiv_2609_22564.ExperimentGraph.IsExcitationBalanced`: excited arm sets, crystal
  excitation yields, and single-excitation / excitation-balanced conditions.
- `Papers.arxiv_2609_22564.ExperimentGraph.Coincidence`,
  `Papers.arxiv_2609_22564.ExperimentGraph.feedingCrystal`,
  `Papers.arxiv_2609_22564.ExperimentGraph.registeredSet`,
  `Papers.arxiv_2609_22564.ExperimentGraph.registeredBits`,
  `Papers.arxiv_2609_22564.ExperimentGraph.registeredWord`,
  `Papers.arxiv_2609_22564.ExperimentGraph.multiplicity`,
  `Papers.arxiv_2609_22564.ExperimentGraph.postSelectedState`: coincidences, registered basis
  states, pattern multiplicities, and post-selected states.
- `Papers.arxiv_2609_22564.ExperimentGraph.ncard_registeredSet_eq_sum_excitationYield`,
  `Papers.arxiv_2609_22564.ExperimentGraph.even_ncard_vertexSet_of_nonempty_coincidence`,
  `Papers.arxiv_2609_22564.ExperimentGraph.IsSingleExcitation.ncard_registeredSet_le`,
  `Papers.arxiv_2609_22564.ExperimentGraph.IsSingleExcitation.forall_ncard_registeredSet_eq_iff`,
  `Papers.arxiv_2609_22564.ExperimentGraph.IsSingleExcitation.two_mul_le_of_wordWeight_eq`:
  excitation accounting, mode-number parity, and single-excitation ceiling theorems.

## Source correspondence

- `main.tex` (`arXiv:2609.22564v1`, Section 2,
  ):
  - : `PhotonMode`, `ExperimentGraph`, `ExperimentGraph.excitedArms`,
    `ExperimentGraph.excitationYield`, `ExperimentGraph.IsSingleExcitation`,
    `ExperimentGraph.IsExcitationBalanced`
  - : `ExperimentGraph.Coincidence`, `ExperimentGraph.feedingCrystal`,
    `ExperimentGraph.registeredSet`, `ExperimentGraph.registeredBits`,
    `ExperimentGraph.registeredWord`, `ExperimentGraph.multiplicity`,
    `ExperimentGraph.postSelectedState`, `ExperimentGraph.postSelectedState_eq_sum_multiplicity`
  - : `ExperimentGraph.pairwiseDisjoint_excitedArms`,
    `ExperimentGraph.ncard_registeredSet_eq_sum_excitationYield`,
    `ExperimentGraph.wordWeight_registeredWord_eq_sum_excitationYield`
  - : `ExperimentGraph.ncard_vertexSet_eq_two_mul_ncard_coincidence`,
    `ExperimentGraph.even_ncard_vertexSet_of_nonempty_coincidence`,
    `ExperimentGraph.isEmpty_coincidence_of_odd_ncard`,
    `ExperimentGraph.IsSingleExcitation.ncard_registeredSet_le`,
    `ExperimentGraph.IsSingleExcitation.wordWeight_registeredWord_le`,
    `ExperimentGraph.IsSingleExcitation.forall_ncard_registeredSet_eq_iff`,
    `ExperimentGraph.IsSingleExcitation.forall_wordWeight_registeredWord_eq_iff`,
    `ExperimentGraph.IsSingleExcitation.two_mul_le_of_wordWeight_eq`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Graph

namespace Papers.arxiv_2609_22564

/-! ### Photon Modes and Multigraph Builder -/

/-- Emitted photon mode on a half-edge (arm) of a crystal: either the ground state $|0\rangle$
(blue) or the excited state $|1\rangle$ (red). -/
inductive PhotonMode : Type
  | ground
  | excited
  deriving DecidableEq

namespace PhotonMode

/-- Boolean indicator of a photon mode, mapping `ground` to `false` and `excited` to `true`. -/
def toBool : PhotonMode → Bool
  | .ground => false
  | .excited => true

/-- Equivalence between `PhotonMode` and `Bool`. -/
def equivBool : PhotonMode ≃ Bool where
  toFun := toBool
  invFun b := if b then .excited else .ground
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype PhotonMode :=
  Fintype.ofEquiv Bool equivBool.symm

/-- The Boolean indicator of `PhotonMode.ground` is `false`. -/
@[simp]
theorem toBool_ground : PhotonMode.ground.toBool = false :=
  rfl

/-- The Boolean indicator of `PhotonMode.excited` is `true`. -/
@[simp]
theorem toBool_excited : PhotonMode.excited.toBool = true :=
  rfl

/-- A photon mode has Boolean indicator `true` if and only if it is `PhotonMode.excited`. -/
@[simp]
theorem toBool_eq_true (c : PhotonMode) : c.toBool = true ↔ c = .excited := by
  cases c <;> simp

/-- A photon mode has Boolean indicator `false` if and only if it is `PhotonMode.ground`. -/
@[simp]
theorem toBool_eq_false (c : PhotonMode) : c.toBool = false ↔ c = .ground := by
  cases c <;> simp

end PhotonMode

/-- Construct a multigraph on vertex type `V` and edge identity type `E` from an endpoint map
`ends : E → V × V`, with all vertices and edges active and `IsLink e x y` given by
`s(x, y) = s((ends e).1, (ends e).2)`. -/
def graphOfEndpoints {V E : Type*} (ends : E → V × V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s((ends e).1, (ends e).2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h1 h2 := by
    have h := h1.trans h2.symm
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨(ends e).1, (ends e).2, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `graphOfEndpoints ends` is `Set.univ`. -/
@[simp]
theorem vertexSet_graphOfEndpoints {V E : Type*} (ends : E → V × V) :
    V(graphOfEndpoints ends) = Set.univ :=
  rfl

/-- The edge set of `graphOfEndpoints ends` is `Set.univ`. -/
@[simp]
theorem edgeSet_graphOfEndpoints {V E : Type*} (ends : E → V × V) :
    E(graphOfEndpoints ends) = Set.univ :=
  rfl

/-- Binary incidence in `graphOfEndpoints ends` holds if and only if the unordered endpoint pairs
coincide. -/
@[simp]
theorem graphOfEndpoints_isLink_iff {V E : Type*} (ends : E → V × V) (e : E) (x y : V) :
    (graphOfEndpoints ends).IsLink e x y ↔ s(x, y) = s((ends e).1, (ends e).2) :=
  Iff.rfl

/-- Unary incidence in `graphOfEndpoints ends` holds if and only if the vertex is one of the two
designated endpoints of the edge. -/
@[simp]
theorem graphOfEndpoints_inc_iff {V E : Type*} (ends : E → V × V) (e : E) (x : V) :
    (graphOfEndpoints ends).Inc e x ↔ x = (ends e).1 ∨ x = (ends e).2 := by
  simp only [Graph.Inc, graphOfEndpoints_isLink_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(ends e).2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(ends e).1, Or.inr ⟨rfl, rfl⟩⟩

/-- The multigraph `graphOfEndpoints ends` is loopless if and only if every edge has distinct
designated endpoints. -/
@[simp]
theorem graphOfEndpoints_loopless_iff {V E : Type*} (ends : E → V × V) :
    (graphOfEndpoints ends).Loopless ↔ ∀ e : E, (ends e).1 ≠ (ends e).2 := by
  rw [Graph.loopless_iff]
  simp only [Graph.IsLoopAt, graphOfEndpoints_isLink_iff, Sym2.eq_iff]
  constructor
  · intro h e he
    exact h e (ends e).1 (Or.inl ⟨rfl, he⟩)
  · rintro h e x (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact h e hx
    · exact h e hx.symm

/-! ### Experiment Graphs -/

/-- A photonic experiment graph consists of a loopless multigraph `graph` whose vertices represent
optical paths and whose edges represent SPDC crystals, together with a half-edge coloring `armColor`
assigning a `PhotonMode` (`ground` or `excited`) to each crystal-path pair, defaulting to `ground`
when the crystal is not incident to the path. -/
@[ext]
structure ExperimentGraph (V E : Type*) where
  /-- The underlying multigraph of optical paths and crystals. -/
  graph : Graph V E
  /-- Crystals have no self-loops on a single optical path. -/
  loopless : graph.Loopless
  /-- Half-edge coloring assigning the emitted photon mode to each `(crystal, path)` pair. -/
  armColor : E → V → PhotonMode
  /-- Non-incident `(crystal, path)` pairs carry the default `ground` mode. -/
  armColor_of_not_inc : ∀ e v, ¬graph.Inc e v → armColor e v = .ground

namespace ExperimentGraph

variable {V E : Type*}

private theorem isLink_ne (G : ExperimentGraph V E) {e : E} {u v : V}
    (huv : G.graph.IsLink e u v) : u ≠ v := by
  rintro rfl
  exact G.loopless.not_isLoopAt e u huv

/-- The set $R(e)$ of optical paths incident to crystal `e` into which `e` emits an excited
photon. -/
def excitedArms (G : ExperimentGraph V E) (e : E) : Set V :=
  {v | G.graph.Inc e v ∧ G.armColor e v = .excited}

/-- Membership characterization for `ExperimentGraph.excitedArms`. -/
@[simp]
theorem mem_excitedArms_iff (G : ExperimentGraph V E) (e : E) (v : V) :
    v ∈ G.excitedArms e ↔ G.graph.Inc e v ∧ G.armColor e v = .excited :=
  Iff.rfl

/-- Every excited arm of a crystal `e` is incident to `e`. -/
theorem excitedArms_subset_inc (G : ExperimentGraph V E) (e : E) :
    G.excitedArms e ⊆ {v | G.graph.Inc e v} :=
  fun _ hv ↦ hv.1

/-- A crystal outside `E(G.graph)` has no excited arms. -/
theorem excitedArms_eq_empty_of_notMem (G : ExperimentGraph V E) {e : E}
    (he : e ∉ E(G.graph)) : G.excitedArms e = ∅ := by
  ext v
  simp [he]

/-- Every crystal has finitely many excited arms (at most its two endpoints). -/
theorem finite_excitedArms (G : ExperimentGraph V E) (e : E) :
    (G.excitedArms e).Finite := by
  by_cases he : e ∈ E(G.graph)
  · obtain ⟨x, y, hxy⟩ := G.graph.exists_isLink_of_mem_edgeSet he
    refine ((Set.finite_singleton y).insert x).subset fun v hv ↦ ?_
    exact hv.1.eq_or_eq_of_isLink hxy
  · rw [G.excitedArms_eq_empty_of_notMem he]
    exact Set.finite_empty

/-- The excitation yield $\rho(e) = |R(e)|$ of a crystal `e`, counting how many of its arms emit
an excited photon. -/
noncomputable def excitationYield (G : ExperimentGraph V E) (e : E) : ℕ :=
  (G.excitedArms e).ncard

/-- Definitional expansion of `ExperimentGraph.excitationYield`. -/
theorem excitationYield_def (G : ExperimentGraph V E) (e : E) :
    G.excitationYield e = (G.excitedArms e).ncard :=
  rfl

/-- A crystal outside `E(G.graph)` has excitation yield `0`. -/
theorem excitationYield_eq_zero_of_notMem (G : ExperimentGraph V E) {e : E}
    (he : e ∉ E(G.graph)) : G.excitationYield e = 0 := by
  rw [excitationYield_def, G.excitedArms_eq_empty_of_notMem he, Set.ncard_empty]

/-- Every crystal has excitation yield at most `2`. -/
theorem excitationYield_le_two (G : ExperimentGraph V E) (e : E) :
    G.excitationYield e ≤ 2 := by
  by_cases he : e ∈ E(G.graph)
  · obtain ⟨x, y, hxy⟩ := G.graph.exists_isLink_of_mem_edgeSet he
    have hsub : G.excitedArms e ⊆ ({x, y} : Set V) := fun v hv ↦ hv.1.eq_or_eq_of_isLink hxy
    have hfin : ({x, y} : Set V).Finite := (Set.finite_singleton y).insert x
    have hpair : ({x, y} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
    rw [excitationYield_def]
    exact (Set.ncard_le_ncard hsub hfin).trans hpair
  · rw [G.excitationYield_eq_zero_of_notMem he]
    exact Nat.zero_le 2

/-- An experiment graph is single-excitation if every active crystal has excitation yield at most
`1`. -/
def IsSingleExcitation (G : ExperimentGraph V E) : Prop :=
  ∀ e ∈ E(G.graph), G.excitationYield e ≤ 1

/-- Definitional expansion of `ExperimentGraph.IsSingleExcitation`. -/
theorem isSingleExcitation_def (G : ExperimentGraph V E) :
    G.IsSingleExcitation ↔ ∀ e ∈ E(G.graph), G.excitationYield e ≤ 1 :=
  Iff.rfl

/-- An experiment graph is single-excitation if and only if no crystal emits excited photons into
both of its endpoints. -/
theorem isSingleExcitation_iff_not_both_excited (G : ExperimentGraph V E) :
    G.IsSingleExcitation ↔
      ∀ e u v, G.graph.IsLink e u v →
        ¬(G.armColor e u = .excited ∧ G.armColor e v = .excited) := by
  constructor
  · intro h e u v huv ⟨hu, hv⟩
    have huv_ne : u ≠ v := G.isLink_ne huv
    have hsub : ({u, v} : Set V) ⊆ G.excitedArms e := by
      rintro w (rfl | rfl)
      · exact ⟨huv.inc_left, hu⟩
      · exact ⟨huv.inc_right, hv⟩
    have hle : ({u, v} : Set V).ncard ≤ (G.excitedArms e).ncard :=
      Set.ncard_le_ncard hsub (G.finite_excitedArms e)
    rw [Set.ncard_pair huv_ne, ← excitationYield_def] at hle
    exact absurd (hle.trans (h e huv.edge_mem)) (by decide)
  · intro h e he
    rw [excitationYield_def, Set.ncard_le_one (G.finite_excitedArms e)]
    intro u hu v hv
    obtain ⟨w, huw⟩ := hu.1
    rcases hv.1.eq_or_eq_of_isLink huw with rfl | rfl
    · rfl
    · exact False.elim (h e u v huw ⟨hu.2, hv.2⟩)

/-- An experiment graph is excitation-balanced if every active crystal has excitation yield equal
to `1`. -/
def IsExcitationBalanced (G : ExperimentGraph V E) : Prop :=
  ∀ e ∈ E(G.graph), G.excitationYield e = 1

/-- Definitional expansion of `ExperimentGraph.IsExcitationBalanced`. -/
theorem isExcitationBalanced_def (G : ExperimentGraph V E) :
    G.IsExcitationBalanced ↔ ∀ e ∈ E(G.graph), G.excitationYield e = 1 :=
  Iff.rfl

/-- An experiment graph is excitation-balanced if and only if every crystal emits an excited photon
into one endpoint and a ground-state photon into the other. -/
theorem isExcitationBalanced_iff (G : ExperimentGraph V E) :
    G.IsExcitationBalanced ↔
      ∀ e u v, G.graph.IsLink e u v →
        Xor (G.armColor e u = .excited) (G.armColor e v = .excited) := by
  constructor
  · intro h e u v huv
    have huv_ne : u ≠ v := G.isLink_ne huv
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (h e huv.edge_mem)
    have hwu : w ∈ G.excitedArms e := by rw [hw]; exact Set.mem_singleton w
    rcases hwu.1.eq_or_eq_of_isLink huv with rfl | rfl
    · refine Or.inl ⟨hwu.2, fun hv ↦ huv_ne ?_⟩
      have hvmem : v ∈ G.excitedArms e := ⟨huv.inc_right, hv⟩
      rw [hw, Set.mem_singleton_iff] at hvmem
      exact hvmem.symm
    · refine Or.inr ⟨hwu.2, fun hu ↦ huv_ne ?_⟩
      have humem : u ∈ G.excitedArms e := ⟨huv.inc_left, hu⟩
      rw [hw, Set.mem_singleton_iff] at humem
      exact humem
  · intro h e he
    obtain ⟨u, v, huv⟩ := G.graph.exists_isLink_of_mem_edgeSet he
    have hset : ∀ x, x ∈ G.excitedArms e ↔
        (x = u ∧ G.armColor e u = .excited) ∨ (x = v ∧ G.armColor e v = .excited) := by
      intro x
      rw [mem_excitedArms_iff]
      constructor
      · rintro ⟨hx, hxc⟩
        rcases hx.eq_or_eq_of_isLink huv with rfl | rfl
        · exact Or.inl ⟨rfl, hxc⟩
        · exact Or.inr ⟨rfl, hxc⟩
      · rintro (⟨rfl, huc⟩ | ⟨rfl, hvc⟩)
        · exact ⟨huv.inc_left, huc⟩
        · exact ⟨huv.inc_right, hvc⟩
    rw [excitationYield_def, Set.ncard_eq_one]
    rcases h e u v huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · refine ⟨u, Set.ext fun x ↦ ?_⟩
      rw [hset x, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨rfl, hvc⟩)
        · rfl
        · exact False.elim (hv hvc)
      · rintro rfl
        exact Or.inl ⟨rfl, hu⟩
    · refine ⟨v, Set.ext fun x ↦ ?_⟩
      rw [hset x, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl, huc⟩ | ⟨rfl, -⟩)
        · exact False.elim (hu huc)
        · rfl
      · rintro rfl
        exact Or.inr ⟨rfl, hv⟩

/-- An experiment graph is excitation-balanced if and only if every crystal assigns distinct
photon modes to its two endpoints. -/
theorem isExcitationBalanced_iff_armColor_ne (G : ExperimentGraph V E) :
    G.IsExcitationBalanced ↔
      ∀ e u v, G.graph.IsLink e u v → G.armColor e u ≠ G.armColor e v := by
  rw [isExcitationBalanced_iff]
  refine forall₃_congr fun e u v ↦ imp_congr_right fun _ ↦ ?_
  cases h1 : G.armColor e u <;> cases h2 : G.armColor e v <;> simp [Xor]

/-- Every excitation-balanced experiment graph is single-excitation. -/
theorem IsExcitationBalanced.isSingleExcitation {G : ExperimentGraph V E}
    (hbal : G.IsExcitationBalanced) : G.IsSingleExcitation :=
  fun e he ↦ (hbal e he).le

/-! ### Coincidences and Registered Basis States -/

/-- A coincidence of an experiment graph is a perfect matching of its underlying multigraph. -/
abbrev Coincidence (G : ExperimentGraph V E) : Type _ :=
  {M : Set E(G.graph) // G.graph.IsPerfectMatching M}

/-- Fintype instance on coincidences of an experiment graph with finitely many crystals. -/
noncomputable instance instFintypeCoincidence (G : ExperimentGraph V E)
    [Fintype E] : Fintype G.Coincidence := by
  classical
  exact inferInstance

/-- Decidable equality on coincidences of an experiment graph. -/
noncomputable instance instDecidableEqCoincidence (G : ExperimentGraph V E) :
    DecidableEq G.Coincidence := by
  classical
  exact inferInstance

/-- The matching property extracted from a coincidence `M`. -/
theorem Coincidence.isMatching {G : ExperimentGraph V E} (M : G.Coincidence) :
    G.graph.IsMatching M.1 :=
  (Graph.isPerfectMatching_def.mp M.2).1

/-- Every active optical path is incident to some crystal in a coincidence `M`. -/
theorem Coincidence.exists_inc {G : ExperimentGraph V E} (M : G.Coincidence)
    (v : V(G.graph)) : ∃ e ∈ M.1, G.graph.Inc e.1 v.1 :=
  (Graph.isPerfectMatching_def.mp M.2).2 v

/-- The unique crystal in coincidence `M` incident to optical path `v`. -/
noncomputable def feedingCrystal (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) : E(G.graph) :=
  (M.2.existsUnique_inc v).exists.choose

/-- The feeding crystal of `v` in coincidence `M` belongs to `M`. -/
theorem feedingCrystal_mem (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) : G.feedingCrystal M v ∈ M.1 :=
  (M.2.existsUnique_inc v).exists.choose_spec.1

/-- The feeding crystal of `v` in coincidence `M` is incident to `v`. -/
theorem inc_feedingCrystal (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) : G.graph.Inc (G.feedingCrystal M v).1 v.1 :=
  (M.2.existsUnique_inc v).exists.choose_spec.2

/-- Any crystal in coincidence `M` incident to `v` equals `G.feedingCrystal M v`. -/
theorem eq_feedingCrystal_of_inc (G : ExperimentGraph V E) (M : G.Coincidence)
    {e : E(G.graph)} {v : V(G.graph)} (he : e ∈ M.1) (hev : G.graph.Inc e.1 v.1) :
    e = G.feedingCrystal M v :=
  M.isMatching.eq_of_inc he (G.feedingCrystal_mem M v) hev (G.inc_feedingCrystal M v)

/-- The set $\sigma(M) = \bigsqcup_{e \in M} R(e)$ of optical paths registering an excited photon in
coincidence `M`. -/
def registeredSet (G : ExperimentGraph V E) (M : G.Coincidence) : Set V :=
  {v | ∃ e ∈ M.1, v ∈ G.excitedArms e.1}

/-- Membership characterization for `ExperimentGraph.registeredSet`. -/
@[simp]
theorem mem_registeredSet_iff (G : ExperimentGraph V E) (M : G.Coincidence) (v : V) :
    v ∈ G.registeredSet M ↔ ∃ e ∈ M.1, v ∈ G.excitedArms e.1 :=
  Iff.rfl

/-- Every path in `G.registeredSet M` is an actual vertex of `G.graph`. -/
theorem registeredSet_subset_vertexSet (G : ExperimentGraph V E) (M : G.Coincidence) :
    G.registeredSet M ⊆ V(G.graph) := by
  rintro v ⟨e, -, hv⟩
  exact hv.1.vertex_mem

/-- An actual optical path belongs to `G.registeredSet M` if and only if its feeding crystal in
`M` emits an excited photon into it. -/
theorem mem_registeredSet_iff_feedingCrystal (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) :
    v.1 ∈ G.registeredSet M ↔ G.armColor (G.feedingCrystal M v).1 v.1 = .excited := by
  constructor
  · rintro ⟨e, he, hv⟩
    rw [← G.eq_feedingCrystal_of_inc M he hv.1]
    exact hv.2
  · intro hv
    exact ⟨G.feedingCrystal M v, G.feedingCrystal_mem M v, G.inc_feedingCrystal M v, hv⟩

/-- The Boolean photon-detection bit registered at optical path `v` in coincidence `M`. -/
noncomputable def registeredBits (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) : Bool := by
  classical
  exact decide (v.1 ∈ G.registeredSet M)

/-- The Boolean bit registered at `v` in `M` is `true` if and only if `v` lies in
`G.registeredSet M`. -/
@[simp]
theorem registeredBits_eq_true_iff (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) :
    G.registeredBits M v = true ↔ v.1 ∈ G.registeredSet M := by
  classical
  simp [registeredBits]

/-- The Boolean bit registered at `v` in `M` is `false` if and only if `v` does not lie in
`G.registeredSet M`. -/
@[simp]
theorem registeredBits_eq_false_iff (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) :
    G.registeredBits M v = false ↔ v.1 ∉ G.registeredSet M := by
  rw [Bool.eq_false_iff, ne_eq, G.registeredBits_eq_true_iff]

/-- The Boolean bit registered at `v` in `M` equals the Boolean mode emitted into `v` by its
feeding crystal. -/
theorem registeredBits_eq_armColor_feedingCrystal (G : ExperimentGraph V E) (M : G.Coincidence)
    (v : V(G.graph)) :
    G.registeredBits M v = (G.armColor (G.feedingCrystal M v).1 v.1).toBool := by
  rw [Bool.eq_iff_iff, G.registeredBits_eq_true_iff, G.mem_registeredSet_iff_feedingCrystal,
    PhotonMode.toBool_eq_true]

/-- The length-`n` computational-basis bitstring registered by coincidence `M` under a vertex
enumeration `eV : V(G.graph) ≃ Fin n`. -/
noncomputable def registeredWord (G : ExperimentGraph V E) {n : ℕ}
    (eV : V(G.graph) ≃ Fin n) (M : G.Coincidence) : Fin n → Bool :=
  fun i ↦ G.registeredBits M (eV.symm i)

/-- Coordinate evaluation of `ExperimentGraph.registeredWord`. -/
@[simp, grind =]
theorem registeredWord_apply (G : ExperimentGraph V E) {n : ℕ}
    (eV : V(G.graph) ≃ Fin n) (M : G.Coincidence) (i : Fin n) :
    G.registeredWord eV M i = G.registeredBits M (eV.symm i) :=
  rfl

/-- Coordinate `i` of `G.registeredWord eV M` is `true` if and only if path `eV.symm i` lies in
`G.registeredSet M`. -/
theorem registeredWord_eq_true_iff (G : ExperimentGraph V E) {n : ℕ}
    (eV : V(G.graph) ≃ Fin n) (M : G.Coincidence) (i : Fin n) :
    G.registeredWord eV M i = true ↔ (eV.symm i).1 ∈ G.registeredSet M :=
  G.registeredBits_eq_true_iff M (eV.symm i)

/-- Coordinate `i` of `G.registeredWord eV M` equals the Boolean mode emitted into `eV.symm i` by
its feeding crystal. -/
theorem registeredWord_eq_armColor_feedingCrystal (G : ExperimentGraph V E) {n : ℕ}
    (eV : V(G.graph) ≃ Fin n) (M : G.Coincidence) (i : Fin n) :
    G.registeredWord eV M i =
      (G.armColor (G.feedingCrystal M (eV.symm i)).1 (eV.symm i).1).toBool :=
  G.registeredBits_eq_armColor_feedingCrystal M (eV.symm i)

/-- The multiplicity $\mu(x) = |\sigma^{-1}(x)|$ counting how many coincidences register the
bitstring `x : Fin n → Bool`. -/
noncomputable def multiplicity (G : ExperimentGraph V E) [Fintype E]
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) (x : Fin n → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun M : G.Coincidence ↦ G.registeredWord eV M = x).card

/-- Definitional characterization of `ExperimentGraph.multiplicity`. -/
theorem multiplicity_def (G : ExperimentGraph V E) [Fintype E]
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) (x : Fin n → Bool) :
    G.multiplicity eV x =
      (Finset.univ.filter fun M : G.Coincidence ↦ G.registeredWord eV M = x).card := by
  classical
  simp [multiplicity]

/-- The unnormalized post-selected quantum state
$|\psi_G\rangle = \sum_{M \in \mathcal{PM}(G)} |\sigma(M)\rangle$ in `QubitSpace n`. -/
noncomputable def postSelectedState (G : ExperimentGraph V E) [Fintype E]
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) : QuantumInformation.QubitSpace n :=
  ∑ M : G.Coincidence, QuantumInformation.ket (G.registeredWord eV M)

/-- Definitional expansion of `ExperimentGraph.postSelectedState`. -/
theorem postSelectedState_def (G : ExperimentGraph V E) [Fintype E]
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) :
    G.postSelectedState eV =
      ∑ M : G.Coincidence, QuantumInformation.ket (G.registeredWord eV M) :=
  rfl

/-- Grouping coincidences by their registered bitstring expresses the post-selected state as
$\sum_{x} \mu(x) |x\rangle$. -/
theorem postSelectedState_eq_sum_multiplicity (G : ExperimentGraph V E) [Fintype E]
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) :
    G.postSelectedState eV =
      ∑ x : Fin n → Bool, (G.multiplicity eV x : ℂ) • QuantumInformation.ket x := by
  classical
  rw [postSelectedState, ← Finset.sum_fiberwise Finset.univ (G.registeredWord eV)
    (fun M ↦ QuantumInformation.ket (G.registeredWord eV M))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr :
      (∑ M ∈ Finset.univ.filter fun M : G.Coincidence ↦ G.registeredWord eV M = x,
        QuantumInformation.ket (G.registeredWord eV M)) =
      ∑ _ ∈ Finset.univ.filter fun M : G.Coincidence ↦ G.registeredWord eV M = x,
        QuantumInformation.ket x :=
    Finset.sum_congr rfl fun M hM ↦ by rw [(Finset.mem_filter.mp hM).2]
  rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, multiplicity]

private lemma sum_ofLp_eq {n : ℕ} (s : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (∑ y ∈ s, f y).ofLp x = ∑ y ∈ s, (f y).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih => simp only [Finset.sum_insert hy, WithLp.ofLp_add, Pi.add_apply, ih]

/-- Coordinate evaluation of the post-selected state at a computational basis bitstring `x`:
the `x`-amplitude of `G.postSelectedState eV` equals the multiplicity `G.multiplicity eV x`. -/
@[simp, grind =]
theorem postSelectedState_apply (G : ExperimentGraph V E) [Fintype E]
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) (x : Fin n → Bool) :
    (G.postSelectedState eV).ofLp x = (G.multiplicity eV x : ℂ) := by
  classical
  rw [G.postSelectedState_eq_sum_multiplicity eV, sum_ofLp_eq]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, QuantumInformation.ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### Excitation Accounting and Mode-Number Parity / Excitation Ceiling -/

/-- Distinct crystals in a coincidence have disjoint excited arm sets. -/
theorem disjoint_excitedArms_of_ne (G : ExperimentGraph V E) (M : G.Coincidence)
    {e f : E(G.graph)} (he : e ∈ M.1) (hf : f ∈ M.1) (hef : e ≠ f) :
    Disjoint (G.excitedArms e.1) (G.excitedArms f.1) := by
  rw [Set.disjoint_left]
  intro v hve hvf
  exact (Graph.isMatching_def.mp M.isMatching).2 e he f hf hef v ⟨hve.1, hvf.1⟩

/-- The excited arm sets of crystals in a coincidence `M` are pairwise disjoint. -/
theorem pairwiseDisjoint_excitedArms (G : ExperimentGraph V E) (M : G.Coincidence) :
    M.1.PairwiseDisjoint (fun e : E(G.graph) ↦ G.excitedArms e.1) :=
  fun _ he _ hf hef ↦ G.disjoint_excitedArms_of_ne M he hf hef

private theorem registeredWord_filter_card_eq_ncard (G : ExperimentGraph V E)
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) (M : G.Coincidence) :
    (Finset.univ.filter fun i ↦ G.registeredWord eV M i = true).card =
      (G.registeredSet M).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun i _ ↦ (eV.symm i).1) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    simpa [registeredWord] using hi.2
  · intro i j _ _ hij
    exact eV.symm.injective (Subtype.ext hij)
  · intro v hv
    refine ⟨eV ⟨v, G.registeredSet_subset_vertexSet M hv⟩, ?_, by simp⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [registeredWord] using hv⟩

/-- In any coincidence `M`, the cardinality of the registered excitation set equals the sum of the
excitation yields of the crystals in `M`. -/
theorem ncard_registeredSet_eq_sum_excitationYield (G : ExperimentGraph V E)
    [Finite V] [Finite E] (M : G.Coincidence) :
    (G.registeredSet M).ncard = ∑ e ∈ M.1.toFinite.toFinset, G.excitationYield e.1 := by
  classical
  let S : Finset E(G.graph) := M.1.toFinite.toFinset
  let A : E(G.graph) → Finset V := fun e ↦ (G.excitedArms e.1).toFinite.toFinset
  have hunion : (G.registeredSet M).toFinite.toFinset = S.biUnion A := by
    ext v
    simp [S, A, registeredSet]
  have hdisj : Set.PairwiseDisjoint (S : Set E(G.graph)) A := by
    intro e he f hf hef
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at he hf
    exact Finset.disjoint_coe.mp (by
      simpa [A] using G.disjoint_excitedArms_of_ne M he hf hef)
  have hreg : (G.registeredSet M).ncard = ((G.registeredSet M).toFinite.toFinset).card := by
    rw [← Set.ncard_coe_finset, (G.registeredSet M).toFinite.coe_toFinset]
  rw [hreg, hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [excitationYield_def, ← Set.ncard_coe_finset, (G.excitedArms e.1).toFinite.coe_toFinset]

/-- In any coincidence `M`, the Hamming weight of the registered bitstring equals the sum of the
excitation yields of the crystals in `M`. -/
theorem wordWeight_registeredWord_eq_sum_excitationYield (G : ExperimentGraph V E)
    [Finite V] [Finite E] {n : ℕ} (eV : V(G.graph) ≃ Fin n) (M : G.Coincidence) :
    (Finset.univ.filter fun i ↦ G.registeredWord eV M i = true).card =
      ∑ e ∈ M.1.toFinite.toFinset, G.excitationYield e.1 := by
  rw [G.registeredWord_filter_card_eq_ncard eV M, G.ncard_registeredSet_eq_sum_excitationYield M]

/-- Every coincidence partitions the vertex set into `|M|` pairs of endpoints, so `|V| = 2 * |M|`.
-/
theorem ncard_vertexSet_eq_two_mul_ncard_coincidence (G : ExperimentGraph V E)
    [Finite V] [Finite E] (M : G.Coincidence) :
    V(G.graph).ncard = 2 * M.1.ncard := by
  classical
  let S : Finset E(G.graph) := M.1.toFinite.toFinset
  let B : E(G.graph) → Finset V := fun e ↦ {v : V | G.graph.Inc e.1 v}.toFinite.toFinset
  have hunion : V(G.graph).toFinite.toFinset = S.biUnion B := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Set.mem_ofPred_eq, S, B]
    constructor
    · intro hv
      exact M.exists_inc ⟨v, hv⟩
    · rintro ⟨e, -, hev⟩
      exact hev.vertex_mem
  have hdisj : Set.PairwiseDisjoint (S : Set E(G.graph)) B := by
    intro e he f hf hef
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at he hf
    change Disjoint (B e) (B f)
    rw [Finset.disjoint_left]
    intro v hve hvf
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B] at hve hvf
    exact (Graph.isMatching_def.mp M.isMatching).2 e he f hf hef v ⟨hve, hvf⟩
  have hBcard : ∀ e ∈ S, (B e).card = 2 := by
    intro e _
    obtain ⟨x, y, hxy⟩ := G.graph.exists_isLink_of_mem_edgeSet e.2
    have hxy_ne : x ≠ y := G.isLink_ne hxy
    have hset : {v : V | G.graph.Inc e.1 v} = ({x, y} : Set V) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hv ↦ hv.eq_or_eq_of_isLink hxy,
        by rintro (rfl | rfl); exacts [hxy.inc_left, hxy.inc_right]⟩
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hset, Set.ncard_pair hxy_ne]
  have hVcard : V(G.graph).ncard = (V(G.graph).toFinite.toFinset).card := by
    rw [← Set.ncard_coe_finset, V(G.graph).toFinite.coe_toFinset]
  have hMcard : M.1.ncard = S.card := by
    rw [← Set.ncard_coe_finset, M.1.toFinite.coe_toFinset]
  rw [hVcard, hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hBcard, Finset.sum_const,
    smul_eq_mul, mul_comm, ← hMcard]

/-- If an experiment graph admits a coincidence, then its number of optical paths is even. -/
theorem even_ncard_vertexSet_of_nonempty_coincidence (G : ExperimentGraph V E)
    [Finite V] [Finite E] (hne : Nonempty G.Coincidence) :
    Even V(G.graph).ncard := by
  obtain ⟨M⟩ := hne
  exact ⟨M.1.ncard, by rw [G.ncard_vertexSet_eq_two_mul_ncard_coincidence M, two_mul]⟩

/-- If an experiment graph has an odd number of optical paths, it admits no coincidences. -/
theorem isEmpty_coincidence_of_odd_ncard (G : ExperimentGraph V E)
    [Finite V] [Finite E] (hodd : Odd V(G.graph).ncard) :
    IsEmpty G.Coincidence :=
  ⟨fun M ↦ (Nat.not_even_iff_odd.mpr hodd)
    (G.even_ncard_vertexSet_of_nonempty_coincidence ⟨M⟩)⟩

/-- In a single-excitation experiment graph, every coincidence registers at most `|V| / 2`
excitations. -/
theorem IsSingleExcitation.ncard_registeredSet_le {G : ExperimentGraph V E}
    [Finite V] [Finite E] (hsingle : G.IsSingleExcitation) (M : G.Coincidence) :
    (G.registeredSet M).ncard ≤ V(G.graph).ncard / 2 := by
  rw [G.ncard_registeredSet_eq_sum_excitationYield M,
    G.ncard_vertexSet_eq_two_mul_ncard_coincidence M, Nat.mul_div_right _ (by decide)]
  have hle : ∑ e ∈ M.1.toFinite.toFinset, G.excitationYield e.1 ≤
      ∑ _ ∈ M.1.toFinite.toFinset, 1 :=
    Finset.sum_le_sum fun e _ ↦ hsingle e.1 e.2
  rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset,
    M.1.toFinite.coe_toFinset] at hle
  exact hle

/-- In a single-excitation experiment graph, every registered bitstring has Hamming weight at most
`n / 2`. -/
theorem IsSingleExcitation.wordWeight_registeredWord_le {G : ExperimentGraph V E}
    [Finite V] [Finite E] (hsingle : G.IsSingleExcitation) {n : ℕ}
    (eV : V(G.graph) ≃ Fin n) (M : G.Coincidence) :
    (Finset.univ.filter fun i ↦ G.registeredWord eV M i = true).card ≤ n / 2 := by
  rw [G.registeredWord_filter_card_eq_ncard eV M]
  have hVn : V(G.graph).ncard = n := by
    rw [← Set.ncard_coe]
    simpa using Nat.card_congr eV
  rw [← hVn]
  exact hsingle.ncard_registeredSet_le M

private theorem IsSingleExcitation.ncard_registeredSet_eq_iff_forall_mem {G : ExperimentGraph V E}
    [Finite V] [Finite E] (hsingle : G.IsSingleExcitation) (M : G.Coincidence) :
    (G.registeredSet M).ncard = V(G.graph).ncard / 2 ↔
      ∀ e ∈ M.1, G.excitationYield e.1 = 1 := by
  rw [G.ncard_registeredSet_eq_sum_excitationYield M,
    G.ncard_vertexSet_eq_two_mul_ncard_coincidence M, Nat.mul_div_right _ (by decide)]
  have hM : M.1.ncard = ∑ _ ∈ M.1.toFinite.toFinset, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset,
      M.1.toFinite.coe_toFinset]
  rw [hM, Finset.sum_eq_sum_iff_of_le (fun e _ ↦ hsingle e.1 e.2)]
  simp

/-- In a single-excitation experiment graph, every coincidence registers `|V| / 2` excitations if
and only if every crystal used in some coincidence has excitation yield `1`. -/
theorem IsSingleExcitation.forall_ncard_registeredSet_eq_iff {G : ExperimentGraph V E}
    [Finite V] [Finite E] (hsingle : G.IsSingleExcitation) :
    (∀ M : G.Coincidence, (G.registeredSet M).ncard = V(G.graph).ncard / 2) ↔
      ∀ e : E(G.graph), (∃ M : G.Coincidence, e ∈ M.1) → G.excitationYield e.1 = 1 := by
  simp_rw [hsingle.ncard_registeredSet_eq_iff_forall_mem]
  constructor
  · rintro h e ⟨M, he⟩
    exact h M e he
  · intro h M e he
    exact h e ⟨M, he⟩

/-- Bitstring-weight form of the single-excitation ceiling equality characterization: every
coincidence registers Hamming weight `n / 2` if and only if every crystal appearing in some
coincidence has excitation yield `1`. -/
theorem IsSingleExcitation.forall_wordWeight_registeredWord_eq_iff {G : ExperimentGraph V E}
    [Finite V] [Finite E] (hsingle : G.IsSingleExcitation)
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) :
    (∀ M : G.Coincidence,
      (Finset.univ.filter fun i ↦ G.registeredWord eV M i = true).card = n / 2) ↔
      ∀ e : E(G.graph), (∃ M : G.Coincidence, e ∈ M.1) → G.excitationYield e.1 = 1 := by
  have hVn : V(G.graph).ncard = n := by
    rw [← Set.ncard_coe]
    simpa using Nat.card_congr eV
  simp_rw [G.registeredWord_filter_card_eq_ncard eV, ← hVn]
  exact hsingle.forall_ncard_registeredSet_eq_iff

/-- No single-excitation experiment graph registers excitation weight `k` in every coincidence on
fewer than `2 * k` optical paths. -/
theorem IsSingleExcitation.two_mul_le_of_wordWeight_eq {G : ExperimentGraph V E}
    [Finite V] [Finite E] (hsingle : G.IsSingleExcitation) (hne : Nonempty G.Coincidence)
    {n : ℕ} (eV : V(G.graph) ≃ Fin n) {k : ℕ}
    (hk : ∀ M : G.Coincidence,
      (Finset.univ.filter fun i ↦ G.registeredWord eV M i = true).card = k) :
    2 * k ≤ n := by
  obtain ⟨M⟩ := hne
  have hle : k ≤ n / 2 := hk M ▸ hsingle.wordWeight_registeredWord_le eV M
  exact (Nat.mul_le_mul_left 2 hle).trans (Nat.mul_div_le n 2)

end ExperimentGraph

/-! ### Benchmark Single-Crystal Example -/

/-- Canonical two-mode single-crystal experiment graph emitting $|1, 0\rangle$ across paths `0`
and `1`. -/
def singleCrystalPair : ExperimentGraph (Fin 2) Unit where
  graph := graphOfEndpoints fun _ ↦ (0, 1)
  loopless := (graphOfEndpoints_loopless_iff _).mpr fun _ ↦ by decide
  armColor _ v := if v = 0 then .excited else .ground
  armColor_of_not_inc e v hinc := by
    exfalso
    apply hinc
    rw [graphOfEndpoints_inc_iff]
    fin_cases v <;> simp

/-- The canonical two-mode single-crystal setup `singleCrystalPair` is excitation-balanced. -/
theorem singleCrystalPair_isExcitationBalanced : singleCrystalPair.IsExcitationBalanced := by
  rw [ExperimentGraph.isExcitationBalanced_iff_armColor_ne]
  intro e u v huv
  simp only [singleCrystalPair, graphOfEndpoints_isLink_iff, Sym2.eq_iff] at huv ⊢
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The canonical two-mode single-crystal setup `singleCrystalPair` admits a coincidence. -/
noncomputable def singleCrystalPairCoincidence : singleCrystalPair.Coincidence :=
  ⟨Set.univ, Graph.isPerfectMatching_def.mpr ⟨Graph.isMatching_def.mpr ⟨fun e _ x hloop ↦
      singleCrystalPair.loopless.not_isLoopAt e.1 x hloop,
    fun e _ f _ hef ↦ False.elim (hef (Subtype.ext (Subsingleton.elim e.1 f.1)))⟩,
    fun v ↦ ⟨⟨(), Set.mem_univ ()⟩, Set.mem_univ _, by
      rcases Fin.exists_fin_two.mp ⟨v.1, rfl⟩ with h0 | h1
      · simp [singleCrystalPair, h0]
      · simp [singleCrystalPair, h1]⟩⟩⟩

/-- Concrete non-vacuity witness: `singleCrystalPair` is single-excitation and admits a
coincidence registering Hamming weight `1` on `2` modes. -/
theorem singleCrystalPair_wordWeight_eq_one :
    (Finset.univ.filter fun i : Fin 2 ↦
      singleCrystalPair.registeredWord
        (Equiv.Set.univ (Fin 2) : V(singleCrystalPair.graph) ≃ Fin 2)
        singleCrystalPairCoincidence i = true).card = 1 := by
  let eV : V(singleCrystalPair.graph) ≃ Fin 2 := Equiv.Set.univ (Fin 2)
  have hsingle := singleCrystalPair_isExcitationBalanced.isSingleExcitation
  have hle : (Finset.univ.filter fun i : Fin 2 ↦
      singleCrystalPair.registeredWord eV singleCrystalPairCoincidence i = true).card ≤ 1 :=
    hsingle.wordWeight_registeredWord_le eV singleCrystalPairCoincidence
  have h0 : singleCrystalPair.registeredWord eV singleCrystalPairCoincidence 0 = true := by
    rw [ExperimentGraph.registeredWord_apply, ExperimentGraph.registeredBits_eq_true_iff]
    refine ⟨⟨(), Set.mem_univ ()⟩, Set.mem_univ _, ?_, rfl⟩
    dsimp only [singleCrystalPair]
    rw [graphOfEndpoints_inc_iff]
    exact Or.inl rfl
  have hge : 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦
      singleCrystalPair.registeredWord eV singleCrystalPairCoincidence i = true).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩⟩
  exact le_antisymm hle hge

end Papers.arxiv_2609_22564
