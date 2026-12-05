module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InternalPartition.Basic
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Init

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Lattice.Nat

/-!
# Majority C-Coloring of Graphs: Core Definitions and Basic Properties

This module formalizes the foundational definitions, internal-partition bridge, and basic
structural properties (`obs:basic` (i)–(iv)) from Csilla Bujtás, Magda Dettlaff, Hanna
Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- `IsMajorityCColoring`, `IsMajorityCKColoring`, `majorityCChromaticNum`, `IsMaxMajorityCColoring`:
  majority $C$-colorings, surjective $k$-colorings, the majority $C$-chromatic number
  $\overline{\chi}_{\geqslant}(G)$, and maximum majority $C$-colorings, with cardinality and
  rational threshold equivalences (`isMajorityCColoring_iff_card`,
  `isMajorityCColoring_iff_compl_le`, `isMajorityCColoring_iff_div_two_le`), isomorphism
  invariance, color-class lower bounds, existence of optimal colorings, and
  `hasInternalPartition_iff_two_le_majorityCChromaticNum`.
- `obs_basic_leaf`, `obs_basic_merge`, `obs_basic_spectrum`, `obs_basic_colorClass_connected`,
  `majorityCChromaticNum_sum`, `majorityCChromaticNum_eq_sum_components`:
  leaf color agreement, color-class merging and full spectrum $\{1, \dots,
  \overline{\chi}_{\geqslant}(G)\}$, connectedness of optimal color classes, and additivity over
  disjoint sums and connected components.

## Source correspondence

Corresponds to Section 1.1 and Section 2 (`sec:pre`, through `obs:basic`, lines 294–346) of
`arXiv:2604.20752`:
- Definition of majority C-coloring (`def:cg`, equations `(1)` and `(2)`):
  `IsMajorityCColoring`, `isMajorityCColoring_def`, `isMajorityCColoring_iff`,
  `isMajorityCColoring_iff_card`, `isMajorityCColoring_iff_compl_le`,
  `isMajorityCColoring_iff_div_two_le`, `IsMajorityCKColoring`, `isMajorityCKColoring_def`,
  `isMajorityCKColoring_iff`, `majorityCChromaticNum`, `majorityCChromaticNum_def`,
  `IsMaxMajorityCColoring`, `isMaxMajorityCColoring_def`, `isMaxMajorityCColoring_iff`.
- Internal-partition characterization (Section 1.1):
  `hasInternalPartition_iff_two_le_majorityCChromaticNum`.
- Basic observations (`obs:basic` (i)–(iv)):
  `obs_basic_leaf`, `obs_basic_merge`, `obs_basic_spectrum`, `obs_basic_colorClass_connected`,
  `majorityCChromaticNum_sum`, `majorityCChromaticNum_eq_sum_components`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Core Definitions and API -/

section CoreDefs

variable {V W α β : Type*}

/-- A vertex coloring `φ : V → α` of a simple graph `G` is a *majority $C$-coloring* if
every vertex `v` shares its color with at least half of its neighbors in `G`. -/
def IsMajorityCColoring (G : SimpleGraph V) (φ : V → α) : Prop :=
  ∀ v : V, (G.neighborSet v).ncard ≤ 2 * (G.neighborSet v ∩ {u : V | φ u = φ v}).ncard

/-- Definitional expansion of `IsMajorityCColoring`. -/
theorem isMajorityCColoring_def (G : SimpleGraph V) (φ : V → α) :
    IsMajorityCColoring G φ =
      (∀ v : V, (G.neighborSet v).ncard ≤ 2 * (G.neighborSet v ∩ {u : V | φ u = φ v}).ncard) :=
  rfl

/-- Logical characterization of `IsMajorityCColoring`. -/
@[simp, grind =]
theorem isMajorityCColoring_iff {G : SimpleGraph V} {φ : V → α} :
    IsMajorityCColoring G φ ↔
      ∀ v : V, (G.neighborSet v).ncard ≤ 2 * (G.neighborSet v ∩ {u : V | φ u = φ v}).ncard :=
  Iff.rfl

private lemma ncard_neighborSet_inter_eq_card_filter [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (P : V → Prop) [DecidablePred P] :
    (G.neighborSet v ∩ {u : V | P u}).ncard = #{u ∈ G.neighborFinset v | P u} := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- Characterization of `IsMajorityCColoring` in terms of `SimpleGraph.degree` and
`SimpleGraph.neighborFinset`. -/
theorem isMajorityCColoring_iff_card [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq α] {φ : V → α} :
    IsMajorityCColoring G φ ↔ ∀ v : V, G.degree v ≤ 2 * #{u ∈ G.neighborFinset v | φ u = φ v} := by
  simp only [isMajorityCColoring_iff, SimpleGraph.ncard_neighborSet,
    ncard_neighborSet_inter_eq_card_filter]

private lemma card_filter_eq_add_card_filter_ne [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (φ : V → α) (v : V) :
    #{u ∈ G.neighborFinset v | φ u = φ v} + #{u ∈ G.neighborFinset v | φ u ≠ φ v} =
      G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_add_card_filter_not (fun u ↦ φ u = φ v)

/-- Characterization of `IsMajorityCColoring` stating that every vertex has at least as many
neighbors of its own color as neighbors of different colors. -/
theorem isMajorityCColoring_iff_compl_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq α] {φ : V → α} :
    IsMajorityCColoring G φ ↔
      ∀ v : V, #{u ∈ G.neighborFinset v | φ u ≠ φ v} ≤ #{u ∈ G.neighborFinset v | φ u = φ v} := by
  rw [isMajorityCColoring_iff_card]
  refine forall_congr' fun v ↦ ?_
  have hsum := card_filter_eq_add_card_filter_ne G φ v
  omega

/-- Rational half-degree characterization of `IsMajorityCColoring`. -/
theorem isMajorityCColoring_iff_div_two_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq α] {φ : V → α} :
    IsMajorityCColoring G φ ↔
      ∀ v : V, (G.degree v : ℚ) / 2 ≤ (#{u ∈ G.neighborFinset v | φ u = φ v} : ℚ) := by
  rw [isMajorityCColoring_iff_card]
  refine forall_congr' fun v ↦ ?_
  constructor
  · intro h
    have hq : (G.degree v : ℚ) ≤ 2 * (#{u ∈ G.neighborFinset v | φ u = φ v} : ℚ) := by
      exact_mod_cast h
    linarith
  · intro h
    have hq : (G.degree v : ℚ) ≤ (2 * #{u ∈ G.neighborFinset v | φ u = φ v} : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hq

/-- Every constant vertex coloring is a majority $C$-coloring. -/
theorem isMajorityCColoring_const (G : SimpleGraph V) (c : α) :
    IsMajorityCColoring G (fun _ : V ↦ c) := by
  rw [isMajorityCColoring_iff]
  intro v
  have hinter : G.neighborSet v ∩ {u : V | (fun _ : V ↦ c) u = c} = G.neighborSet v := by
    ext u
    simp
  rw [hinter]
  omega

/-- A majority $C$-coloring remains valid after post-composing with an arbitrary function on the
color set. -/
theorem IsMajorityCColoring.comp [Finite V] {G : SimpleGraph V} {φ : V → α}
    (hφ : IsMajorityCColoring G φ) (f : α → β) : IsMajorityCColoring G (f ∘ φ) := by
  intro v
  refine (hφ v).trans (Nat.mul_le_mul_left 2 ?_)
  refine Set.ncard_le_ncard ?_ ((Set.toFinite _).inter_of_left _)
  rintro u ⟨hadj, heq⟩
  exact ⟨hadj, congrArg f heq⟩

/-- Transport of `IsMajorityCColoring` along a graph isomorphism. -/
theorem IsMajorityCColoring.comp_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {φ : W → α} (hφ : IsMajorityCColoring H φ) :
    IsMajorityCColoring G (φ ∘ e) := by
  intro v
  have h1 : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
    have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact e.map_adj_iff.mpr hu
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        exact e.map_adj_iff.mp (by simpa using hw)
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  have h2 : (G.neighborSet v ∩ {u : V | (φ ∘ e) u = (φ ∘ e) v}).ncard =
      (H.neighborSet (e v) ∩ {w : W | φ w = φ (e v)}).ncard := by
    have himg : e '' (G.neighborSet v ∩ {u : V | (φ ∘ e) u = (φ ∘ e) v}) =
        H.neighborSet (e v) ∩ {w : W | φ w = φ (e v)} := by
      ext w
      constructor
      · rintro ⟨u, ⟨hu, hcol⟩, rfl⟩
        exact ⟨e.map_adj_iff.mpr hu, hcol⟩
      · rintro ⟨hw, hcol⟩
        refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
        · exact e.map_adj_iff.mp (by simpa using hw)
        · simpa using hcol
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  rw [h1, h2]
  exact hφ (e v)

/-- Graph isomorphisms preserve the `IsMajorityCColoring` property. -/
theorem Iso.isMajorityCColoring_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {φ : W → α} :
    IsMajorityCColoring G (φ ∘ e) ↔ IsMajorityCColoring H φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_iso e⟩
  have h' : IsMajorityCColoring H ((φ ∘ e) ∘ e.symm) := h.comp_iso e.symm
  have hfun : (φ ∘ e) ∘ e.symm = φ := by
    ext w
    simp
  rwa [hfun] at h'

/-- A coloring `φ : V → Fin k` is a *majority $C$-coloring with $k$ colors* if it is surjective
and satisfies the majority $C$-coloring condition at every vertex. -/
def IsMajorityCKColoring (G : SimpleGraph V) (k : ℕ) (φ : V → Fin k) : Prop :=
  Function.Surjective φ ∧ IsMajorityCColoring G φ

/-- Definitional expansion of `IsMajorityCKColoring`. -/
theorem isMajorityCKColoring_def (G : SimpleGraph V) (k : ℕ) (φ : V → Fin k) :
    IsMajorityCKColoring G k φ = (Function.Surjective φ ∧ IsMajorityCColoring G φ) :=
  rfl

/-- Logical characterization of `IsMajorityCKColoring`. -/
@[simp, grind =]
theorem isMajorityCKColoring_iff {G : SimpleGraph V} {k : ℕ} {φ : V → Fin k} :
    IsMajorityCKColoring G k φ ↔ Function.Surjective φ ∧ IsMajorityCColoring G φ :=
  Iff.rfl

/-- Transport of `IsMajorityCKColoring` along a graph isomorphism. -/
theorem IsMajorityCKColoring.comp_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {φ : W → Fin k}
    (hφ : IsMajorityCKColoring H k φ) : IsMajorityCKColoring G k (φ ∘ e) :=
  ⟨hφ.1.comp e.surjective, hφ.2.comp_iso e⟩

/-- If `φ : V → Fin k` is a majority $C$-coloring using `k` colors, then `k ≤ Fintype.card V`. -/
theorem IsMajorityCKColoring.le_card [Fintype V] {G : SimpleGraph V} {k : ℕ} {φ : V → Fin k}
    (hφ : IsMajorityCKColoring G k φ) : k ≤ Fintype.card V := by
  simpa [Fintype.card_fin] using Fintype.card_le_of_surjective φ hφ.1

/-- Lower bound on the cardinality of the color class of a vertex `v` in a majority $C$-coloring:
`(G.degree v + 1) / 2 + 1 ≤ #{u : V | φ u = φ v}`. -/
theorem IsMajorityCColoring.card_colorClass_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {φ : V → α} (hφ : IsMajorityCColoring G φ) (v : V) :
    (G.degree v + 1) / 2 + 1 ≤ #{u : V | φ u = φ v} := by
  classical
  have hdeg := isMajorityCColoring_iff_card.mp hφ v
  have hsub : insert v {u ∈ G.neighborFinset v | φ u = φ v} ⊆
      (Finset.univ.filter fun u : V ↦ φ u = φ v) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu').2⟩
  have hv_notMem : v ∉ {u ∈ G.neighborFinset v | φ u = φ v} := fun hmem ↦
    G.notMem_neighborFinset_self v (Finset.mem_filter.mp hmem).1
  have hcard : #{u ∈ G.neighborFinset v | φ u = φ v} + 1 ≤
      #(Finset.univ.filter fun u : V ↦ φ u = φ v) := by
    rw [← Finset.card_insert_of_notMem hv_notMem]
    exact Finset.card_le_card hsub
  change (G.degree v + 1) / 2 + 1 ≤ #(Finset.univ.filter fun u : V ↦ φ u = φ v)
  omega

/-- Lower bound on the cardinality of each color class `c` in a surjective majority $C$-coloring:
there exists `v` with `φ v = c` and `(G.degree v + 1) / 2 + 1 ≤ #{u : V | φ u = c}`. -/
theorem IsMajorityCKColoring.card_colorClass_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {φ : V → Fin k} (hφ : IsMajorityCKColoring G k φ) (c : Fin k) :
    ∃ v : V, φ v = c ∧ (G.degree v + 1) / 2 + 1 ≤ #{u : V | φ u = c} := by
  obtain ⟨v, rfl⟩ := hφ.1 c
  exact ⟨v, rfl, hφ.2.card_colorClass_ge v⟩

/-- The *majority $C$-chromatic number* $\overline{\chi}_{\geqslant}(G)$ of a finite simple graph
`G`, defined as the maximum number of colors `k` admitting a surjective majority $C$-coloring
`φ : V → Fin k` (and `0` if `V` is empty). -/
noncomputable def majorityCChromaticNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | k ≤ Fintype.card V ∧ ∃ φ : V → Fin k, IsMajorityCKColoring G k φ}

/-- Definitional expansion of `majorityCChromaticNum`. -/
theorem majorityCChromaticNum_def [Fintype V] (G : SimpleGraph V) :
    majorityCChromaticNum G = sSup {k : ℕ | ∃ φ : V → Fin k, IsMajorityCKColoring G k φ} := by
  refine congrArg sSup (Set.ext fun k ↦ ?_)
  exact ⟨fun h ↦ h.2, fun ⟨φ, hφ⟩ ↦ ⟨hφ.le_card, φ, hφ⟩⟩

/-- A coloring `φ : V → Fin (majorityCChromaticNum G)` is a *maximum majority $C$-coloring*
($\overline{\chi}_{\geqslant}$-coloring) if it is a surjective majority $C$-coloring using
`majorityCChromaticNum G` colors. -/
def IsMaxMajorityCColoring [Fintype V] (G : SimpleGraph V)
    (φ : V → Fin (majorityCChromaticNum G)) : Prop :=
  IsMajorityCKColoring G (majorityCChromaticNum G) φ

/-- Definitional expansion of `IsMaxMajorityCColoring`. -/
theorem isMaxMajorityCColoring_def [Fintype V] (G : SimpleGraph V)
    (φ : V → Fin (majorityCChromaticNum G)) :
    IsMaxMajorityCColoring G φ = IsMajorityCKColoring G (majorityCChromaticNum G) φ :=
  rfl

/-- Logical characterization of `IsMaxMajorityCColoring`. -/
@[simp, grind =]
theorem isMaxMajorityCColoring_iff [Fintype V] {G : SimpleGraph V}
    {φ : V → Fin (majorityCChromaticNum G)} :
    IsMaxMajorityCColoring G φ ↔ IsMajorityCKColoring G (majorityCChromaticNum G) φ :=
  Iff.rfl

private lemma bddAbove_majorityCChromaticNum [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ φ : V → Fin k, IsMajorityCKColoring G k φ} :=
  let _ := Fintype.ofFinite V
  ⟨Fintype.card V, fun _ ⟨_, hφ⟩ ↦ hφ.le_card⟩

/-- If `φ : V → Fin k` is a majority $C$-coloring with `k` colors, then
`k ≤ majorityCChromaticNum G`. -/
theorem IsMajorityCKColoring.le_majorityCChromaticNum [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {φ : V → Fin k} (hφ : IsMajorityCKColoring G k φ) : k ≤ majorityCChromaticNum G := by
  rw [majorityCChromaticNum_def]
  exact le_csSup (bddAbove_majorityCChromaticNum G) ⟨φ, hφ⟩

/-- The majority $C$-chromatic number of a finite graph is bounded by the number of vertices. -/
theorem majorityCChromaticNum_le_card [Fintype V] (G : SimpleGraph V) :
    majorityCChromaticNum G ≤ Fintype.card V := by
  rw [majorityCChromaticNum_def]
  by_cases hne : {k : ℕ | ∃ φ : V → Fin k, IsMajorityCKColoring G k φ}.Nonempty
  · exact csSup_le hne fun _ ⟨_, hφ⟩ ↦ hφ.le_card
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    exact Nat.zero_le _

/-- Every nonempty finite graph satisfies `1 ≤ majorityCChromaticNum G`. -/
theorem one_le_majorityCChromaticNum [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ majorityCChromaticNum G := by
  have h1 : IsMajorityCKColoring G 1 (fun _ : V ↦ 0) :=
    ⟨fun c ↦ ⟨Classical.arbitrary V, Fin.ext (by omega)⟩, isMajorityCColoring_const G 0⟩
  exact h1.le_majorityCChromaticNum

/-- On an empty vertex type, `majorityCChromaticNum G = 0`. -/
@[simp]
theorem majorityCChromaticNum_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    majorityCChromaticNum G = 0 := by
  have hle : majorityCChromaticNum G ≤ 0 := by
    simpa [Fintype.card_eq_zero] using majorityCChromaticNum_le_card G
  exact Nat.eq_zero_of_le_zero hle

/-- Every finite graph admits a coloring attaining `majorityCChromaticNum G` colors. -/
theorem exists_isMaxMajorityCColoring [Fintype V] (G : SimpleGraph V) :
    ∃ φ : V → Fin (majorityCChromaticNum G), IsMaxMajorityCColoring G φ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨isEmptyElim, ⟨fun c ↦ ?_, fun v ↦ isEmptyElim v⟩⟩
    have h0 : majorityCChromaticNum G = 0 := majorityCChromaticNum_of_isEmpty G
    have hlt := c.isLt
    omega
  · have h1 : 1 ∈ {k : ℕ | ∃ φ : V → Fin k, IsMajorityCKColoring G k φ} :=
      ⟨fun _ ↦ 0, fun c ↦ ⟨Classical.arbitrary V, Fin.ext (by omega)⟩,
        isMajorityCColoring_const G 0⟩
    have hmem := Nat.sSup_mem ⟨1, h1⟩ (bddAbove_majorityCChromaticNum G)
    rwa [← majorityCChromaticNum_def] at hmem

/-- Upper bound criterion for `majorityCChromaticNum G`. -/
theorem majorityCChromaticNum_le_iff [Fintype V] {G : SimpleGraph V} {m : ℕ} :
    majorityCChromaticNum G ≤ m ↔
      ∀ (k : ℕ) (φ : V → Fin k), IsMajorityCKColoring G k φ → k ≤ m := by
  constructor
  · intro h k φ hφ
    exact hφ.le_majorityCChromaticNum.trans h
  · intro h
    obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring G
    exact h (majorityCChromaticNum G) φ hφ

/-- Existence characterization of lower bounds on `majorityCChromaticNum G`. -/
theorem le_majorityCChromaticNum_iff [Fintype V] {G : SimpleGraph V} {m : ℕ} :
    m ≤ majorityCChromaticNum G ↔
      ∃ k ≥ m, ∃ φ : V → Fin k, IsMajorityCKColoring G k φ := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring G
    exact ⟨majorityCChromaticNum G, h, φ, hφ⟩
  · rintro ⟨k, hk, φ, hφ⟩
    exact hk.trans hφ.le_majorityCChromaticNum

/-- Graph isomorphisms preserve `majorityCChromaticNum`. -/
theorem Iso.majorityCChromaticNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    majorityCChromaticNum G = majorityCChromaticNum H := by
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    exact (hφ.comp_iso e.symm).le_majorityCChromaticNum
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    exact (hφ.comp_iso e).le_majorityCChromaticNum

/-- `G` admits an internal partition if and only if `2 ≤ majorityCChromaticNum G`. -/
theorem hasInternalPartition_iff_two_le_majorityCChromaticNum [Fintype V] (G : SimpleGraph V) :
    G.HasInternalPartition ↔ 2 ≤ majorityCChromaticNum G := by
  classical
  constructor
  · rintro ⟨A, B, hAne, hBne, hdisj, hcov, hA, hB⟩
    let φ : V → Fin 2 := fun v ↦ if v ∈ A then 0 else 1
    have hsurj : Function.Surjective φ := by
      intro c
      fin_cases c
      · obtain ⟨a, ha⟩ := hAne
        exact ⟨a, by simp [φ, ha]⟩
      · obtain ⟨b, hb⟩ := hBne
        have hnotA : b ∉ A := Finset.disjoint_right.mp hdisj hb
        exact ⟨b, by simp [φ, hnotA]⟩
    have hcol : IsMajorityCColoring G φ := by
      rw [isMajorityCColoring_iff_compl_le]
      intro v
      rcases hcov v with hvA | hvB
      · have hsame : {u ∈ G.neighborFinset v | φ u = φ v} = G.neighborFinset v ∩ A := by
          ext u
          simp [φ, hvA]
        have hdiff : {u ∈ G.neighborFinset v | φ u ≠ φ v} = G.neighborFinset v ∩ B := by
          ext u
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_inter, φ, hvA,
            ↓reduceIte, ne_eq]
          refine and_congr_right fun _ ↦ ?_
          by_cases hu : u ∈ A
          · simp [hu, Finset.disjoint_left.mp hdisj hu]
          · simp [hu, (hcov u).resolve_left hu]
        rw [hsame, hdiff]
        have hle := hA v hvA
        rwa [← Set.ncard_coe_finset, Finset.coe_inter, SimpleGraph.coe_neighborFinset,
          ← Set.ncard_coe_finset, Finset.coe_inter, SimpleGraph.coe_neighborFinset]
      · have hv_notA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
        have hsame : {u ∈ G.neighborFinset v | φ u = φ v} = G.neighborFinset v ∩ B := by
          ext u
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_inter, φ,
            hv_notA, ↓reduceIte]
          refine and_congr_right fun _ ↦ ?_
          by_cases hu : u ∈ A
          · simp [hu, Finset.disjoint_left.mp hdisj hu]
          · simp [hu, (hcov u).resolve_left hu]
        have hdiff : {u ∈ G.neighborFinset v | φ u ≠ φ v} = G.neighborFinset v ∩ A := by
          ext u
          simp [φ, hv_notA]
        rw [hsame, hdiff]
        have hle := hB v hvB
        rwa [← Set.ncard_coe_finset, Finset.coe_inter, SimpleGraph.coe_neighborFinset,
          ← Set.ncard_coe_finset, Finset.coe_inter, SimpleGraph.coe_neighborFinset]
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hcol⟩
  · intro h2
    obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring G
    have hsurj : Function.Surjective φ := hφ.1
    let A : Finset V := Finset.univ.filter fun v ↦ φ v = ⟨0, by omega⟩
    let B : Finset V := Finset.univ.filter fun v ↦ φ v ≠ ⟨0, by omega⟩
    have hAne : A.Nonempty := by
      obtain ⟨v, hv⟩ := hsurj ⟨0, by omega⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hBne : B.Nonempty := by
      obtain ⟨v, hv⟩ := hsurj ⟨1, by omega⟩
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
      rw [hv]
      simp [Fin.ext_iff]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      exact (Finset.mem_filter.mp hvB).2 (Finset.mem_filter.mp hvA).2
    have hcov : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
      by_cases hv : φ v = ⟨0, by omega⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    have hcol := isMajorityCColoring_iff_compl_le.mp hφ.2
    refine ⟨A, B, hAne, hBne, hdisj, hcov, fun v hvA ↦ ?_, fun v hvB ↦ ?_⟩
    · have hv0 : φ v = ⟨0, by omega⟩ := (Finset.mem_filter.mp hvA).2
      have hsame : (G.neighborSet v ∩ (A : Set V)).ncard =
          #{u ∈ G.neighborFinset v | φ u = φ v} := by
        rw [ncard_neighborSet_inter_eq_card_filter]
        congr 1; ext u; simp [A, hv0]
      have hdiff : (G.neighborSet v ∩ (B : Set V)).ncard =
          #{u ∈ G.neighborFinset v | φ u ≠ φ v} := by
        rw [ncard_neighborSet_inter_eq_card_filter]
        congr 1; ext u; simp [B, hv0]
      rw [hsame, hdiff]
      exact hcol v
    · have hv0 : φ v ≠ ⟨0, by omega⟩ := (Finset.mem_filter.mp hvB).2
      have hsame_sub : {u ∈ G.neighborFinset v | φ u = φ v} ⊆ G.neighborFinset v ∩ B := by
        intro u hu
        obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_inter.mpr ⟨hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ u, heq ▸ hv0⟩⟩
      have hdiff_sub : G.neighborFinset v ∩ A ⊆ {u ∈ G.neighborFinset v | φ u ≠ φ v} := by
        intro u hu
        obtain ⟨hadj, huA⟩ := Finset.mem_inter.mp hu
        have hu0 := (Finset.mem_filter.mp huA).2
        exact Finset.mem_filter.mpr ⟨hadj, fun heq ↦ hv0 (heq.symm.trans hu0)⟩
      calc (G.neighborSet v ∩ (A : Set V)).ncard
          = #(G.neighborFinset v ∩ A) := ncard_neighborSet_inter_eq_card_filter G v (· ∈ A)
        _ ≤ #{u ∈ G.neighborFinset v | φ u ≠ φ v} := Finset.card_le_card hdiff_sub
        _ ≤ #{u ∈ G.neighborFinset v | φ u = φ v} := hcol v
        _ ≤ #(G.neighborFinset v ∩ B) := Finset.card_le_card hsame_sub
        _ = (G.neighborSet v ∩ (B : Set V)).ncard :=
            (ncard_neighborSet_inter_eq_card_filter G v (· ∈ B)).symm

end CoreDefs

/-! ### Observation `obs:basic` (i)–(iv) -/

section ObsBasic

variable {V W α : Type*}

/-- Every leaf in a majority $C$-coloring receives the same color as its unique neighbor. -/
theorem obs_basic_leaf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ : V → α} (hφ : IsMajorityCColoring G φ) {v u : V} (hdeg : G.degree v = 1)
    (hadj : G.Adj v u) : φ v = φ u := by
  classical
  have hmaj := isMajorityCColoring_iff_card.mp hφ v
  rw [hdeg] at hmaj
  have hpos : 0 < #{w ∈ G.neighborFinset v | φ w = φ v} := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
  have huniq : G.neighborFinset v = {u} := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
    obtain ⟨w₀, hw₀⟩ := hdeg
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
    rw [hw₀, Finset.mem_singleton] at hu_mem
    rwa [hu_mem]
  have hw_mem : w ∈ ({u} : Finset V) := huniq ▸ hw_adj
  rw [Finset.mem_singleton.mp hw_mem] at hw_col
  exact hw_col.symm

/-- Merging two color classes of a majority $C$-coloring with `k ≥ 2` colors produces a valid
majority $C$-coloring with `k - 1` colors. -/
theorem obs_basic_merge [Finite V] {G : SimpleGraph V} {k : ℕ} {φ : V → Fin k}
    (hk : 2 ≤ k) (hφ : IsMajorityCKColoring G k φ) :
    ∃ φ' : V → Fin (k - 1), IsMajorityCKColoring G (k - 1) φ' := by
  let f : Fin k → Fin (k - 1) := fun c ↦
    if h : c.val < k - 1 then ⟨c.val, h⟩ else ⟨0, by omega⟩
  have hf_surj : Function.Surjective f := by
    intro c
    refine ⟨⟨c.val, by omega⟩, ?_⟩
    simp [f, c.isLt]
  exact ⟨f ∘ φ, hf_surj.comp hφ.1, hφ.2.comp f⟩

/-- For every `k'` with `1 ≤ k' ≤ majorityCChromaticNum G`, `G` admits a majority $C$-coloring
with `k'` colors. -/
theorem obs_basic_spectrum [Fintype V] {G : SimpleGraph V} {k' : ℕ} (hk1 : 1 ≤ k')
    (hk2 : k' ≤ majorityCChromaticNum G) :
    ∃ φ : V → Fin k', IsMajorityCKColoring G k' φ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk2
  clear hk2
  induction d generalizing k' with
  | zero =>
    rw [Nat.add_zero] at hd
    subst hd
    exact exists_isMaxMajorityCColoring G
  | succ d ih =>
    have hsucc_eq : majorityCChromaticNum G = (k' + 1) + d := by omega
    obtain ⟨φ, hφ⟩ := ih (by omega) hsucc_eq
    obtain ⟨φ', hφ'⟩ := obs_basic_merge (k := k' + 1) (by omega) hφ
    simpa using ⟨φ', hφ'⟩

/-- In a maximum majority $C$-coloring of `G`, every color class induces a connected subgraph
of `G`. -/
theorem obs_basic_colorClass_connected [Fintype V] {G : SimpleGraph V}
    {φ : V → Fin (majorityCChromaticNum G)} (hφ : IsMaxMajorityCColoring G φ)
    (c : Fin (majorityCChromaticNum G)) :
    (G.induce {v : V | φ v = c}).Connected := by
  classical
  let k := majorityCChromaticNum G
  change (G.induce {v : V | φ v = c}).Connected
  have hne_s : ({v : V | φ v = c} : Set V).Nonempty := by
    obtain ⟨v, hv⟩ := hφ.1 c
    exact ⟨v, hv⟩
  by_contra hnot
  rw [SimpleGraph.connected_iff] at hnot
  have hnot_pre : ¬ (G.induce {v : V | φ v = c}).Preconnected :=
    fun hpre ↦ hnot ⟨hpre, hne_s.to_subtype⟩
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₀, v₀, hnot_reach⟩ := hnot_pre
  let C₀ : Set V := Subtype.val '' ((G.induce {v : V | φ v = c}).connectedComponentMk u₀).supp
  have hC₀_sub : C₀ ⊆ {v : V | φ v = c} := by
    rintro x ⟨⟨x', hx'⟩, _, rfl⟩
    exact hx'
  have hu₀_mem : u₀.1 ∈ C₀ := ⟨u₀, rfl, rfl⟩
  have hv₀_mem : v₀.1 ∈ {v : V | φ v = c} \ C₀ := by
    refine ⟨v₀.2, ?_⟩
    rintro ⟨⟨v', hv'⟩, hv'_supp, heq⟩
    have hv_eq : v' = v₀.1 := heq
    have hv_sub : (⟨v', hv'⟩ : {v : V | φ v = c}) = v₀ := Subtype.ext hv_eq
    rw [hv_sub, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hv'_supp
    exact hnot_reach hv'_supp.symm
  let φ' : V → Fin (k + 1) := fun v ↦
    if v ∈ C₀ then ⟨k, Nat.lt_succ_self k⟩ else Fin.castSucc (φ v)
  have hsurj' : Function.Surjective φ' := by
    intro d
    cases d using Fin.lastCases with
    | last => exact ⟨u₀.1, by simp [φ', hu₀_mem]; rfl⟩
    | cast j =>
      by_cases hjc : j = c
      · subst hjc
        refine ⟨v₀.1, ?_⟩
        have hv₀_not : v₀.1 ∉ C₀ := hv₀_mem.2
        have hv₀_col : φ v₀.1 = j := v₀.2
        simp [φ', hv₀_not, hv₀_col]
      · obtain ⟨w, hw⟩ := hφ.1 j
        have hw_not : w ∉ C₀ := fun hwC₀ ↦ hjc (hw.symm.trans (hC₀_sub hwC₀))
        exact ⟨w, by simp [φ', hw_not, hw]⟩
  have hmaj' : IsMajorityCColoring G φ' := by
    rw [isMajorityCColoring_iff_card]
    have hmaj := isMajorityCColoring_iff_card.mp hφ.2
    intro v
    by_cases hvC₀ : v ∈ C₀
    · have hcol_v : φ' v = ⟨k, Nat.lt_succ_self k⟩ := by simp [φ', hvC₀]
      have hsub : {u ∈ G.neighborFinset v | φ u = φ v} ⊆
          {u ∈ G.neighborFinset v | φ' u = φ' v} := by
        intro u hu
        obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hu
        have hadj' : G.Adj v u := (G.mem_neighborFinset v u).mp hadj
        have hv_c : φ v = c := hC₀_sub hvC₀
        have hu_c : φ u = c := heq.trans hv_c
        obtain ⟨⟨v', hv'⟩, hv'_supp, hv_eq⟩ := hvC₀
        have hvv' : (⟨v', hv'⟩ : {x : V | φ x = c}) = ⟨v, hv_c⟩ := Subtype.ext hv_eq
        rw [hvv'] at hv'_supp
        have hadj_ind : (G.induce {x : V | φ x = c}).Adj ⟨v, hv_c⟩ ⟨u, hu_c⟩ := hadj'
        have hu'_supp : ⟨u, hu_c⟩ ∈
            ((G.induce {x : V | φ x = c}).connectedComponentMk u₀).supp :=
          (ConnectedComponent.mem_supp_congr_adj _ hadj_ind).mp hv'_supp
        have huC₀ : u ∈ C₀ := ⟨⟨u, hu_c⟩, hu'_supp, rfl⟩
        exact Finset.mem_filter.mpr ⟨hadj, by simp [φ', huC₀, hcol_v]⟩
      exact (hmaj v).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    · have hcol_v : φ' v = Fin.castSucc (φ v) := by simp [φ', hvC₀]
      have hsub : {u ∈ G.neighborFinset v | φ u = φ v} ⊆
          {u ∈ G.neighborFinset v | φ' u = φ' v} := by
        intro u hu
        obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hu
        have hadj' : G.Adj v u := (G.mem_neighborFinset v u).mp hadj
        have hu_notC₀ : u ∉ C₀ := by
          intro huC₀
          have hu_c : φ u = c := hC₀_sub huC₀
          have hv_c : φ v = c := heq.symm.trans hu_c
          obtain ⟨⟨u', hu'⟩, hu'_supp, hu_eq⟩ := huC₀
          have huu' : (⟨u', hu'⟩ : {x : V | φ x = c}) = ⟨u, hu_c⟩ := Subtype.ext hu_eq
          rw [huu'] at hu'_supp
          have hadj_ind : (G.induce {x : V | φ x = c}).Adj ⟨u, hu_c⟩ ⟨v, hv_c⟩ := hadj'.symm
          have hv'_supp : ⟨v, hv_c⟩ ∈
              ((G.induce {x : V | φ x = c}).connectedComponentMk u₀).supp :=
            (ConnectedComponent.mem_supp_congr_adj _ hadj_ind).mp hu'_supp
          exact hvC₀ ⟨⟨v, hv_c⟩, hv'_supp, rfl⟩
        exact Finset.mem_filter.mpr ⟨hadj, by simp [φ', hu_notC₀, hcol_v, heq]⟩
      exact (hmaj v).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have hk1 : k + 1 ≤ k := IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj', hmaj'⟩
  omega

private lemma isMajorityCColoring_sum_inl
    {G : SimpleGraph V} {H : SimpleGraph W} {φ : V ⊕ W → α}
    (hφ : IsMajorityCColoring (G ⊕g H) φ) :
    IsMajorityCColoring G (φ ∘ Sum.inl) := by
  intro v
  have hdeg : (G.neighborSet v).ncard = ((G ⊕g H).neighborSet (.inl v)).ncard := by
    rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hsame : (G.neighborSet v ∩ {u : V | (φ ∘ Sum.inl) u = (φ ∘ Sum.inl) v}).ncard =
      ((G ⊕g H).neighborSet (.inl v) ∩ {x : V ⊕ W | φ x = φ (.inl v)}).ncard := by
    rw [SimpleGraph.neighborSet_sum_inl]
    have himg : Sum.inl '' (G.neighborSet v ∩ {u : V | (φ ∘ Sum.inl) u = (φ ∘ Sum.inl) v}) =
        (Sum.inl '' G.neighborSet v) ∩ {x : V ⊕ W | φ x = φ (.inl v)} := by
      ext (u | w) <;> simp
    rw [← himg, Set.ncard_image_of_injective _ Sum.inl_injective]
  rw [hdeg, hsame]
  exact hφ (.inl v)

private lemma isMajorityCColoring_sum_inr
    {G : SimpleGraph V} {H : SimpleGraph W} {φ : V ⊕ W → α}
    (hφ : IsMajorityCColoring (G ⊕g H) φ) :
    IsMajorityCColoring H (φ ∘ Sum.inr) :=
  isMajorityCColoring_sum_inl (hφ.comp_iso Iso.sumComm)

private lemma isMajorityCColoring_sum_elim
    {G : SimpleGraph V} {H : SimpleGraph W} {φG : V → α} {φH : W → α}
    (hG : IsMajorityCColoring G φG) (hH : IsMajorityCColoring H φH) :
    IsMajorityCColoring (G ⊕g H) (Sum.elim φG φH) := by
  rintro (v | w)
  · have hdeg : ((G ⊕g H).neighborSet (.inl v)).ncard = (G.neighborSet v).ncard := by
      rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
    have hsame : ((G ⊕g H).neighborSet (.inl v) ∩
          {x : V ⊕ W | Sum.elim φG φH x = Sum.elim φG φH (.inl v)}).ncard =
        (G.neighborSet v ∩ {u : V | φG u = φG v}).ncard := by
      rw [SimpleGraph.neighborSet_sum_inl]
      have himg : Sum.inl '' (G.neighborSet v ∩ {u : V | φG u = φG v}) =
          (Sum.inl '' G.neighborSet v) ∩
            {x : V ⊕ W | Sum.elim φG φH x = Sum.elim φG φH (.inl v)} := by
        ext (u | w') <;> simp
      rw [← himg, Set.ncard_image_of_injective _ Sum.inl_injective]
    rw [hdeg, hsame]
    exact hG v
  · have hdeg : ((G ⊕g H).neighborSet (.inr w)).ncard = (H.neighborSet w).ncard := by
      rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
    have hsame : ((G ⊕g H).neighborSet (.inr w) ∩
          {x : V ⊕ W | Sum.elim φG φH x = Sum.elim φG φH (.inr w)}).ncard =
        (H.neighborSet w ∩ {u : W | φH u = φH w}).ncard := by
      rw [SimpleGraph.neighborSet_sum_inr]
      have himg : Sum.inr '' (H.neighborSet w ∩ {u : W | φH u = φH w}) =
          (Sum.inr '' H.neighborSet w) ∩
            {x : V ⊕ W | Sum.elim φG φH x = Sum.elim φG φH (.inr w)} := by
        ext (v' | u) <;> simp
      rw [← himg, Set.ncard_image_of_injective _ Sum.inr_injective]
    rw [hdeg, hsame]
    exact hH w

/-- Additivity of the majority $C$-chromatic number under disjoint graph sums:
`majorityCChromaticNum (G ⊕g H) = majorityCChromaticNum G + majorityCChromaticNum H`. -/
theorem majorityCChromaticNum_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    majorityCChromaticNum (G ⊕g H) = majorityCChromaticNum G + majorityCChromaticNum H := by
  classical
  apply le_antisymm
  · obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring (G ⊕g H)
    let k := majorityCChromaticNum (G ⊕g H)
    let S₁ : Finset (Fin k) := Finset.univ.filter fun c ↦ ∃ v : V, φ (.inl v) = c
    let S₂ : Finset (Fin k) := Finset.univ.filter fun c ↦ ∃ w : W, φ (.inr w) = c
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      rintro c hc₁ hc₂
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hc₁).2
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hc₂).2
      have hconn : ((G ⊕g H).induce {x : V ⊕ W | φ x = c}).Connected :=
        obs_basic_colorClass_connected hφ c
      have hreach := hconn.preconnected ⟨.inl v, hv⟩ ⟨.inr w, hw⟩
      exact not_reachable_sum_inl_inr v w
        (hreach.map (SimpleGraph.Embedding.induce {x : V ⊕ W | φ x = c}).toHom)
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
      obtain ⟨x, hx⟩ := hφ.1 c
      rcases x with v | w
      · exact Or.inl ⟨v, hx⟩
      · exact Or.inr ⟨w, hx⟩
    have hcard_sum : #S₁ + #S₂ = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have h1 : #S₁ ≤ majorityCChromaticNum G := by
      let e₁ := S₁.equivFin
      let φ₁ : V → Fin #S₁ := fun v ↦ e₁ ⟨φ (.inl v), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨v, rfl⟩⟩⟩
      have hsurj₁ : Function.Surjective φ₁ := fun j ↦ by
        let s : S₁ := e₁.symm j
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp s.2).2
        refine ⟨v, ?_⟩
        dsimp [φ₁]
        have hsub : (⟨φ (.inl v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, rfl⟩⟩⟩ : S₁) = s :=
          Subtype.ext hv
        rw [hsub, Equiv.apply_symm_apply]
      have hmaj₁ : IsMajorityCColoring G φ₁ := by
        have hcolL := isMajorityCColoring_sum_inl hφ.2
        rw [isMajorityCColoring_iff_card] at hcolL ⊢
        intro v
        refine (hcolL v).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
        intro u hu
        obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hadj, ?_⟩
        dsimp [φ₁]
        congr 1
        exact Subtype.ext heq
      exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj₁, hmaj₁⟩
    have h2 : #S₂ ≤ majorityCChromaticNum H := by
      let e₂ := S₂.equivFin
      let φ₂ : W → Fin #S₂ := fun w ↦ e₂ ⟨φ (.inr w), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨w, rfl⟩⟩⟩
      have hsurj₂ : Function.Surjective φ₂ := fun j ↦ by
        let s : S₂ := e₂.symm j
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp s.2).2
        refine ⟨w, ?_⟩
        dsimp [φ₂]
        have hsub : (⟨φ (.inr w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, rfl⟩⟩⟩ : S₂) = s :=
          Subtype.ext hw
        rw [hsub, Equiv.apply_symm_apply]
      have hmaj₂ : IsMajorityCColoring H φ₂ := by
        have hcolR := isMajorityCColoring_sum_inr hφ.2
        rw [isMajorityCColoring_iff_card] at hcolR ⊢
        intro w
        refine (hcolR w).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
        intro u hu
        obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hadj, ?_⟩
        dsimp [φ₂]
        congr 1
        exact Subtype.ext heq
      exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj₂, hmaj₂⟩
    omega
  · obtain ⟨φG, hφG⟩ := exists_isMaxMajorityCColoring G
    obtain ⟨φH, hφH⟩ := exists_isMaxMajorityCColoring H
    let kG := majorityCChromaticNum G
    let kH := majorityCChromaticNum H
    let φ : V ⊕ W → Fin (kG + kH) := Sum.elim (Fin.castAdd kH ∘ φG) (Fin.natAdd kG ∘ φH)
    have hsurj : Function.Surjective φ := fun c ↦ by
      cases c using Fin.addCases with
      | left i =>
        obtain ⟨v, hv⟩ := hφG.1 i
        exact ⟨.inl v, by simp [φ, hv]⟩
      | right j =>
        obtain ⟨w, hw⟩ := hφH.1 j
        exact ⟨.inr w, by simp [φ, hw]⟩
    have hmaj : IsMajorityCColoring (G ⊕g H) φ :=
      isMajorityCColoring_sum_elim (hφG.2.comp (Fin.castAdd kH)) (hφH.2.comp (Fin.natAdd kG))
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

private lemma majorityCChromaticNum_eq_sum_filter [Finite V] (G : SimpleGraph V)
    [∀ c : G.ConnectedComponent, Fintype c.supp] (s : Finset G.ConnectedComponent) :
    ∀ [Fintype {v : V // G.connectedComponentMk v ∈ s}],
    majorityCChromaticNum (G.induce {v : V | G.connectedComponentMk v ∈ s}) =
      ∑ c ∈ s, majorityCChromaticNum (G.induce c.supp) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    let _ : IsEmpty {v : V // G.connectedComponentMk v ∈ (∅ : Finset G.ConnectedComponent)} :=
      ⟨fun ⟨_, hv⟩ ↦ Finset.notMem_empty _ hv⟩
    exact majorityCChromaticNum_of_isEmpty _
  | @insert c₀ s hc₀ ih =>
    intro _
    let _ : Fintype {v : V // G.connectedComponentMk v ∈ s} := Fintype.ofFinite _
    let toSum : {v : V // G.connectedComponentMk v ∈ insert c₀ s} →
        c₀.supp ⊕ {v : V // G.connectedComponentMk v ∈ s} := fun ⟨v, hv⟩ ↦
      if hvc : G.connectedComponentMk v = c₀ then
        .inl ⟨v, hvc⟩
      else
        .inr ⟨v, (Finset.mem_insert.mp hv).resolve_left hvc⟩
    let ofSum : c₀.supp ⊕ {v : V // G.connectedComponentMk v ∈ s} →
        {v : V // G.connectedComponentMk v ∈ insert c₀ s} :=
      Sum.elim
        (fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_insert.mpr (Or.inl hv)⟩)
        (fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_insert_of_mem hv⟩)
    let heqv : {v : V // G.connectedComponentMk v ∈ insert c₀ s} ≃
        c₀.supp ⊕ {v : V // G.connectedComponentMk v ∈ s} :=
      { toFun := toSum
        invFun := ofSum
        left_inv := by
          rintro ⟨v, hv⟩
          dsimp [toSum, ofSum]
          split_ifs <;> rfl
        right_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩)
          · have hvc : G.connectedComponentMk v = c₀ := hv
            simp [toSum, ofSum, hvc]
          · have hvc : G.connectedComponentMk v ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hv)
            simp [toSum, ofSum, hvc] }
    let e : G.induce {v : V | G.connectedComponentMk v ∈ insert c₀ s} ≃g
        (G.induce c₀.supp ⊕g G.induce {v : V | G.connectedComponentMk v ∈ s}) :=
      { toEquiv := heqv
        map_rel_iff' := by
          rintro ⟨u, hu⟩ ⟨v, hv⟩
          dsimp [heqv, toSum]
          split_ifs with huc hvc hvc
          · simp
          · refine ⟨fun h ↦ False.elim (by simp at h), fun hadj ↦ ?_⟩
            have hsame : G.connectedComponentMk u = G.connectedComponentMk v :=
              ConnectedComponent.connectedComponentMk_eq_of_adj hadj
            exact False.elim (hvc (hsame.symm.trans huc))
          · refine ⟨fun h ↦ False.elim (by simp at h), fun hadj ↦ ?_⟩
            have hsame : G.connectedComponentMk u = G.connectedComponentMk v :=
              ConnectedComponent.connectedComponentMk_eq_of_adj hadj
            exact False.elim (huc (hsame.trans hvc))
          · simp }
    have hsum : majorityCChromaticNum (G.induce {v : V | G.connectedComponentMk v ∈ insert c₀ s}) =
        majorityCChromaticNum
          (G.induce c₀.supp ⊕g G.induce {v : V | G.connectedComponentMk v ∈ s}) :=
      Iso.majorityCChromaticNum_eq e
    rw [hsum, majorityCChromaticNum_sum, Finset.sum_insert hc₀, ih]

/-- Additivity of the majority $C$-chromatic number over the connected components of `G`. -/
theorem majorityCChromaticNum_eq_sum_components [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    majorityCChromaticNum G =
      ∑ c : G.ConnectedComponent, majorityCChromaticNum (G.induce c.supp) := by
  classical
  let U : Finset G.ConnectedComponent := Finset.univ
  let _ : Fintype {v : V // G.connectedComponentMk v ∈ U} := Fintype.ofFinite _
  let heqv : V ≃ {v : V // G.connectedComponentMk v ∈ U} :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e : G ≃g G.induce {v : V | G.connectedComponentMk v ∈ U} :=
    { toEquiv := heqv
      map_rel_iff' := by
        intro a b
        dsimp [heqv]
        rfl }
  rw [Iso.majorityCChromaticNum_eq e]
  exact majorityCChromaticNum_eq_sum_filter G U

end ObsBasic

end Papers.arxiv_2604_20752
