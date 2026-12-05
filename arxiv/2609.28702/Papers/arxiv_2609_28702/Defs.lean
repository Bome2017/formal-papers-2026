module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Aboulker, Martin Milanič, Peter
   Muršič, Miguel A. Pizaña, "There are no nontrivial chordal square-complementary graphs",
   arXiv:2609.28702, https://arxiv.org/abs/2609.28702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceHereditary
public import PaperLib.Combinatorics.SimpleGraph.DistancePower

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Definitions, Square-Complement Metric Lemmas, and Dominating Pairs

Core definitions and elementary APIs for square-complementary (`squco`) simple graphs, minimal
nontrivial squco graphs, and true/false dominating vertex pairs in
`chordal-squco.tex` (`arXiv:2609.28702`), expressed on canonical
`Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2609_28702.IsSquco`: `G^2 ≃g Gᶜ`, with `_def`, `_iff`, complement-square form
  `isSquco_iff_iso_compl_graphPower`, isomorphism invariance `isSquco_congr`,
  `isSquco_of_subsingleton`, `not_isSquco_of_card_eq_two`, and the concrete nontrivial witness
  `isSquco_cycleGraph_seven`.
- `Papers.arxiv_2609_28702.IsMinimalNontrivialSquco`: minimal nontrivial squco graphs and
  `exists_minimalNontrivialSquco_induce`.
- `Papers.arxiv_2609_28702.IsTrueDomPair`, `Papers.arxiv_2609_28702.IsFalseDomPair`,
  `Papers.arxiv_2609_28702.IsDomPair`: unordered pairs `{x, y}` with comparable closed/open
  neighborhoods, adjacency/non-adjacency, mutual exclusion, and isomorphism transport.
- `Papers.arxiv_2609_28702.edist_le_two_iff`,
  `Papers.arxiv_2609_28702.compl_graphPower_two_adj_iff`,
  `Papers.arxiv_2609_28702.neighborSet_compl_graphPower_two`,
  `Papers.arxiv_2609_28702.metricBall_two_subset_iff`.

## Source correspondence

- `chordal-squco.tex` (Section 2 Preliminaries, Section 3
  dominating pairs, and Section 3 lines 215, 259).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28702

open SimpleGraph

/-! ### 1. Square-Complementary Graphs and Metric Characterizations -/

section SqucoDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **square-complementary** (*squco*) if its square `G.graphPower 2` is
isomorphic to its complement `Gᶜ`. -/
@[expose] def IsSquco (G : SimpleGraph V) : Prop :=
  Nonempty (G.graphPower 2 ≃g Gᶜ)

/-- Definitional expansion of `IsSquco`. -/
lemma isSquco_def (G : SimpleGraph V) :
    IsSquco G = Nonempty (G.graphPower 2 ≃g Gᶜ) := rfl

/-- Characterization of `IsSquco`. -/
@[grind =]
theorem isSquco_iff : IsSquco G ↔ Nonempty (G.graphPower 2 ≃g Gᶜ) := Iff.rfl

/-- A graph `G` is squco if and only if `G` is isomorphic to `(G.graphPower 2)ᶜ`. -/
theorem isSquco_iff_iso_compl_graphPower :
    IsSquco G ↔ Nonempty (G ≃g (G.graphPower 2)ᶜ) := by
  rw [isSquco_iff]
  refine ⟨fun ⟨e⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨?_⟩⟩
  · refine { toEquiv := e.symm.toEquiv, map_rel_iff' := fun {x y} ↦ ?_ }
    have h := e.symm.compl.map_rel_iff (a := x) (b := y)
    simpa [compl_compl] using h
  · refine { toEquiv := e.symm.toEquiv, map_rel_iff' := fun {x y} ↦ ?_ }
    have h := e.symm.compl.map_rel_iff (a := x) (b := y)
    simpa [compl_compl] using h

/-- Graph isomorphisms preserve and reflect `IsSquco`. -/
theorem isSquco_congr (e : G ≃g H) : IsSquco G ↔ IsSquco H := by
  rw [isSquco_iff, isSquco_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨((e.symm.graphPower 2).trans φ).trans e.compl⟩,
    fun ⟨φ⟩ ↦ ⟨((e.graphPower 2).trans φ).trans e.symm.compl⟩⟩

/-- Extended distance at most `2` holds if and only if the vertices are equal, adjacent, or share
a common neighbor. -/
theorem edist_le_two_iff {u v : V} :
    G.edist u v ≤ 2 ↔ u = v ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr h)
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ huw q =>
      cases q with
      | nil => exact Or.inr (Or.inl huw)
      | @cons _ z _ hwz r =>
        cases r with
        | nil => exact Or.inr (Or.inr ⟨w, huw, hwz⟩)
        | cons _ _ => simp only [Walk.length_cons] at hp; omega
  · rintro (rfl | hadj | ⟨w, huw, hwv⟩)
    · simp
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num)
    · have hle := (Walk.cons huw (Walk.cons hwv Walk.nil) : G.Walk u v).edist_le
      simpa [one_add_one_eq_two] using hle

/-- Two vertices are adjacent in `G.graphPower 2` iff they are adjacent or at distance `2` in
`G`. -/
theorem graphPower_two_adj_iff {u v : V} :
    (G.graphPower 2).Adj u v ↔ G.Adj u v ∨ G.edist u v = 2 := by
  rw [graphPower_adj]
  constructor
  · rintro ⟨hne, hle⟩
    rcases (edist_le_two_iff).mp hle with rfl | hadj | ⟨w, huw, hwv⟩
    · exact absurd rfl hne
    · exact Or.inl hadj
    · by_cases hadj : G.Adj u v
      · exact Or.inl hadj
      · right
        have h2le : (2 : ℕ∞) ≤ G.edist u v := by
          by_contra! hlt
          have hle1 : G.edist u v ≤ 1 :=
            Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using hlt)
          rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj' | rfl
          · exact hadj hadj'
          · exact hne rfl
        exact le_antisymm hle h2le
  · rintro (hadj | h2)
    · exact ⟨hadj.ne, (edist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num)⟩
    · refine ⟨?_, h2.le⟩
      rintro rfl
      simp at h2

/-- Two vertices are adjacent in `(G.graphPower 2)ᶜ` iff their distance in `G` is at least `3`. -/
theorem compl_graphPower_two_adj_iff {u v : V} :
    ((G.graphPower 2)ᶜ).Adj u v ↔ (3 : ℕ∞) ≤ G.edist u v := by
  rw [compl_adj, graphPower_adj, not_and, not_le]
  constructor
  · rintro ⟨hne, h⟩
    have hlt := h hne
    have h3 : ((2 : ℕ) : ℕ∞) + 1 ≤ G.edist u v := Order.add_one_le_of_lt hlt
    simpa [show (2 : ℕ∞) + 1 = 3 by norm_num] using h3
  · intro h3
    have hne : u ≠ v := by
      rintro rfl
      simp at h3
    refine ⟨hne, fun _ ↦ ?_⟩
    exact lt_of_lt_of_le (by norm_num : ((2 : ℕ) : ℕ∞) < 3) h3

/-- The open neighborhood of `x` in `(G.graphPower 2)ᶜ` is the complement of `G.metricBall x 2`. -/
theorem neighborSet_compl_graphPower_two (G : SimpleGraph V) (x : V) :
    ((G.graphPower 2)ᶜ).neighborSet x = (G.metricBall x 2)ᶜ := by
  ext y
  simp only [mem_neighborSet, compl_graphPower_two_adj_iff, Set.mem_compl_iff, mem_metricBall_iff]
  constructor
  · intro h3 hle
    exact absurd (h3.trans hle) (by decide)
  · intro hnot
    have hlt : ((2 : ℕ) : ℕ∞) < G.edist x y := lt_of_not_ge hnot
    simpa [show (2 : ℕ∞) + 1 = 3 by norm_num] using Order.add_one_le_of_lt hlt

/-- Inclusion of closed radius-`2` balls in `G` reverses open neighborhood inclusion in
`(G.graphPower 2)ᶜ`. -/
theorem metricBall_two_subset_iff {x y : V} :
    G.metricBall x 2 ⊆ G.metricBall y 2 ↔
      ((G.graphPower 2)ᶜ).neighborSet y ⊆ ((G.graphPower 2)ᶜ).neighborSet x := by
  rw [neighborSet_compl_graphPower_two, neighborSet_compl_graphPower_two,
    Set.compl_subset_compl]

end SqucoDefs

/-! ### 2. Small Graphs and Minimal Nontrivial Squco Graphs -/

section SmallAndMinimal

/-- Every graph on a subsingleton vertex type (`K₁` or empty) is trivially squco. -/
theorem isSquco_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    IsSquco G := by
  rw [isSquco_iff]
  refine ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  obtain rfl : u = v := Subsingleton.elim u v
  simp

/-- There is no square-complementary graph on two vertices. -/
theorem not_isSquco_of_card_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 2) : ¬ IsSquco G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have huniv : (Finset.univ : Finset V) = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, hcard, Finset.card_pair hab]
  rintro ⟨φ⟩
  by_cases hG : G.Adj a b
  · have htop : G = ⊤ := by
      ext u v
      have hu : u ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ u
      have hv : v ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [hab, hab.symm, hG, hG.symm]
    rw [htop, graphPower_top (by decide : 1 ≤ 2), compl_top] at φ
    have h1 : (⊤ : SimpleGraph V).Adj a b := hab
    have h2 : (⊥ : SimpleGraph V).Adj (φ a) (φ b) := φ.map_adj_iff.mpr h1
    exact h2
  · have hba : ¬ G.Adj b a := fun h ↦ hG h.symm
    have hbot : G = ⊥ := by
      ext u v
      have hu : u ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ u
      have hv : v ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [hG, hba]
    rw [hbot, graphPower_bot, compl_bot] at φ
    have h1 : (⊤ : SimpleGraph V).Adj (φ.symm a) (φ.symm b) := φ.symm.injective.ne hab
    have h2 : (⊥ : SimpleGraph V).Adj a b := by simpa using φ.symm.map_adj_iff.mpr h1
    exact h2

/-- Concrete nontrivial non-vacuity witness: the `7`-cycle `cycleGraph 7` is squco via the
automorphism `x ↦ 3 * x`. -/
theorem isSquco_cycleGraph_seven : IsSquco (cycleGraph 7) := by
  rw [isSquco_iff_iso_compl_graphPower]
  let mul3 : Fin 7 ≃ Fin 7 :=
    { toFun := fun x ↦ 3 * x
      invFun := fun x ↦ 5 * x
      left_inv := by decide
      right_inv := by decide }
  have hrel : ∀ u v : Fin 7,
      (((cycleGraph 7).graphPower 2)ᶜ).Adj (3 * u) (3 * v) ↔ (cycleGraph 7).Adj u v := by
    intro u v
    rw [compl_adj, graphPower_adj, not_and]
    simp only [Nat.cast_ofNat]
    rw [edist_le_two_iff]
    have hdec : ∀ u v : Fin 7,
        (3 * u ≠ 3 * v ∧ (3 * u ≠ 3 * v → ¬ (3 * u = 3 * v ∨
          (cycleGraph 7).Adj (3 * u) (3 * v) ∨
          ∃ w : Fin 7, (cycleGraph 7).Adj (3 * u) w ∧ (cycleGraph 7).Adj w (3 * v)))) ↔
          (cycleGraph 7).Adj u v := by
      decide
    exact hdec u v
  exact ⟨{ toEquiv := mul3, map_rel_iff' := fun {u v} ↦ hrel u v }⟩

/-- A graph `G` is a **minimal nontrivial squco graph** if it is nontrivial and squco, and no
proper induced nontrivial subgraph of `G` is squco. -/
@[expose] def IsMinimalNontrivialSquco {V : Type*} (G : SimpleGraph V) : Prop :=
  Nontrivial V ∧ IsSquco G ∧
    ∀ S : Set V, S ≠ Set.univ → Nontrivial S → ¬ IsSquco (G.induce S)

/-- Definitional expansion of `IsMinimalNontrivialSquco`. -/
lemma isMinimalNontrivialSquco_def {V : Type*} (G : SimpleGraph V) :
    IsMinimalNontrivialSquco G =
      (Nontrivial V ∧ IsSquco G ∧
        ∀ S : Set V, S ≠ Set.univ → Nontrivial S → ¬ IsSquco (G.induce S)) := rfl

/-- Characterization of `IsMinimalNontrivialSquco`. -/
@[grind =]
theorem isMinimalNontrivialSquco_iff {V : Type*} {G : SimpleGraph V} :
    IsMinimalNontrivialSquco G ↔
      Nontrivial V ∧ IsSquco G ∧
        ∀ S : Set V, S ≠ Set.univ → Nontrivial S → ¬ IsSquco (G.induce S) := Iff.rfl

/-- Extract nontriviality from `IsMinimalNontrivialSquco`. -/
theorem IsMinimalNontrivialSquco.nontrivial {V : Type*} {G : SimpleGraph V}
    (h : IsMinimalNontrivialSquco G) : Nontrivial V := h.1

/-- Extract `IsSquco` from `IsMinimalNontrivialSquco`. -/
theorem IsMinimalNontrivialSquco.isSquco {V : Type*} {G : SimpleGraph V}
    (h : IsMinimalNontrivialSquco G) : IsSquco G := h.2.1

/-- Every finite nontrivial squco graph contains a minimal nontrivial squco induced subgraph. -/
theorem exists_minimalNontrivialSquco_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    [Nontrivial V] (hG : IsSquco G) :
    ∃ S : Set V, S.Nontrivial ∧ IsMinimalNontrivialSquco (G.induce S) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P : Finset V → Prop := fun F ↦ 2 ≤ F.card ∧ IsSquco (G.induce (F : Set V))
  have hmem : ∀ n : ℕ, (∃ F : Finset V, F.card = n ∧ P F) →
      ∃ F : Finset V, P F ∧ ∀ F' : Finset V, F' ⊂ F → ¬ P F' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨F, rfl, hPF⟩
      by_cases hmin : ∀ F' : Finset V, F' ⊂ F → ¬ P F'
      · exact ⟨F, hPF, hmin⟩
      · push Not at hmin
        obtain ⟨F', hss, hPF'⟩ := hmin
        exact ih F'.card (Finset.card_lt_card hss) ⟨F', rfl, hPF'⟩
  have hPuniv : P Finset.univ := by
    refine ⟨Fintype.one_lt_card_iff_nontrivial.mpr inferInstance, ?_⟩
    let e : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
      { toFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
        invFun := fun v ↦ v.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (isSquco_congr e).mp hG
  obtain ⟨F, ⟨hcard, hFsq⟩, hFmin⟩ := hmem Finset.univ.card ⟨Finset.univ, rfl, hPuniv⟩
  have hntS : Nontrivial (F : Set V) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  refine ⟨(F : Set V), Set.nontrivial_coe_sort.mp hntS, hntS, hFsq, fun T hTun Tnt hTsq ↦ ?_⟩
  let F' : Finset V := F.filter (fun x ↦ ∃ hx : x ∈ (F : Set V), (⟨x, hx⟩ : (F : Set V)) ∈ T)
  have hF'sub : F' ⊆ F := Finset.filter_subset _ _
  have hF'ne : F' ≠ F := by
    intro hEq
    apply hTun
    ext ⟨x, hx⟩
    simp only [Set.mem_univ, iff_true]
    have hxF' : x ∈ F' := hEq ▸ hx
    obtain ⟨_, hxT⟩ := (Finset.mem_filter.mp hxF').2
    exact hxT
  have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'sub, hF'ne⟩
  have hF'card : 2 ≤ F'.card := by
    have hcardT : Fintype.card T = Fintype.card F' := by
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨⟨x, hxF⟩, hxT⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨hxF, hxF, hxT⟩⟩
          invFun := fun ⟨x, hxF'⟩ ↦ ⟨⟨x, (Finset.mem_filter.mp hxF').2.choose⟩,
            (Finset.mem_filter.mp hxF').2.choose_spec⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_coe] at hcardT
    have h1 := Fintype.one_lt_card_iff_nontrivial.mpr Tnt
    omega
  have hF'iso : ((G.induce (F : Set V)).induce T) ≃g G.induce (F' : Set V) :=
    { toEquiv :=
        { toFun := fun ⟨⟨x, hxF⟩, hxT⟩ ↦
            ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxF, hxF, hxT⟩)⟩
          invFun := fun ⟨x, hxF'⟩ ↦
            let hx := (Finset.mem_filter.mp (Finset.mem_coe.mp hxF')).2
            ⟨⟨x, hx.choose⟩, hx.choose_spec⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact hFmin F' hss ⟨hF'card, (isSquco_congr hF'iso).mp hTsq⟩

end SmallAndMinimal

/-! ### 3. Dominating Pairs -/

section DomPairs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An unordered pair `p : Sym2 V` is a **true dominating pair** in `G` if `p = s(x, y)` for
distinct vertices `x ≠ y` with `G.closedNeighborSet x ⊆ G.closedNeighborSet y`. -/
@[expose] def IsTrueDomPair (G : SimpleGraph V) (p : Sym2 V) : Prop :=
  ∃ x y : V, p = s(x, y) ∧ x ≠ y ∧ G.IsDominatedBy x y

lemma isTrueDomPair_def (G : SimpleGraph V) (p : Sym2 V) :
    IsTrueDomPair G p = ∃ x y : V, p = s(x, y) ∧ x ≠ y ∧ G.IsDominatedBy x y := rfl

@[grind =]
theorem isTrueDomPair_iff {p : Sym2 V} :
    IsTrueDomPair G p ↔ ∃ x y : V, p = s(x, y) ∧ x ≠ y ∧ G.IsDominatedBy x y := Iff.rfl

/-- An unordered pair `p : Sym2 V` is a **false dominating pair** in `G` if `p = s(x, y)` for
distinct vertices `x ≠ y` with `G.neighborSet x ⊆ G.neighborSet y`. -/
@[expose] def IsFalseDomPair (G : SimpleGraph V) (p : Sym2 V) : Prop :=
  ∃ x y : V, p = s(x, y) ∧ x ≠ y ∧ G.neighborSet x ⊆ G.neighborSet y

lemma isFalseDomPair_def (G : SimpleGraph V) (p : Sym2 V) :
    IsFalseDomPair G p = ∃ x y : V, p = s(x, y) ∧ x ≠ y ∧ G.neighborSet x ⊆ G.neighborSet y :=
  rfl

@[grind =]
theorem isFalseDomPair_iff {p : Sym2 V} :
    IsFalseDomPair G p ↔ ∃ x y : V, p = s(x, y) ∧ x ≠ y ∧ G.neighborSet x ⊆ G.neighborSet y :=
  Iff.rfl

/-- An unordered pair `p : Sym2 V` is a **dominating pair** in `G` if it is either a true
dominating pair or a false dominating pair in `G`. -/
@[expose] def IsDomPair (G : SimpleGraph V) (p : Sym2 V) : Prop :=
  IsTrueDomPair G p ∨ IsFalseDomPair G p

lemma isDomPair_def (G : SimpleGraph V) (p : Sym2 V) :
    IsDomPair G p = (IsTrueDomPair G p ∨ IsFalseDomPair G p) := rfl

@[grind =]
theorem isDomPair_iff {p : Sym2 V} :
    IsDomPair G p ↔ IsTrueDomPair G p ∨ IsFalseDomPair G p := Iff.rfl

/-- Every true dominating pair is adjacent in `G`. -/
theorem IsTrueDomPair.adj_of_mk {x y : V} (h : IsTrueDomPair G s(x, y)) : G.Adj x y := by
  rcases h with ⟨a, b, hEq, hne, hdom⟩
  have hadj : G.Adj a b := hdom.adj_of_ne hne
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

/-- Every false dominating pair is non-adjacent in `G`. -/
theorem IsFalseDomPair.not_adj_of_mk {x y : V} (h : IsFalseDomPair G s(x, y)) : ¬ G.Adj x y := by
  rcases h with ⟨a, b, hEq, _, hsub⟩
  have hnadj : ¬ G.Adj a b := fun hadj ↦
    G.loopless.irrefl b (hsub (show b ∈ G.neighborSet a from hadj))
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnadj
  · exact fun hadj ↦ hnadj hadj.symm

/-- No pair can be both a true dominating pair and a false dominating pair in `G`. -/
theorem IsTrueDomPair.not_isFalseDomPair {p : Sym2 V} (h : IsTrueDomPair G p) :
    ¬ IsFalseDomPair G p := by
  induction p using Sym2.ind with
  | _ x y => exact fun hf ↦ hf.not_adj_of_mk h.adj_of_mk

/-- Every dominating pair consists of distinct vertices. -/
theorem IsDomPair.not_isDiag {p : Sym2 V} (h : IsDomPair G p) : ¬ p.IsDiag := by
  rcases h with ⟨x, y, rfl, hne, _⟩ | ⟨x, y, rfl, hne, _⟩ <;> simp [hne]

/-- Graph isomorphisms preserve and reflect `IsTrueDomPair`. -/
theorem isTrueDomPair_map_iff (e : G ≃g H) (p : Sym2 V) :
    IsTrueDomPair H (p.map e) ↔ IsTrueDomPair G p := by
  constructor
  · rintro ⟨a, b, hEq, hne, hdom⟩
    refine ⟨e.symm a, e.symm b, ?_, e.symm.injective.ne hne, ?_⟩
    · apply Sym2.map.injective e.injective
      change p.map e = s(e (e.symm a), e (e.symm b))
      rw [hEq, e.apply_symm_apply, e.apply_symm_apply]
    · exact (e.isDominatedBy_iff).mp (by simpa [e.apply_symm_apply] using hdom)
  · rintro ⟨x, y, rfl, hne, hdom⟩
    exact ⟨e x, e y, rfl, e.injective.ne hne, (e.isDominatedBy_iff).mpr hdom⟩

/-- Graph isomorphisms preserve and reflect `IsFalseDomPair`. -/
theorem isFalseDomPair_map_iff (e : G ≃g H) (p : Sym2 V) :
    IsFalseDomPair H (p.map e) ↔ IsFalseDomPair G p := by
  have hnb (x y : V) : H.neighborSet (e x) ⊆ H.neighborSet (e y) ↔
      G.neighborSet x ⊆ G.neighborSet y := by
    constructor <;> intro hsub z hz
    · exact e.map_adj_iff.mp (hsub (e.map_adj_iff.mpr hz))
    · have hz' : G.Adj x (e.symm z) := (e.map_adj_iff.mp (by simpa [e.apply_symm_apply] using hz))
      exact e.symm.map_adj_iff.mp (by simpa [e.symm_apply_apply] using hsub hz')
  constructor
  · rintro ⟨a, b, hEq, hne, hsub⟩
    refine ⟨e.symm a, e.symm b, ?_, e.symm.injective.ne hne, ?_⟩
    · apply Sym2.map.injective e.injective
      change p.map e = s(e (e.symm a), e (e.symm b))
      rw [hEq, e.apply_symm_apply, e.apply_symm_apply]
    · exact (hnb _ _).mp (by simpa [e.apply_symm_apply] using hsub)
  · rintro ⟨x, y, rfl, hne, hsub⟩
    exact ⟨e x, e y, rfl, e.injective.ne hne, (hnb x y).mpr hsub⟩

/-- A dominated vertex belongs to at least one true dominating pair. -/
theorem IsDominated.exists_isTrueDomPair {x : V} (h : G.IsDominated x) :
    ∃ p : Sym2 V, IsTrueDomPair G p := by
  obtain ⟨y, hne, hdom⟩ := isDominated_iff.mp h
  exact ⟨s(x, y), x, y, rfl, hne, hdom⟩

/-- Distinct true twins form a true dominating pair. -/
theorem AreTrueTwins.isTrueDomPair {x y : V} (h : G.AreTrueTwins x y) :
    IsTrueDomPair G s(x, y) := by
  obtain ⟨hne, hEq⟩ := areTrueTwins_iff_closedNeighborSet_eq.mp h
  exact ⟨x, y, rfl, hne, isDominatedBy_iff.mpr hEq.le⟩

end DomPairs

end Papers.arxiv_2609_28702
