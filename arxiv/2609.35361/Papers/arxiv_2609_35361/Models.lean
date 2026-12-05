module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphImmersion.Conjectures
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Clique Models, Dominating Clique Models, and the Dominating Hadwiger Conjecture

This module formalizes the foundational graph-theoretic concepts and reduction lemmas for the
disproof of the dominating Hadwiger conjecture by Illingworth and Steiner (`arXiv:2609.35361`):

1. **$K_t$-models and dominating $K_t$-models**: `IsCliqueModel`, `HasCliqueModel`,
   `IsDominatingCliqueModel`, and `HasDominatingCliqueModel`, together with `_def` lemmas,
   `@[simp, grind =]` characterizations, projection accessors, order-embedding restriction,
   graph-isomorphism invariance, and `HasDominatingCliqueModel.hasCliqueModel`.
2. **Equivalence with $K_t$-minors**: `hasCliqueModel_iff_hasCliqueMinor`, bridging subgraph-based
   $K_t$-models to `SimpleGraph.HasCliqueMinor`.
3. **The Dominating Hadwiger Conjecture**: `DominatingHadwigerConjecture` (Illingworth and Wood,
   2024), its universe-polymorphic characterization `dominatingHadwigerConjecture_iff`, elimination
   `DominatingHadwigerConjecture.hasDominatingCliqueModel`, and its implication
   `DominatingHadwigerConjecture.hadwigerConjecture` to `SimpleGraph.HadwigerConjecture`.
4. **Complement and chromatic-independence bounds**:
   `indepNum_compl_le_two_of_cliqueFree`, `le_chromaticNumber_of_indepNum_le`, and
   `half_card_le_chromaticNumber_of_indepNum_le_two`.
5. **Universal-vertex extensions**: `addUniversalVertices`,
   `not_hasDominatingCliqueModel_addUniversalVertices`, and
   `le_chromaticNumber_addUniversalVertices`.
6. **Non-vacuity witnesses**: `hasDominatingCliqueModel_top` on complete graphs $K_n$ and
   `not_hasDominatingCliqueModel_cycleGraph_five_four` on the $5$-cycle $C_5$.

## Main declarations

* `Papers.arxiv_2609_35361.IsCliqueModel`, `Papers.arxiv_2609_35361.HasCliqueModel`,
  `Papers.arxiv_2609_35361.IsDominatingCliqueModel`,
  `Papers.arxiv_2609_35361.HasDominatingCliqueModel`.
* `Papers.arxiv_2609_35361.IsDominatingCliqueModel.isCliqueModel`,
  `Papers.arxiv_2609_35361.HasDominatingCliqueModel.hasCliqueModel`,
  `Papers.arxiv_2609_35361.hasCliqueModel_iff_hasCliqueMinor`.
* `Papers.arxiv_2609_35361.DominatingHadwigerConjecture`,
  `Papers.arxiv_2609_35361.dominatingHadwigerConjecture_iff`,
  `Papers.arxiv_2609_35361.DominatingHadwigerConjecture.hasDominatingCliqueModel`,
  `Papers.arxiv_2609_35361.DominatingHadwigerConjecture.hadwigerConjecture`.
* `Papers.arxiv_2609_35361.indepNum_compl_le_two_of_cliqueFree`,
  `Papers.arxiv_2609_35361.le_chromaticNumber_of_indepNum_le`,
  `Papers.arxiv_2609_35361.half_card_le_chromaticNumber_of_indepNum_le_two`.
* `Papers.arxiv_2609_35361.addUniversalVertices`,
  `Papers.arxiv_2609_35361.not_hasDominatingCliqueModel_addUniversalVertices`,
  `Papers.arxiv_2609_35361.le_chromaticNumber_addUniversalVertices`.
* `Papers.arxiv_2609_35361.hasDominatingCliqueModel_top`,
  `Papers.arxiv_2609_35361.not_hasDominatingCliqueModel_cycleGraph_five_four`.

## Source correspondence

Corresponds to Section 1 (Introduction, including the dominating Hadwiger conjecture, its
implication to Hadwiger's conjecture, the chromatic-independence lower bound
$\chi(G) \ge |V(G)|/\alpha(G)$, and the universal-vertex construction) of `arXiv:2609.35361`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

section CliqueModels

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

/-- A tuple `T : Fin t → G.Subgraph` of subgraphs of `G` is a *$K_t$-model*
(`IsCliqueModel G t T`) if every `T i` is connected, the vertex sets `(T i).verts` are pairwise
disjoint, and for all `i < j`, some vertex in `T j` is adjacent in `G` to some vertex in `T i`. -/
def IsCliqueModel (G : SimpleGraph V) (t : ℕ) (T : Fin t → G.Subgraph) : Prop :=
  (∀ i : Fin t, (T i).Connected) ∧
    Pairwise (fun i j ↦ Disjoint (T i).verts (T j).verts) ∧
    ∀ ⦃i j : Fin t⦄, i < j → ∃ v ∈ (T j).verts, ∃ u ∈ (T i).verts, G.Adj u v

/-- Definitional expansion of `IsCliqueModel`. -/
lemma isCliqueModel_def (G : SimpleGraph V) (t : ℕ) (T : Fin t → G.Subgraph) :
    IsCliqueModel G t T =
      ((∀ i : Fin t, (T i).Connected) ∧
        Pairwise (fun i j ↦ Disjoint (T i).verts (T j).verts) ∧
        ∀ ⦃i j : Fin t⦄, i < j → ∃ v ∈ (T j).verts, ∃ u ∈ (T i).verts, G.Adj u v) :=
  rfl

/-- Unfolding characterization of `IsCliqueModel`. -/
@[simp, grind =]
lemma isCliqueModel_iff (G : SimpleGraph V) (t : ℕ) (T : Fin t → G.Subgraph) :
    IsCliqueModel G t T ↔
      (∀ i : Fin t, (T i).Connected) ∧
        Pairwise (fun i j ↦ Disjoint (T i).verts (T j).verts) ∧
        ∀ ⦃i j : Fin t⦄, i < j → ∃ v ∈ (T j).verts, ∃ u ∈ (T i).verts, G.Adj u v :=
  Iff.rfl

/-- Every subgraph in a $K_t$-model is connected. -/
lemma IsCliqueModel.connected {T : Fin t → G.Subgraph} (h : IsCliqueModel G t T) (i : Fin t) :
    (T i).Connected :=
  h.1 i

/-- Distinct indices in a $K_t$-model have vertex-disjoint subgraphs. -/
lemma IsCliqueModel.disjoint {T : Fin t → G.Subgraph} (h : IsCliqueModel G t T)
    {i j : Fin t} (hij : i ≠ j) : Disjoint (T i).verts (T j).verts :=
  h.2.1 hij

/-- Every pair of indices `i < j` in a $K_t$-model is joined by an edge of `G`. -/
lemma IsCliqueModel.exists_adj {T : Fin t → G.Subgraph} (h : IsCliqueModel G t T)
    {i j : Fin t} (hij : i < j) :
    ∃ v ∈ (T j).verts, ∃ u ∈ (T i).verts, G.Adj u v :=
  h.2.2 hij

/-- A simple graph `G` *contains a $K_t$-model* (`HasCliqueModel G t`) if there exists a
$K_t$-model `T : Fin t → G.Subgraph` in `G`. -/
def HasCliqueModel (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T, IsCliqueModel G t T

/-- Definitional expansion of `HasCliqueModel`. -/
lemma hasCliqueModel_def (G : SimpleGraph V) (t : ℕ) :
    HasCliqueModel G t = ∃ T, IsCliqueModel G t T :=
  rfl

/-- Unfolding characterization of `HasCliqueModel`. -/
@[simp, grind =]
lemma hasCliqueModel_iff (G : SimpleGraph V) (t : ℕ) :
    HasCliqueModel G t ↔ ∃ T, IsCliqueModel G t T :=
  Iff.rfl

/-- A tuple `T : Fin t → G.Subgraph` of subgraphs of `G` is a *dominating $K_t$-model*
(`IsDominatingCliqueModel G t T`) if every `T i` is connected, the vertex sets `(T i).verts`
are pairwise disjoint, and for all `i < j`, every vertex in `T j` has a neighbor in `T i`. -/
def IsDominatingCliqueModel (G : SimpleGraph V) (t : ℕ) (T : Fin t → G.Subgraph) : Prop :=
  (∀ i : Fin t, (T i).Connected) ∧
    Pairwise (fun i j ↦ Disjoint (T i).verts (T j).verts) ∧
    ∀ ⦃i j : Fin t⦄, i < j → ∀ v ∈ (T j).verts, ∃ u ∈ (T i).verts, G.Adj u v

/-- Definitional expansion of `IsDominatingCliqueModel`. -/
lemma isDominatingCliqueModel_def (G : SimpleGraph V) (t : ℕ) (T : Fin t → G.Subgraph) :
    IsDominatingCliqueModel G t T =
      ((∀ i : Fin t, (T i).Connected) ∧
        Pairwise (fun i j ↦ Disjoint (T i).verts (T j).verts) ∧
        ∀ ⦃i j : Fin t⦄, i < j → ∀ v ∈ (T j).verts, ∃ u ∈ (T i).verts, G.Adj u v) :=
  rfl

/-- Unfolding characterization of `IsDominatingCliqueModel`. -/
@[simp, grind =]
lemma isDominatingCliqueModel_iff (G : SimpleGraph V) (t : ℕ) (T : Fin t → G.Subgraph) :
    IsDominatingCliqueModel G t T ↔
      (∀ i : Fin t, (T i).Connected) ∧
        Pairwise (fun i j ↦ Disjoint (T i).verts (T j).verts) ∧
        ∀ ⦃i j : Fin t⦄, i < j → ∀ v ∈ (T j).verts, ∃ u ∈ (T i).verts, G.Adj u v :=
  Iff.rfl

/-- Every subgraph in a dominating $K_t$-model is connected. -/
lemma IsDominatingCliqueModel.connected {T : Fin t → G.Subgraph}
    (h : IsDominatingCliqueModel G t T) (i : Fin t) : (T i).Connected :=
  h.1 i

/-- Distinct indices in a dominating $K_t$-model have vertex-disjoint subgraphs. -/
lemma IsDominatingCliqueModel.disjoint {T : Fin t → G.Subgraph}
    (h : IsDominatingCliqueModel G t T) {i j : Fin t} (hij : i ≠ j) :
    Disjoint (T i).verts (T j).verts :=
  h.2.1 hij

/-- For any `i < j` in a dominating $K_t$-model, every vertex of `T j` has a neighbor in `T i`. -/
lemma IsDominatingCliqueModel.dominates {T : Fin t → G.Subgraph}
    (h : IsDominatingCliqueModel G t T) {i j : Fin t} (hij : i < j)
    {v : V} (hv : v ∈ (T j).verts) : ∃ u ∈ (T i).verts, G.Adj u v :=
  h.2.2 hij v hv

/-- Restricting a dominating $K_{t_2}$-model along any strictly monotone index map yields a
dominating $K_{t_1}$-model. -/
theorem IsDominatingCliqueModel.comp_strictMono {t₁ t₂ : ℕ} {T : Fin t₂ → G.Subgraph}
    (h : IsDominatingCliqueModel G t₂ T) {φ : Fin t₁ → Fin t₂} (hφ : StrictMono φ) :
    IsDominatingCliqueModel G t₁ (T ∘ φ) :=
  ⟨fun i ↦ h.connected (φ i), fun _ _ hij ↦ h.disjoint (hφ.injective.ne hij),
    fun _ _ hij _ hv ↦ h.dominates (hφ hij) hv⟩

/-- Restricting a dominating $K_{t_2}$-model to an initial segment `t₁ ≤ t₂` yields a dominating
$K_{t_1}$-model. -/
theorem IsDominatingCliqueModel.anti_le {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {T : Fin t₂ → G.Subgraph}
    (h : IsDominatingCliqueModel G t₂ T) :
    IsDominatingCliqueModel G t₁ (T ∘ Fin.castLE hle) :=
  h.comp_strictMono (fun _ _ h ↦ h)

/-- A simple graph `G` *contains a dominating $K_t$-model* (`HasDominatingCliqueModel G t`) if
there exists a dominating $K_t$-model `T : Fin t → G.Subgraph` in `G`. -/
def HasDominatingCliqueModel (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T, IsDominatingCliqueModel G t T

/-- Definitional expansion of `HasDominatingCliqueModel`. -/
lemma hasDominatingCliqueModel_def (G : SimpleGraph V) (t : ℕ) :
    HasDominatingCliqueModel G t = ∃ T, IsDominatingCliqueModel G t T :=
  rfl

/-- Unfolding characterization of `HasDominatingCliqueModel`. -/
@[simp, grind =]
lemma hasDominatingCliqueModel_iff (G : SimpleGraph V) (t : ℕ) :
    HasDominatingCliqueModel G t ↔ ∃ T, IsDominatingCliqueModel G t T :=
  Iff.rfl

/-- Antitonicity of `HasDominatingCliqueModel` in the clique order `t`. -/
theorem HasDominatingCliqueModel.anti_le {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : HasDominatingCliqueModel G t₂) : HasDominatingCliqueModel G t₁ :=
  let ⟨T, hT⟩ := h
  ⟨T ∘ Fin.castLE hle, hT.anti_le hle⟩

/-- Every graph trivially contains a dominating $K_0$-model. -/
theorem hasDominatingCliqueModel_zero (G : SimpleGraph V) : HasDominatingCliqueModel G 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Every dominating $K_t$-model is in particular a $K_t$-model. -/
theorem IsDominatingCliqueModel.isCliqueModel {T : Fin t → G.Subgraph}
    (h : IsDominatingCliqueModel G t T) : IsCliqueModel G t T := by
  refine ⟨h.connected, fun _ _ hij ↦ h.disjoint hij, fun i j hij ↦ ?_⟩
  obtain ⟨v, hv⟩ := (h.connected j).nonempty
  obtain ⟨u, hu, hadj⟩ := h.dominates hij hv
  exact ⟨v, hv, u, hu, hadj⟩

/-- If `G` contains a dominating $K_t$-model, then `G` contains a $K_t$-model. -/
theorem HasDominatingCliqueModel.hasCliqueModel (h : HasDominatingCliqueModel G t) :
    HasCliqueModel G t :=
  let ⟨T, hT⟩ := h
  ⟨T, hT.isCliqueModel⟩

/-- Equivalence between subgraph-based $K_t$-models and `SimpleGraph.HasCliqueMinor`. -/
theorem hasCliqueModel_iff_hasCliqueMinor (G : SimpleGraph V) (t : ℕ) :
    HasCliqueModel G t ↔ G.HasCliqueMinor t := by
  rw [hasCliqueModel_iff, SimpleGraph.hasCliqueMinor_iff, SimpleGraph.isMinor_iff]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun i ↦ (T i).verts, fun i ↦ (hT.connected i).nonempty, fun i ↦ ?_,
      fun _ _ hij ↦ hT.disjoint hij, fun {i j} hij ↦ ?_⟩
    · rw [SimpleGraph.induce_eq_coe_induce_top]
      exact ((hT.connected i).mono SimpleGraph.Subgraph.le_induce_top_verts rfl).coe
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨v, hv, u, hu, huv⟩ := hT.exists_adj hlt
        exact ⟨u, hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, hvu⟩ := hT.exists_adj hgt
        exact ⟨u, hu, v, hv, hvu.symm⟩
  · rintro ⟨B, hB⟩
    refine ⟨fun i ↦ (⊤ : G.Subgraph).induce (B i), fun i ↦ ?_,
      fun _ _ hij ↦ hB.disjoint hij, fun {i j} hij ↦ ?_⟩
    · exact ⟨(SimpleGraph.induce_eq_coe_induce_top (B i)) ▸ hB.connected i⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hB.exists_adj hij.ne
      exact ⟨v, hv, u, hu, huv⟩

private lemma subgraph_map_connected {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {H : G₁.Subgraph} (hH : H.Connected) :
    (H.map e.toHom).Connected := by
  rw [SimpleGraph.Subgraph.connected_iff', SimpleGraph.connected_iff]
  refine ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_, ?_⟩
  · rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    obtain ⟨p⟩ := hH.preconnected ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    let f : H.coe →g (H.map e.toHom).coe :=
      { toFun := fun x ↦ ⟨e x.1, Set.mem_image_of_mem e x.2⟩
        map_rel' := fun hadj ↦ ⟨_, _, hadj, rfl, rfl⟩ }
    exact (p.map f).reachable
  · obtain ⟨x, hx⟩ := hH.nonempty
    exact ⟨⟨e x, Set.mem_image_of_mem e hx⟩⟩

private lemma hasDominatingCliqueModel_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {t : ℕ} (e : G₁ ≃g G₂) (h : HasDominatingCliqueModel G₁ t) :
    HasDominatingCliqueModel G₂ t := by
  rcases h with ⟨T, hT⟩
  refine ⟨fun i ↦ (T i).map e.toHom, fun i ↦ subgraph_map_connected e (hT.connected i),
    fun _ _ hij ↦ ?_, fun {i j} hij w hw ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun w ⟨u, hu, hwu⟩ ⟨v, hv, hwv⟩ ↦
      Set.disjoint_left.mp (hT.disjoint hij) hu ((e.injective (hwu.trans hwv.symm)) ▸ hv)
  · rcases hw with ⟨v, hv, rfl⟩
    obtain ⟨u, hu, huv⟩ := hT.dominates hij hv
    exact ⟨e u, Set.mem_image_of_mem e hu, e.map_rel_iff.mpr huv⟩

/-- Graph isomorphism invariance of `HasDominatingCliqueModel`. -/
theorem hasDominatingCliqueModel_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {t : ℕ} (e : G₁ ≃g G₂) :
    HasDominatingCliqueModel G₁ t ↔ HasDominatingCliqueModel G₂ t :=
  ⟨hasDominatingCliqueModel_of_iso e, hasDominatingCliqueModel_of_iso e.symm⟩

end CliqueModels

section DominatingHadwiger

/-- **Dominating Hadwiger Conjecture** (Illingworth and Wood, 2024): for every positive integer
`t`, every finite simple graph `G` with chromatic number at least `t` contains a dominating
$K_t$-model. Defined on `Fin n` (with universe-polymorphic equivalence
`dominatingHadwigerConjecture_iff`). -/
def DominatingHadwigerConjecture : Prop :=
  ∀ (n t : ℕ) (G : SimpleGraph (Fin n)),
    0 < t → (t : ℕ∞) ≤ G.chromaticNumber → HasDominatingCliqueModel G t

/-- Definitional expansion of `DominatingHadwigerConjecture`. -/
lemma dominatingHadwigerConjecture_def :
    DominatingHadwigerConjecture =
      ∀ (n t : ℕ) (G : SimpleGraph (Fin n)),
        0 < t → (t : ℕ∞) ≤ G.chromaticNumber → HasDominatingCliqueModel G t :=
  rfl

/-- Unfolding characterization of `DominatingHadwigerConjecture` on `Fin n`. -/
@[simp, grind =]
lemma dominatingHadwigerConjecture_iff_fin :
    DominatingHadwigerConjecture ↔
      ∀ (n t : ℕ) (G : SimpleGraph (Fin n)),
        0 < t → (t : ℕ∞) ≤ G.chromaticNumber → HasDominatingCliqueModel G t :=
  Iff.rfl

/-- Universe-polymorphic characterization of `DominatingHadwigerConjecture` over arbitrary
`Fintype` vertex types. -/
theorem dominatingHadwigerConjecture_iff.{u} :
    DominatingHadwigerConjecture ↔
      ∀ (V : Type u) [Fintype V] (t : ℕ) (G : SimpleGraph V),
        0 < t → (t : ℕ∞) ≤ G.chromaticNumber → HasDominatingCliqueModel G t := by
  refine ⟨fun h V _ t G ht hχ ↦ ?_, fun h n t G ht hχ ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := SimpleGraph.Iso.comap e.symm G
    rw [← SimpleGraph.chromaticNumber_congr iso] at hχ
    exact (hasDominatingCliqueModel_congr iso).mp (h (Fintype.card V) t (G.comap e.symm) ht hχ)
  · let iso : G.comap Equiv.ulift.{u} ≃g G := SimpleGraph.Iso.comap Equiv.ulift.{u} G
    rw [← SimpleGraph.chromaticNumber_congr iso] at hχ
    exact (hasDominatingCliqueModel_congr iso).mp
      (h (ULift.{u} (Fin n)) t (G.comap Equiv.ulift.{u}) ht hχ)

/-- Universe-polymorphic elimination of `DominatingHadwigerConjecture` for arbitrary finite
graphs. -/
theorem DominatingHadwigerConjecture.hasDominatingCliqueModel.{u}
    (h : DominatingHadwigerConjecture) {V : Type u} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 0 < t) (hχ : (t : ℕ∞) ≤ G.chromaticNumber) : HasDominatingCliqueModel G t := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact dominatingHadwigerConjecture_iff.{u}.mp h V t G ht hχ

/-- The Dominating Hadwiger Conjecture implies Hadwiger's Conjecture. -/
theorem DominatingHadwigerConjecture.hadwigerConjecture (h : DominatingHadwigerConjecture) :
    SimpleGraph.HadwigerConjecture := by
  rw [SimpleGraph.hadwigerConjecture_iff_fin]
  intro n G
  rw [← hasCliqueModel_iff_hasCliqueMinor]
  cases hχ : G.chromaticNumber with
  | top =>
    simp only [ENat.toNat_top]
    exact (hasDominatingCliqueModel_zero G).hasCliqueModel
  | coe m =>
    simp only [ENat.toNat_natCast]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (hasDominatingCliqueModel_zero G).hasCliqueModel
    · exact (h n m G hm (hχ ▸ le_rfl)).hasCliqueModel

end DominatingHadwiger

section ChromaticAndComplementBounds

/-- The complement of a triangle-free graph has independence number at most `2`. -/
theorem indepNum_compl_le_two_of_cliqueFree {V : Type*} {H : SimpleGraph V}
    (hH : H.CliqueFree 3) : Hᶜ.indepNum ≤ 2 := by
  rw [SimpleGraph.indepNum_compl]
  by_contra! hgt
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  exact hH.mono hgt s hs

/-- Any finite graph `G` with `G.indepNum ≤ k` (`0 < k`) has chromatic number at least
`⌈|V| / k⌉`. -/
theorem le_chromaticNumber_of_indepNum_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (hG : G.indepNum ≤ k) :
    (((Fintype.card V + k - 1) / k : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  have hprod : Fintype.card V ≤ k * G.chromaticNumber.toNat :=
    (SimpleGraph.card_le_indepNum_mul_toNat_chromaticNumber G).trans (Nat.mul_le_mul_right _ hG)
  have hnat : (Fintype.card V + k - 1) / k ≤ G.chromaticNumber.toNat := by
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    omega
  cases hχ : G.chromaticNumber with
  | top => simp
  | coe c =>
    rw [hχ, ENat.toNat_natCast] at hnat
    exact Nat.cast_le.mpr hnat

/-- Any finite graph `G` on an even number of vertices with `G.indepNum ≤ 2` has chromatic
number at least `|V| / 2`. -/
theorem half_card_le_chromaticNumber_of_indepNum_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (heven : Even (Fintype.card V)) (hG : G.indepNum ≤ 2) :
    ((Fintype.card V / 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  rcases heven with ⟨m, hm⟩
  have hdiv : Fintype.card V / 2 = (Fintype.card V + 2 - 1) / 2 := by omega
  rw [hdiv]
  exact le_chromaticNumber_of_indepNum_le (by decide) hG

end ChromaticAndComplementBounds

section UniversalVertices

/-- The simple graph obtained from `G` on `V` by adjoining `k` pairwise-adjacent universal
vertices (`Sum.inr i` for `i : Fin k`), each adjacent to every vertex of `G`. -/
def addUniversalVertices {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact trivial
    · exact trivial
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp_all⟩

/-- Adjacency in `addUniversalVertices G k` between two original vertices `Sum.inl u` and
`Sum.inl v` agrees with adjacency in `G`. -/
@[simp, grind =]
lemma addUniversalVertices_adj_inl_inl {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) :
    (addUniversalVertices G k).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v :=
  Iff.rfl

/-- Every original vertex `Sum.inl u` is adjacent to every adjoined universal vertex
`Sum.inr i` in `addUniversalVertices G k`. -/
@[simp]
lemma addUniversalVertices_adj_inl_inr {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (u : V) (i : Fin k) :
    (addUniversalVertices G k).Adj (Sum.inl u) (Sum.inr i) :=
  trivial

/-- Every adjoined universal vertex `Sum.inr i` is adjacent to every original vertex
`Sum.inl u` in `addUniversalVertices G k`. -/
@[simp]
lemma addUniversalVertices_adj_inr_inl {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (i : Fin k) (u : V) :
    (addUniversalVertices G k).Adj (Sum.inr i) (Sum.inl u) :=
  trivial

/-- Two adjoined universal vertices `Sum.inr i` and `Sum.inr j` are adjacent in
`addUniversalVertices G k` if and only if `i ≠ j`. -/
@[simp, grind =]
lemma addUniversalVertices_adj_inr_inr {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (i j : Fin k) :
    (addUniversalVertices G k).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j :=
  Iff.rfl

/-- Characterization of adjacency from an adjoined universal vertex `Sum.inr i` in
`addUniversalVertices G k`. -/
lemma addUniversalVertices_adj_inr_left {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (i : Fin k) (x : V ⊕ Fin k) :
    (addUniversalVertices G k).Adj (Sum.inr i) x ↔ Sum.inr i ≠ x := by
  cases x <;> simp

private lemma connected_comap_inl {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {H : (addUniversalVertices G k).Subgraph} (hH : H.Connected)
    (hsub : H.verts ⊆ Set.range Sum.inl) :
    (H.comap ⟨Sum.inl, fun h ↦ h⟩).Connected := by
  classical
  let inlHom : G →g addUniversalVertices G k := ⟨Sum.inl, fun h ↦ h⟩
  change (H.comap inlHom).Connected
  rw [SimpleGraph.Subgraph.connected_iff', SimpleGraph.connected_iff]
  refine ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_, ?_⟩
  · obtain ⟨p⟩ := hH.preconnected ⟨Sum.inl u₁, hu₁⟩ ⟨Sum.inl u₂, hu₂⟩
    let proj : H.verts → V := fun x ↦ Classical.choose (hsub x.2)
    have hproj : ∀ x : H.verts, Sum.inl (proj x) = x.1 :=
      fun x ↦ Classical.choose_spec (hsub x.2)
    have hmem : ∀ x : H.verts, proj x ∈ (H.comap inlHom).verts := fun x ↦ by
      change Sum.inl (proj x) ∈ H.verts
      rw [hproj x]
      exact x.2
    let backHom : H.coe →g (H.comap inlHom).coe :=
      { toFun := fun x ↦ ⟨proj x, hmem x⟩
        map_rel' := fun {x y} hadj ↦ by
          change G.Adj (proj x) (proj y) ∧ H.Adj (Sum.inl (proj x)) (Sum.inl (proj y))
          have hadjG : (addUniversalVertices G k).Adj (Sum.inl (proj x)) (Sum.inl (proj y)) := by
            rw [hproj x, hproj y]
            exact H.adj_sub hadj
          exact ⟨(addUniversalVertices_adj_inl_inl G k _ _).mp hadjG,
            hproj x ▸ hproj y ▸ hadj⟩ }
    have hreach := (p.map backHom).reachable
    have h1 : backHom ⟨Sum.inl u₁, hu₁⟩ = ⟨u₁, hu₁⟩ :=
      Subtype.ext (Sum.inl.inj (hproj ⟨Sum.inl u₁, hu₁⟩))
    have h2 : backHom ⟨Sum.inl u₂, hu₂⟩ = ⟨u₂, hu₂⟩ :=
      Subtype.ext (Sum.inl.inj (hproj ⟨Sum.inl u₂, hu₂⟩))
    rwa [h1, h2] at hreach
  · obtain ⟨x, hx⟩ := hH.nonempty
    obtain ⟨u, rfl⟩ := hsub hx
    exact ⟨⟨u, hx⟩⟩

private lemma exists_strictMono_mem_of_card_le {α : Type*} [LinearOrder α] :
    ∀ (k : ℕ) (s : Finset α), k ≤ s.card →
      ∃ φ : Fin k → α, StrictMono φ ∧ ∀ i, φ i ∈ s
  | 0, _, _ => ⟨Fin.elim0, fun {a} ↦ a.elim0, fun a ↦ a.elim0⟩
  | k + 1, s, hk => by
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' hne
    have hcard : k ≤ (s.erase m).card := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem s hne)]
      omega
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_card_le k (s.erase m) hcard
    refine ⟨Fin.cases m φ, ?_, ?_⟩
    · intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · exact absurd hab (lt_irrefl _)
      · exact lt_of_le_of_ne (Finset.min'_le s _ (Finset.mem_of_mem_erase (hφ_mem j)))
          (Finset.ne_of_mem_erase (hφ_mem j)).symm
      · exact absurd hab (Fin.succ_pos i).not_gt
      · exact hφ_mono (Fin.succ_lt_succ_iff.mp hab)
    · intro a
      refine Fin.cases (Finset.min'_mem s hne) (fun i ↦ ?_) a
      exact Finset.mem_of_mem_erase (hφ_mem i)

/-- Adjoining `k` universal vertices increases the maximum order of a dominating clique model
by at most `k`: if `G` has no dominating $K_{t_0}$-model, then `addUniversalVertices G k` has
no dominating $K_{t_0 + k}$-model. -/
theorem not_hasDominatingCliqueModel_addUniversalVertices {V : Type*} {G : SimpleGraph V}
    {t₀ k : ℕ} (hG : ¬ HasDominatingCliqueModel G t₀) :
    ¬ HasDominatingCliqueModel (addUniversalVertices G k) (t₀ + k) := by
  classical
  rintro ⟨T, hT⟩
  let G' := addUniversalVertices G k
  let hitUniv : Finset (Fin (t₀ + k)) :=
    Finset.univ.filter (fun m ↦ ∃ i : Fin k, Sum.inr i ∈ (T m).verts)
  let pickUniv : hitUniv → Fin k := fun m ↦ Classical.choose (Finset.mem_filter.mp m.2).2
  have hpick : ∀ m : hitUniv, Sum.inr (pickUniv m) ∈ (T m.1).verts :=
    fun m ↦ Classical.choose_spec (Finset.mem_filter.mp m.2).2
  have hinj : Function.Injective pickUniv := by
    intro m₁ m₂ heq
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hT.disjoint hne) (hpick m₁) (heq ▸ hpick m₂)
  have hhit_le : hitUniv.card ≤ k := by
    simpa using Fintype.card_le_of_injective pickUniv hinj
  let origOnly : Finset (Fin (t₀ + k)) := Finset.univ \ hitUniv
  have horig_card : t₀ ≤ origOnly.card := by
    have hsdiff : origOnly.card = (t₀ + k) - hitUniv.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ hitUniv), Finset.card_univ,
        Fintype.card_fin]
    omega
  have horig_sub : ∀ m ∈ origOnly, (T m).verts ⊆ Set.range Sum.inl := by
    intro m hm x hx
    have hm_not : m ∉ hitUniv := (Finset.mem_sdiff.mp hm).2
    simp only [hitUniv, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hm_not
    cases x with
    | inl u => exact ⟨u, rfl⟩
    | inr i => exact False.elim (hm_not i hx)
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_card_le t₀ origOnly horig_card
  let inlHom : G →g G' := ⟨Sum.inl, fun h ↦ h⟩
  refine hG ⟨fun a ↦ (T (φ a)).comap inlHom, ?_, ?_, ?_⟩
  · intro a
    exact connected_comap_inl (hT.connected (φ a)) (horig_sub (φ a) (hφ_mem a))
  · intro a b hab
    exact Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
      Set.disjoint_left.mp (hT.disjoint (hφ_mono.injective.ne hab)) hu₁ hu₂
  · intro a b hab v hv
    change Sum.inl v ∈ (T (φ b)).verts at hv
    obtain ⟨x, hx, hadj⟩ := hT.dominates (hφ_mono hab) hv
    obtain ⟨u, rfl⟩ := horig_sub (φ a) (hφ_mem a) hx
    exact ⟨u, hx, (addUniversalVertices_adj_inl_inl G k u v).mp hadj⟩

/-- Adjoining `k` universal vertices increases the chromatic number by at least `k`. -/
theorem le_chromaticNumber_addUniversalVertices {V : Type*} {G : SimpleGraph V}
    {c k : ℕ} (hc : (c : ℕ∞) ≤ G.chromaticNumber) :
    ((c + k : ℕ) : ℕ∞) ≤ (addUniversalVertices G k).chromaticNumber := by
  classical
  rw [SimpleGraph.le_chromaticNumber_iff_colorable] at hc ⊢
  intro m ⟨C⟩
  let univColor : Fin k → Fin m := fun i ↦ C (Sum.inr i)
  have hinj : Function.Injective univColor := by
    intro i j hij
    by_contra hne
    exact C.valid ((addUniversalVertices_adj_inr_inr G k i j).mpr hne) hij
  have hkm : k ≤ m := by
    simpa using Fintype.card_le_of_injective univColor hinj
  let used : Finset (Fin m) := Finset.univ.image univColor
  have hused : used.card = k := by
    simpa [used] using Finset.card_image_of_injective Finset.univ hinj
  let avail : Finset (Fin m) := Finset.univ \ used
  have havail : avail.card = m - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ,
      Fintype.card_fin, hused]
  let e : avail ≃ Fin (m - k) := Fintype.equivFinOfCardEq (by simpa using havail)
  have hmem : ∀ u : V, C (Sum.inl u) ∈ avail := by
    intro u
    by_contra h
    simp only [avail, Finset.mem_sdiff, Finset.mem_univ, true_and, used, Finset.mem_image,
      not_not] at h
    obtain ⟨i, hi⟩ := h
    exact C.valid ((addUniversalVertices_adj_inr_left G k i (Sum.inl u)).mpr Sum.inr_ne_inl) hi
  let C' : G.Coloring (Fin (m - k)) :=
    SimpleGraph.Coloring.mk (fun u ↦ e ⟨C (Sum.inl u), hmem u⟩) fun {u v} huv heq ↦ by
      have hsub : (⟨C (Sum.inl u), hmem u⟩ : avail) = ⟨C (Sum.inl v), hmem v⟩ := e.injective heq
      exact C.valid ((addUniversalVertices_adj_inl_inl G k u v).mpr huv) (Subtype.ext_iff.mp hsub)
  have hcm : c ≤ m - k := hc (m - k) ⟨C'⟩
  omega

end UniversalVertices

section NonVacuity

/-- Non-vacuity witness: the complete graph $K_n$ on `Fin n` contains a dominating
$K_n$-model via singleton subgraphs. -/
theorem hasDominatingCliqueModel_top (n : ℕ) :
    HasDominatingCliqueModel (⊤ : SimpleGraph (Fin n)) n := by
  refine ⟨fun i ↦ (⊤ : SimpleGraph (Fin n)).singletonSubgraph i,
    fun _ ↦ SimpleGraph.Subgraph.singletonSubgraph_connected, fun i j hij ↦ ?_,
    fun i j hij v hv ↦ ?_⟩
  · simp [hij]
  · simp only [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨i, by simp, hij.ne⟩

/-- Non-vacuity obstruction: the $5$-cycle $C_5$ contains no dominating $K_4$-model, since every
vertex in the fourth branch set would require at least three distinct neighbors in $C_5$. -/
theorem not_hasDominatingCliqueModel_cycleGraph_five_four :
    ¬ HasDominatingCliqueModel (SimpleGraph.cycleGraph 5) 4 := by
  classical
  rintro ⟨T, hT⟩
  obtain ⟨v, hv⟩ := (hT.connected 3).nonempty
  obtain ⟨u₀, hu₀, hadj₀⟩ := hT.dominates (by decide : (0 : Fin 4) < 3) hv
  obtain ⟨u₁, hu₁, hadj₁⟩ := hT.dominates (by decide : (1 : Fin 4) < 3) hv
  obtain ⟨u₂, hu₂, hadj₂⟩ := hT.dominates (by decide : (2 : Fin 4) < 3) hv
  have h01 : u₀ ≠ u₁ := by
    rintro rfl
    exact Set.disjoint_left.mp (hT.disjoint (by decide : (0 : Fin 4) ≠ 1)) hu₀ hu₁
  have h02 : u₀ ≠ u₂ := by
    rintro rfl
    exact Set.disjoint_left.mp (hT.disjoint (by decide : (0 : Fin 4) ≠ 2)) hu₀ hu₂
  have h12 : u₁ ≠ u₂ := by
    rintro rfl
    exact Set.disjoint_left.mp (hT.disjoint (by decide : (1 : Fin 4) ≠ 2)) hu₁ hu₂
  have hsub : ({u₀, u₁, u₂} : Finset (Fin 5)) ⊆ (SimpleGraph.cycleGraph 5).neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact hadj₀.symm
    · exact hadj₁.symm
    · exact hadj₂.symm
  have hcard : 3 ≤ (SimpleGraph.cycleGraph 5).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc 3 = ({u₀, u₁, u₂} : Finset (Fin 5)).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
          simp [h01, h02]
      _ ≤ ((SimpleGraph.cycleGraph 5).neighborFinset v).card := Finset.card_le_card hsub
  have hdeg : (SimpleGraph.cycleGraph 5).degree v = 2 := by
    fin_cases v <;>
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        decide
  omega

end NonVacuity

end Papers.arxiv_2609_35361
