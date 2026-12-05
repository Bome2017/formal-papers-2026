module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Oleg Pikhurko, Mingyuan Rong,
   Shumin Sun, "Rational codegree Turán density of hypergraphs", arXiv:2601.00758,
   https://arxiv.org/abs/2601.00758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CodegreeTuranLimit
public import PaperLib.Combinatorics.Hypergraph.CopyPacking
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Core Definitions and Codegree Bridges for Rational Codegree Turán Density

Canonical constructions, parameter thresholds, and ordinary codegree Turán limit bridges used in
the formalization of Jun Gao, Oleg Pikhurko, Mingyuan Rong, and Shumin Sun, *Rational codegree
Turán density of hypergraphs* (`arXiv:2601.00758`):

1. **Ordinary codegree Turán bridges**: `minCodegreeTuranDensity_le_of_threshold` and
   `eventually_embeds_of_minCodegree_ge`.
2. **`(s, t)`-extension (`main.tex` Section 2)**: `extensionCollections`, `ExtensionIndex`,
   `extensionChoices`, `extendHypergraph`, `extensionFamily`, and `familyExtension`, with full
   `_def`, `@[simp]` edge-membership, finiteness, and embedding characterizations.
3. **Subsampling threshold `M(δ)` (`main.tex` Section 2)**: `subLargeCodegreeThreshold` and its
   spec/monotonicity API.
4. **Iterated non-`r`-colorable sequence `F_r^k` (`main.tex` Section 3)**: `IteratedColorVertex`,
   `iteratedColorHypergraph`, and edge-membership / `Fintype` / `DecidableEq` instances.
5. **Complete split hypergraph `K^k(t, t)` (`main.tex` Section 4)**: `completeSplitHypergraph` and
   its `2`-colorability and vertex-bound API.
6. **Section 1 open conjecture**: `singleRationalCodegreeDensityConjecture`.

## Main declarations

- `Papers.arxiv_2601_00758.minCodegreeTuranDensity_le_of_threshold`,
  `eventually_embeds_of_minCodegree_ge`
- `Papers.arxiv_2601_00758.extensionCollections`, `ExtensionIndex`, `extensionChoices`,
  `extendHypergraph`, `extensionFamily`, `familyExtension`
- `Papers.arxiv_2601_00758.subLargeCodegreeThreshold`
- `Papers.arxiv_2601_00758.IteratedColorVertex`, `iteratedColorHypergraph`,
  `iteratedColorFinHypergraph`
- `Papers.arxiv_2601_00758.completeSplitHypergraph`, `completeSplitFinHypergraph`
- `Papers.arxiv_2601_00758.singleRationalCodegreeDensityConjecture`

## Source correspondence

All references are to `main.tex` (`arXiv:2601.00758`):

- `Conjecture` (`main.tex:199-201`): `singleRationalCodegreeDensityConjecture`.
- `Definition` (`(s,t)`-extension, `main.tex:235-248`): `extensionCollections`,
  `ExtensionIndex`, `extensionChoices`, `extendHypergraph`, `extensionFamily`, `familyExtension`.
- `M(\delta)` (`main.tex:262-267`): `subLargeCodegreeThreshold`.
- `F_r^k` (`main.tex:465-468`): `IteratedColorVertex`, `iteratedColorHypergraph`.
- `K^k(t, t)` (`main.tex:565`): `completeSplitHypergraph`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti.UniformHypergraph
open scoped Topology

namespace Papers.arxiv_2601_00758

/-! ### 1. Ordinary Codegree Turán Bridges -/

section CodegreeBridges

/-- **Upper-bound threshold criterion** for `minCodegreeTuranDensity`: if `0 ≤ c` and for every
`ε > 0`, every sufficiently large `ℱ`-free `r`-graph on `Fin n` satisfies
`minCodegree < (c + ε) * n`, then `minCodegreeTuranDensity r ℱ ≤ c`. -/
theorem minCodegreeTuranDensity_le_of_threshold {r : ℕ}
    {ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ H : TauCeti.UniformHypergraph r (Fin n), H.IsFree ℱ →
        (H.minCodegree : ℝ) < (c + ε) * (n : ℝ)) :
    minCodegreeTuranDensity r ℱ ≤ c := by
  by_contra hlt
  let ε : ℝ := (minCodegreeTuranDensity r ℱ - c) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith [not_le.mp hlt]
  have hev : ∀ᶠ n in atTop, (minCodegreeTuranNumber r ℱ n : ℝ) / (n : ℝ) ≤ c + ε := by
    filter_upwards [h ε hε, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [div_le_iff₀ hn_pos]
    by_cases hempty : (empty r (Fin n)).IsFree ℱ
    · rcases exists_isFree_minCodegree_eq_minCodegreeTuranNumber hempty with ⟨H, hHfree, hHmin⟩
      rw [← hHmin]
      exact (hn H hHfree).le
    · have hzero : minCodegreeTuranNumber r ℱ n = 0 := by
        rw [minCodegreeTuranNumber_def]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦
          absurd ((mem_freeHypergraphs_iff.mp hH).mono_edges (by simp)) hempty)
      rw [hzero, Nat.cast_zero]
      positivity
  have hlim_le : minCodegreeTuranDensity r ℱ ≤ c + ε :=
    le_of_tendsto (tendsto_minCodegreeTuranNumber_div r ℱ) hev
  dsimp only [ε] at hlim_le
  linarith

/-- **Asymptotic codegree embedding extraction**: for any `r`-graph `F` and `ε > 0`, there exists
`n₀` such that any `r`-graph `G` on an arbitrary finite type `W` with `n₀ ≤ |W|` and
`(γ(F) + ε) * |W| ≤ G.minCodegree` contains a copy of `F`. -/
theorem eventually_embeds_of_minCodegree_ge {r : ℕ} {V : Type*} [Fintype V]
    (F : TauCeti.UniformHypergraph r V) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {W : Type*} [Fintype W] [DecidableEq W] (G : TauCeti.UniformHypergraph r W),
      n₀ ≤ Fintype.card W →
      (singleMinCodegreeTuranDensity F + ε) * (Fintype.card W : ℝ) ≤ (G.minCodegree : ℝ) →
      F.Embeds G := by
  have hev := ((tendsto_singleMinCodegreeTuranNumber_div F).eventually
    (Iio_mem_nhds (show singleMinCodegreeTuranDensity F <
      singleMinCodegreeTuranDensity F + ε by linarith))).and (eventually_ge_atTop 1)
  rcases eventually_atTop.mp hev with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun {W} _ _ G hnW hdeg ↦ ?_⟩
  rcases hn₀ (Fintype.card W) hnW with ⟨hdiv_lt, hW1⟩
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast hW1
  by_contra hnot
  have hGfree : G.IsFree (singletonFamily F) := isFree_singletonFamily_iff.mpr hnot
  have hle : (G.minCodegree : ℝ) ≤
      (singleMinCodegreeTuranNumber F (Fintype.card W) : ℝ) := by
    rw [singleMinCodegreeTuranNumber_def]
    exact_mod_cast minCodegree_le_minCodegreeTuranNumber_of_fintype hGfree
  have hlt : (singleMinCodegreeTuranNumber F (Fintype.card W) : ℝ) <
      (singleMinCodegreeTuranDensity F + ε) * (Fintype.card W : ℝ) :=
    (div_lt_iff₀ hW_pos).mp hdiv_lt
  linarith

end CodegreeBridges

/-! ### 2. The `(s, t)`-Extension of a Hypergraph and Family -/

section Extension

variable {k : ℕ} {V : Type*}

/-- The family `𝒯(V)` of all `s`-element collections of `(k - 1)`-subsets of `V`. -/
def extensionCollections (k : ℕ) (V : Type*) [Fintype V] (s : ℕ) :
    Finset (Finset (Finset V)) :=
  ((univ : Finset V).powersetCard (k - 1)).powersetCard s

/-- Definitional unfolding of `extensionCollections`. -/
lemma extensionCollections_def [Fintype V] (s : ℕ) :
    extensionCollections k V s = ((univ : Finset V).powersetCard (k - 1)).powersetCard s := by
  rfl

/-- Membership in `extensionCollections`. -/
@[simp, grind =] lemma mem_extensionCollections_iff [Fintype V] {s : ℕ}
    {T : Finset (Finset V)} :
    T ∈ extensionCollections k V s ↔
      (∀ Y ∈ T, #Y = k - 1) ∧ #T = s := by
  rw [extensionCollections_def, mem_powersetCard]
  refine ⟨fun ⟨hT, hTs⟩ ↦ ⟨fun Y hY ↦ (mem_powersetCard.mp (hT hY)).2, hTs⟩,
    fun ⟨hY, hTs⟩ ↦ ⟨fun Y hY' ↦ mem_powersetCard.mpr ⟨subset_univ Y, hY Y hY'⟩, hTs⟩⟩

/-- Cardinality of `extensionCollections k V s` equals `(|V|.choose (k - 1)).choose s`. -/
@[simp] lemma card_extensionCollections [Fintype V] (s : ℕ) :
    #(extensionCollections k V s) = ((Fintype.card V).choose (k - 1)).choose s := by
  rw [extensionCollections_def, card_powersetCard, card_powersetCard, card_univ]

/-- Vertex index type for the `r` newly added extension vertices corresponding to elements of
`extensionCollections k V s`. -/
abbrev ExtensionIndex (k : ℕ) (V : Type*) [Fintype V] (s : ℕ) : Type _ :=
  ↥(extensionCollections k V s)

/-- The finite set of all choice tuples `P : ExtensionIndex k V s → Finset (Finset V)` selecting
a `t`-subset `P T ⊆ T` for each `T ∈ 𝒯(V)`. -/
def extensionChoices (k : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (s t : ℕ) :
    Finset (ExtensionIndex k V s → Finset (Finset V)) :=
  Fintype.piFinset fun T ↦ T.1.powersetCard t

/-- Definitional unfolding of `extensionChoices`. -/
lemma extensionChoices_def [Fintype V] [DecidableEq V] (s t : ℕ) :
    extensionChoices k V s t =
      Fintype.piFinset fun T : ExtensionIndex k V s ↦ T.1.powersetCard t := by
  rfl

/-- Membership characterization for `extensionChoices`. -/
@[simp, grind =] lemma mem_extensionChoices_iff [Fintype V] [DecidableEq V] {s t : ℕ}
    {P : ExtensionIndex k V s → Finset (Finset V)} :
    P ∈ extensionChoices k V s t ↔ ∀ T : ExtensionIndex k V s, P T ⊆ T.1 ∧ #(P T) = t := by
  rw [extensionChoices_def, Fintype.mem_piFinset]
  simp only [mem_powersetCard]

/-- The `k`-uniform hypergraph `F(P)` on `V ⊕ ExtensionIndex k V s` obtained from `F` (`1 ≤ k`)
by adjoining one vertex `Sum.inr T` for each `T ∈ 𝒯(V)` and adding edges `{v_T} ∪ Y` for all
`Y ∈ P T`. -/
def extendHypergraph [Fintype V] [DecidableEq V] (hk : 1 ≤ k)
    (F : TauCeti.UniformHypergraph k V) (s t : ℕ)
    (P : ExtensionIndex k V s → Finset (Finset V)) (hP : P ∈ extensionChoices k V s t) :
    TauCeti.UniformHypergraph k (V ⊕ ExtensionIndex k V s) where
  edges :=
    F.edges.image (Finset.map Function.Embedding.inl) ∪
      (univ : Finset (ExtensionIndex k V s)).biUnion fun T ↦
        (P T).image fun Y ↦ insert (Sum.inr T) (Y.map Function.Embedding.inl)
  edge_card e he := by
    rcases mem_union.mp he with heF | heExt
    · rcases mem_image.mp heF with ⟨e₀, he₀, rfl⟩
      rw [card_map]
      exact F.edge_card e₀ he₀
    · rcases mem_biUnion.mp heExt with ⟨T, _, heT⟩
      rcases mem_image.mp heT with ⟨Y, hY, rfl⟩
      have hnot : Sum.inr T ∉ Y.map Function.Embedding.inl := by
        simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
          exists_false, not_false_eq_true]
      have hYT : Y ∈ T.1 := (mem_extensionChoices_iff.mp hP T).1 hY
      have hYc : #Y = k - 1 := (mem_extensionCollections_iff.mp T.2).1 Y hYT
      rw [card_insert_of_notMem hnot, card_map, hYc]
      omega

/-- Edge finset of `extendHypergraph`. -/
lemma edges_extendHypergraph [Fintype V] [DecidableEq V] (hk : 1 ≤ k)
    (F : TauCeti.UniformHypergraph k V) (s t : ℕ)
    (P : ExtensionIndex k V s → Finset (Finset V)) (hP : P ∈ extensionChoices k V s t) :
    (extendHypergraph hk F s t P hP).edges =
      F.edges.image (Finset.map Function.Embedding.inl) ∪
        (univ : Finset (ExtensionIndex k V s)).biUnion fun T ↦
          (P T).image fun Y ↦ insert (Sum.inr T) (Y.map Function.Embedding.inl) := by
  rfl

/-- Membership characterization for edges of `extendHypergraph`. -/
@[simp, grind =] lemma mem_edges_extendHypergraph_iff [Fintype V] [DecidableEq V] {hk : 1 ≤ k}
    {F : TauCeti.UniformHypergraph k V} {s t : ℕ}
    {P : ExtensionIndex k V s → Finset (Finset V)} {hP : P ∈ extensionChoices k V s t}
    {e : Finset (V ⊕ ExtensionIndex k V s)} :
    e ∈ (extendHypergraph hk F s t P hP).edges ↔
      (∃ e₀ ∈ F.edges, e₀.map Function.Embedding.inl = e) ∨
        ∃ (T : ExtensionIndex k V s) (Y : Finset V),
          Y ∈ P T ∧ insert (Sum.inr T) (Y.map Function.Embedding.inl) = e := by
  simp only [edges_extendHypergraph, mem_union, mem_image, mem_biUnion, mem_univ, true_and]

/-- Embedding `extendHypergraph hk F s t P hP` into `G` transfers `F` via `f ∘ Sum.inl` and places
each `f (Sum.inr T)` in `G.neighborhood (Y.image (f ∘ Sum.inl))` for all `Y ∈ P T`. -/
theorem embeds_extendHypergraph_elim {W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {hk : 1 ≤ k} {F : TauCeti.UniformHypergraph k V} {s t : ℕ}
    {P : ExtensionIndex k V s → Finset (Finset V)} {hP : P ∈ extensionChoices k V s t}
    {G : TauCeti.UniformHypergraph k W}
    (hemb : (extendHypergraph hk F s t P hP).Embeds G) :
    ∃ f : V ⊕ ExtensionIndex k V s → W,
      F.IsEmbed G (f ∘ Sum.inl) ∧
      Function.Injective f ∧
      ∀ (T : ExtensionIndex k V s) (Y : Finset V), Y ∈ P T →
        f (Sum.inr T) ∈ G.neighborhood (Y.image (f ∘ Sum.inl)) := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine ⟨f, isEmbed_iff.mpr ⟨hfinj.comp Sum.inl_injective, isHom_iff.mpr fun e heF ↦ ?_⟩,
    hfinj, fun T Y hY ↦ ?_⟩
  · have heExt : e.map Function.Embedding.inl ∈ (extendHypergraph hk F s t P hP).edges :=
      mem_edges_extendHypergraph_iff.mpr (Or.inl ⟨e, heF, rfl⟩)
    have himg : (e.map Function.Embedding.inl).image f = e.image (f ∘ Sum.inl) := by
      rw [map_eq_image, image_image]; rfl
    simpa [himg] using (isHom_iff.mp hfhom) _ heExt
  · have hYT : Y ∈ T.1 := (mem_extensionChoices_iff.mp hP T).1 hY
    have hYc : #Y = k - 1 := (mem_extensionCollections_iff.mp T.2).1 Y hYT
    have hcard : #(Y.image (f ∘ Sum.inl)) = k - 1 := by
      rwa [card_image_of_injective _ (hfinj.comp Sum.inl_injective)]
    rw [G.mem_neighborhood_iff_insert hk hcard]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases mem_image.mp hmem with ⟨v, _, hv⟩
      exact Sum.inl_ne_inr (hfinj hv)
    · have heExt : insert (Sum.inr T) (Y.map Function.Embedding.inl) ∈
          (extendHypergraph hk F s t P hP).edges :=
        mem_edges_extendHypergraph_iff.mpr (Or.inr ⟨T, Y, hY, rfl⟩)
      have himg : (insert (Sum.inr T) (Y.map Function.Embedding.inl)).image f =
          insert (f (Sum.inr T)) (Y.image (f ∘ Sum.inl)) := by
        rw [image_insert, map_eq_image, image_image]; rfl
      simpa [himg] using (isHom_iff.mp hfhom) _ heExt

/-- The `(s, t)`-extension family `F(s, t)` over standard `Fin m` vertices. -/
noncomputable def extensionFamily [Fintype V] [DecidableEq V] (hk : 1 ≤ k)
    (F : TauCeti.UniformHypergraph k V) (s t : ℕ) :
    Set (Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m)) :=
  {H | ∃ (P : ExtensionIndex k V s → Finset (Finset V)) (hP : P ∈ extensionChoices k V s t),
    H = ⟨Fintype.card (V ⊕ ExtensionIndex k V s),
      (extendHypergraph hk F s t P hP).mapEquiv (Fintype.equivFin (V ⊕ ExtensionIndex k V s))⟩}

/-- Definitional unfolding of `extensionFamily`. -/
lemma extensionFamily_def [Fintype V] [DecidableEq V] (hk : 1 ≤ k)
    (F : TauCeti.UniformHypergraph k V) (s t : ℕ) :
    extensionFamily hk F s t =
      {H | ∃ (P : ExtensionIndex k V s → Finset (Finset V)) (hP : P ∈ extensionChoices k V s t),
        H = ⟨Fintype.card (V ⊕ ExtensionIndex k V s),
          (extendHypergraph hk F s t P hP).mapEquiv
            (Fintype.equivFin (V ⊕ ExtensionIndex k V s))⟩} := by
  rfl

/-- `extensionFamily hk F s t` is finite. -/
theorem extensionFamily_finite [Fintype V] [DecidableEq V] (hk : 1 ≤ k)
    (F : TauCeti.UniformHypergraph k V) (s t : ℕ) :
    (extensionFamily hk F s t).Finite := by
  rw [extensionFamily_def]
  have himg : {H : Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m) |
      ∃ (P : ExtensionIndex k V s → Finset (Finset V)) (hP : P ∈ extensionChoices k V s t),
        H = ⟨Fintype.card (V ⊕ ExtensionIndex k V s),
          (extendHypergraph hk F s t P hP).mapEquiv
            (Fintype.equivFin (V ⊕ ExtensionIndex k V s))⟩} =
      (fun x : ↥(extensionChoices k V s t) ↦
        (⟨Fintype.card (V ⊕ ExtensionIndex k V s),
          (extendHypergraph hk F s t x.1 x.2).mapEquiv
            (Fintype.equivFin (V ⊕ ExtensionIndex k V s))⟩ :
          Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m))) '' Set.univ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨P, hP, h⟩ ↦ ⟨P, hP, h.symm⟩, fun ⟨P, hP, h⟩ ↦ ⟨P, hP, h.symm⟩⟩
  rw [himg]
  exact Set.finite_univ.image _

/-- Membership in `extensionFamily` embeds iff `extendHypergraph` embeds. -/
lemma mem_extensionFamily_embeds_iff [Fintype V] [DecidableEq V] {W : Type*} [DecidableEq W]
    {hk : 1 ≤ k} {F : TauCeti.UniformHypergraph k V} {s t : ℕ}
    {G : TauCeti.UniformHypergraph k W} :
    (∃ H ∈ extensionFamily hk F s t, H.2.Embeds G) ↔
      ∃ (P : ExtensionIndex k V s → Finset (Finset V)) (hP : P ∈ extensionChoices k V s t),
        (extendHypergraph hk F s t P hP).Embeds G := by
  rw [extensionFamily_def]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, hemb⟩
    let φ := Fintype.equivFin (V ⊕ ExtensionIndex k V s)
    exact ⟨P, hP, isIso_comp_embeds
      (isIso_iff.mpr ⟨(extendHypergraph hk F s t P hP).isoMapEquiv φ⟩) hemb⟩
  · rintro ⟨P, hP, hemb⟩
    let φ := Fintype.equivFin (V ⊕ ExtensionIndex k V s)
    refine ⟨_, ⟨P, hP, rfl⟩,
      isIso_comp_embeds (isIso_iff.mpr ⟨((extendHypergraph hk F s t P hP).isoMapEquiv φ).symm⟩)
        hemb⟩

/-- The `(s, t)`-extension `ℱ(s, t)` of a family `ℱ` of `k`-graphs. -/
noncomputable def familyExtension (hk : 1 ≤ k)
    (ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m))) (s t : ℕ) :
    Set (Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m)) :=
  ⋃ G ∈ ℱ, extensionFamily hk G.2 s t

/-- Definitional unfolding of `familyExtension`. -/
lemma familyExtension_def (hk : 1 ≤ k)
    (ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m))) (s t : ℕ) :
    familyExtension hk ℱ s t = ⋃ G ∈ ℱ, extensionFamily hk G.2 s t := by
  rfl

/-- `familyExtension hk ℱ s t` is finite whenever `ℱ` is finite. -/
theorem familyExtension_finite (hk : 1 ≤ k)
    {ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m))} (hℱ : ℱ.Finite) (s t : ℕ) :
    (familyExtension hk ℱ s t).Finite := by
  rw [familyExtension_def]
  exact hℱ.biUnion fun _ _ ↦ extensionFamily_finite hk _ s t

/-- Characterization of freeness with respect to `familyExtension`. -/
lemma isFree_familyExtension_iff {W : Type*} [DecidableEq W] {hk : 1 ≤ k}
    {ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m))} {s t : ℕ}
    {G : TauCeti.UniformHypergraph k W} :
    G.IsFree (familyExtension hk ℱ s t) ↔
      ∀ (m : ℕ) (F : TauCeti.UniformHypergraph k (Fin m)), ⟨m, F⟩ ∈ ℱ →
        ∀ (P : ExtensionIndex k (Fin m) s → Finset (Finset (Fin m)))
          (hP : P ∈ extensionChoices k (Fin m) s t),
          ¬ (extendHypergraph hk F s t P hP).Embeds G := by
  rw [isFree_iff]
  constructor
  · intro hfree m F hF P hP hemb
    have hex : ∃ H ∈ extensionFamily hk F s t, H.2.Embeds G :=
      mem_extensionFamily_embeds_iff.mpr ⟨P, hP, hemb⟩
    rcases hex with ⟨H, hH, hHemb⟩
    exact hfree H (by rw [familyExtension_def]; exact Set.mem_biUnion hF hH) hHemb
  · intro h ⟨n, H⟩ hH hHemb
    rw [familyExtension_def, Set.mem_iUnion₂] at hH
    rcases hH with ⟨⟨m, F⟩, hF, hHF⟩
    have hex : ∃ (P : ExtensionIndex k (Fin m) s → Finset (Finset (Fin m)))
        (hP : P ∈ extensionChoices k (Fin m) s t), (extendHypergraph hk F s t P hP).Embeds G :=
      mem_extensionFamily_embeds_iff.mp ⟨⟨n, H⟩, hHF, hHemb⟩
    rcases hex with ⟨P, hP, hemb⟩
    exact h m F hF P hP hemb

/-- The common number of vertices of every hypergraph in `ℱ(s, t)` when every member of `ℱ` has
`m` vertices. -/
def extensionVertexCount (k m s : ℕ) : ℕ :=
  m + (m.choose (k - 1)).choose s

/-- Definitional unfolding of `extensionVertexCount`. -/
lemma extensionVertexCount_def (k m s : ℕ) :
    extensionVertexCount k m s = m + (m.choose (k - 1)).choose s := by
  rfl

/-- `Fintype.card (Fin m ⊕ ExtensionIndex k (Fin m) s) = extensionVertexCount k m s`. -/
lemma card_sum_extensionIndex (k m s : ℕ) :
    Fintype.card (Fin m ⊕ ExtensionIndex k (Fin m) s) = extensionVertexCount k m s := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_extensionCollections,
    Fintype.card_fin, extensionVertexCount_def]

end Extension

/-! ### 3. Subsampling Threshold `M(δ)` -/

section SubsamplingThreshold

/-- Existence of the threshold `M(δ)` for any `k : ℕ` and `0 < δ`. -/
theorem exists_subLargeCodegreeThreshold (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      2 * ((k : ℝ) - 1) / δ ≤ (m : ℝ) ∧
        (m.choose (k - 1) : ℝ) * Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) ≤ 1 / 2 := by
  let q : ℝ := Real.exp (δ ^ 2 / 12)
  have hq : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
  have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ (k - 1)) / q ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (k - 1) hq
  let C : ℝ := Real.exp (δ ^ 2 * ((k : ℝ) - 1) / 12)
  have hC : 0 < C := Real.exp_pos _
  have hmul : Tendsto (fun m : ℕ ↦ C * (((m : ℝ) ^ (k - 1)) / q ^ m)) atTop (𝓝 0) := by
    simpa [mul_zero] using hlim.const_mul C
  rcases eventually_atTop.mp (hmul.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) with
    ⟨M₁, hM₁⟩
  let M₂ : ℕ := Nat.ceil (2 * ((k : ℝ) - 1) / δ)
  refine ⟨max M₁ M₂, fun m hm ↦ ⟨?_, ?_⟩⟩
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm))
  · have hchoose : (m.choose (k - 1) : ℝ) ≤ (m : ℝ) ^ (k - 1) := by
      exact_mod_cast (Nat.descFactorial_le_pow m (k - 1)).trans' (by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos (k - 1)))
    have hexp : Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) = C / q ^ m := by
      dsimp only [C, q]
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      ring
    have hM₁' := hM₁ m (le_trans (le_max_left _ _) hm)
    rw [hexp]
    calc (m.choose (k - 1) : ℝ) * (C / q ^ m)
        ≤ (m : ℝ) ^ (k - 1) * (C / q ^ m) := by gcongr
      _ = C * (((m : ℝ) ^ (k - 1)) / q ^ m) := by ring
      _ ≤ 1 / 2 := hM₁'

/-- The smallest integer `M(δ)` such that every `m ≥ M(δ)` satisfies `m ≥ 2(k - 1) / δ` and
`m.choose (k - 1) * exp (-δ ^ 2 * (m - k + 1) / 12) ≤ 1 / 2`. -/
noncomputable def subLargeCodegreeThreshold (k : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if hδ : 0 < δ then
    Nat.find (exists_subLargeCodegreeThreshold k hδ)
  else 0

/-- Definitional unfolding of `subLargeCodegreeThreshold`. -/
lemma subLargeCodegreeThreshold_def (k : ℕ) (δ : ℝ) :
    subLargeCodegreeThreshold k δ = by
      classical
      exact if hδ : 0 < δ then Nat.find (exists_subLargeCodegreeThreshold k hδ) else 0 := by
  rfl

/-- Characterization of `subLargeCodegreeThreshold` for `0 < δ`. -/
theorem subLargeCodegreeThreshold_spec {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : subLargeCodegreeThreshold k δ ≤ m) :
    2 * ((k : ℝ) - 1) / δ ≤ (m : ℝ) ∧
      (m.choose (k - 1) : ℝ) * Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) ≤ 1 / 2 := by
  classical
  rw [subLargeCodegreeThreshold_def] at hm
  split_ifs at hm
  exact Nat.find_spec (exists_subLargeCodegreeThreshold k hδ) m hm

/-- `subLargeCodegreeThreshold` is antitone in `δ` on `(0, ∞)`. -/
theorem subLargeCodegreeThreshold_anti {k : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    subLargeCodegreeThreshold k δ₂ ≤ subLargeCodegreeThreshold k δ₁ := by
  classical
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  rw [subLargeCodegreeThreshold_def, subLargeCodegreeThreshold_def]
  split_ifs
  refine Nat.find_le fun m hm ↦ ?_
  have h1 := Nat.find_spec (exists_subLargeCodegreeThreshold k hδ₁) m hm
  have hkm : k - 1 ≤ m ∨ m < k - 1 := le_or_gt (k - 1) m
  constructor
  · rcases k with _ | _ | k'
    · exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ₂.le).trans (Nat.cast_nonneg m)
    · norm_num
    · exact (div_le_div_of_nonneg_left (by push_cast; linarith) hδ₁ hle).trans h1.1
  · rcases hkm with hkm | hlt
    · have hexp_le :
          Real.exp (-δ₂ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) ≤
            Real.exp (-δ₁ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) := by
        apply Real.exp_le_exp.mpr
        have hmk : 0 ≤ (m : ℝ) - (k : ℝ) + 1 := by
          rcases k with _ | k'
          · simp only [Nat.cast_zero, sub_zero]; positivity
          · have h' : (k' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by simpa using hkm : k' ≤ m)
            simp only [Nat.cast_add, Nat.cast_one]; linarith
        have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := by nlinarith
        nlinarith
      exact (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)).trans h1.2
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      norm_num

end SubsamplingThreshold

/-! ### 4. Iterated Non-`r`-Colorable Hypergraph Sequence `F_r^k` -/

section IteratedSequence

/-- Vertex type for the `k`-uniform hypergraph `F_r^k` (`0, 1` give a single edge on `Fin k`, and
`r + 2` carries `S ⊔ (X × V(F_{r+1}^k))`). -/
@[expose] def IteratedColorVertex (k : ℕ) : ℕ → Type
  | 0 => Fin k
  | 1 => Fin k
  | r + 2 =>
      Fin ((r + 2) * (k - 2) + 1) ⊕
        ({X : Finset (Fin ((r + 2) * (k - 2) + 1)) // #X = k - 1} × IteratedColorVertex k (r + 1))

instance instFintypeIteratedColorVertex (k : ℕ) : (r : ℕ) → Fintype (IteratedColorVertex k r)
  | 0 => inferInstanceAs (Fintype (Fin k))
  | 1 => inferInstanceAs (Fintype (Fin k))
  | r + 2 =>
      let _ := instFintypeIteratedColorVertex k (r + 1)
      inferInstanceAs (Fintype (Fin ((r + 2) * (k - 2) + 1) ⊕
        ({X : Finset (Fin ((r + 2) * (k - 2) + 1)) // #X = k - 1} ×
          IteratedColorVertex k (r + 1))))

instance instDecidableEqIteratedColorVertex (k : ℕ) :
    (r : ℕ) → DecidableEq (IteratedColorVertex k r)
  | 0 => inferInstanceAs (DecidableEq (Fin k))
  | 1 => inferInstanceAs (DecidableEq (Fin k))
  | r + 2 =>
      let _ := instDecidableEqIteratedColorVertex k (r + 1)
      inferInstanceAs (DecidableEq (Fin ((r + 2) * (k - 2) + 1) ⊕
        ({X : Finset (Fin ((r + 2) * (k - 2) + 1)) // #X = k - 1} ×
          IteratedColorVertex k (r + 1))))

/-- Canonical embedding of a copy of `W` at index `X` into `Fin s ⊕ ({X // #X = k - 1} × W)`. -/
@[expose] def iteratedColorStepInr (k s : ℕ) {W : Type*}
    (X : {X : Finset (Fin s) // #X = k - 1}) :
    W ↪ Fin s ⊕ ({X : Finset (Fin s) // #X = k - 1} × W) :=
  ⟨fun v ↦ Sum.inr (X, v), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩

@[simp] lemma iteratedColorStepInr_apply (k s : ℕ) {W : Type*}
    (X : {X : Finset (Fin s) // #X = k - 1}) (v : W) :
    iteratedColorStepInr k s X v = Sum.inr (X, v) := by rfl

/-- Canonical embedding of the `X`-th copy of `F_{r+1}^k` into `F_{r+2}^k`. -/
abbrev iteratedColorInr (k r : ℕ)
    (X : {X : Finset (Fin ((r + 2) * (k - 2) + 1)) // #X = k - 1}) :
    IteratedColorVertex k (r + 1) ↪ IteratedColorVertex k (r + 2) :=
  iteratedColorStepInr k ((r + 2) * (k - 2) + 1) X

/-- Helper constructing the step hypergraph `F_{r+2}^k` on `Fin s ⊕ ({X // #X = k - 1} × W)`. -/
private def iteratedColorStep (k : ℕ) (hk : 1 ≤ k) (s : ℕ) {W : Type*}
    [Fintype W] [DecidableEq W] (prev : TauCeti.UniformHypergraph k W) :
    TauCeti.UniformHypergraph k (Fin s ⊕ ({X : Finset (Fin s) // #X = k - 1} × W)) :=
  let XType := {X : Finset (Fin s) // #X = k - 1}
  let linkEdges : Finset (Finset (Fin s ⊕ (XType × W))) :=
    (univ : Finset XType).biUnion fun X ↦
      (univ : Finset W).image fun v ↦
        insert (Sum.inr (X, v)) (X.1.map Function.Embedding.inl)
  let copyEdges : Finset (Finset (Fin s ⊕ (XType × W))) :=
    (univ : Finset XType).biUnion fun X ↦
      prev.edges.image fun e ↦ e.map (iteratedColorStepInr k s X)
  { edges := linkEdges ∪ copyEdges
    edge_card := fun e he ↦ by
      rcases mem_union.mp he with heL | heC
      · rcases mem_biUnion.mp heL with ⟨X, _, heX⟩
        rcases mem_image.mp heX with ⟨v, _, rfl⟩
        have hnot : Sum.inr (X, v) ∉ X.1.map Function.Embedding.inl := by
          simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
            exists_false, not_false_eq_true]
        rw [card_insert_of_notMem hnot, card_map, X.2]
        omega
      · rcases mem_biUnion.mp heC with ⟨X, _, heX⟩
        rcases mem_image.mp heX with ⟨e₀, he₀, rfl⟩
        rw [card_map]
        exact prev.edge_card e₀ he₀ }

private lemma mem_edges_iteratedColorStep_iff (k : ℕ) (hk : 1 ≤ k) (s : ℕ) {W : Type*}
    [Fintype W] [DecidableEq W] (prev : TauCeti.UniformHypergraph k W)
    {e : Finset (Fin s ⊕ ({X : Finset (Fin s) // #X = k - 1} × W))} :
    e ∈ (iteratedColorStep k hk s prev).edges ↔
      (∃ (X : {X : Finset (Fin s) // #X = k - 1}) (v : W),
         insert (Sum.inr (X, v)) (X.1.map Function.Embedding.inl) = e) ∨
      (∃ (X : {X : Finset (Fin s) // #X = k - 1}) (e₀ : Finset W),
         e₀ ∈ prev.edges ∧ e₀.map (iteratedColorStepInr k s X) = e) := by
  dsimp only [iteratedColorStep]
  simp only [mem_union, mem_biUnion, mem_univ, mem_image, true_and]

/-- The `k`-uniform hypergraph `F_r^k` (`1 ≤ k`, `1 ≤ r`) from Section 3 of `arXiv:2601.00758`:
`F_1^k` is a single `k`-edge, and for `r ≥ 2`, `F_r^k` joins each `(k - 1)`-subset `X` of a core
`S` of size `r(k - 2) + 1` to every vertex of its disjoint copy `X̃ ≅ F_{r-1}^k`. -/
def iteratedColorHypergraph (k : ℕ) (hk : 1 ≤ k) :
    (r : ℕ) → TauCeti.UniformHypergraph k (IteratedColorVertex k r)
  | 0 => complete k (Fin k)
  | 1 => complete k (Fin k)
  | r + 2 =>
      iteratedColorStep k hk ((r + 2) * (k - 2) + 1) (iteratedColorHypergraph k hk (r + 1))

/-- Definitional unfolding of `iteratedColorHypergraph` at `r = 1`. -/
lemma iteratedColorHypergraph_one (k : ℕ) (hk : 1 ≤ k) :
    iteratedColorHypergraph k hk 1 = complete k (Fin k) := by
  rfl

/-- Membership characterization for edges of `F_{r+2}^k`. -/
@[simp, grind =] lemma mem_edges_iteratedColorHypergraph_add_two (k : ℕ) (hk : 1 ≤ k) (r : ℕ)
    {e : Finset (IteratedColorVertex k (r + 2))} :
    e ∈ (iteratedColorHypergraph k hk (r + 2)).edges ↔
      (∃ (X : {X : Finset (Fin ((r + 2) * (k - 2) + 1)) // #X = k - 1})
         (v : IteratedColorVertex k (r + 1)),
         insert (Sum.inr (X, v)) (X.1.map Function.Embedding.inl) = e) ∨
      (∃ (X : {X : Finset (Fin ((r + 2) * (k - 2) + 1)) // #X = k - 1})
         (e₀ : Finset (IteratedColorVertex k (r + 1))),
         e₀ ∈ (iteratedColorHypergraph k hk (r + 1)).edges ∧
           e₀.map (iteratedColorInr k r X) = e) :=
  mem_edges_iteratedColorStep_iff k hk ((r + 2) * (k - 2) + 1)
    (iteratedColorHypergraph k hk (r + 1))

/-- The `Fin m` standard-vertex hypergraph isomorphic to `F_r^k`. -/
noncomputable def iteratedColorFinHypergraph (k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    TauCeti.UniformHypergraph k (Fin (Fintype.card (IteratedColorVertex k r))) :=
  (iteratedColorHypergraph k hk r).mapEquiv (Fintype.equivFin (IteratedColorVertex k r))

/-- `iteratedColorHypergraph k hk r` is isomorphic to `iteratedColorFinHypergraph k hk r`. -/
lemma isIso_iteratedColorHypergraph_fin (k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    (iteratedColorHypergraph k hk r).IsIso (iteratedColorFinHypergraph k hk r) :=
  isIso_iff.mpr ⟨(iteratedColorHypergraph k hk r).isoMapEquiv
    (Fintype.equivFin (IteratedColorVertex k r))⟩

end IteratedSequence

/-! ### 5. Complete Split Hypergraph `K^k(t, t)` -/

section CompleteSplit

/-- The complete split `k`-graph `K^k(t, t)` on `Fin t ⊕ Fin t`: edges are `k`-subsets meeting
either the left part (`Fin t`) or the right part (`Fin t`) in exactly `1` vertex. -/
def completeSplitHypergraph (k t : ℕ) : TauCeti.UniformHypergraph k (Fin t ⊕ Fin t) where
  edges := (univ : Finset (Fin t ⊕ Fin t)).powersetCard k |>.filter fun e ↦
    #(e.filter fun x ↦ x.isLeft = true) = 1 ∨ #(e.filter fun x ↦ x.isRight = true) = 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Edge finset of `completeSplitHypergraph k t`. -/
lemma edges_completeSplitHypergraph (k t : ℕ) :
    (completeSplitHypergraph k t).edges =
      ((univ : Finset (Fin t ⊕ Fin t)).powersetCard k |>.filter fun e ↦
        #(e.filter fun x ↦ x.isLeft = true) = 1 ∨ #(e.filter fun x ↦ x.isRight = true) = 1) := by
  rfl

/-- Membership characterization for edges of `completeSplitHypergraph k t`. -/
@[simp, grind =] lemma mem_edges_completeSplitHypergraph_iff {k t : ℕ}
    {e : Finset (Fin t ⊕ Fin t)} :
    e ∈ (completeSplitHypergraph k t).edges ↔
      #e = k ∧ (#(e.filter fun x ↦ x.isLeft = true) = 1 ∨
        #(e.filter fun x ↦ x.isRight = true) = 1) := by
  rw [edges_completeSplitHypergraph, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, h⟩ ↦ ⟨hc, h⟩, fun ⟨hc, h⟩ ↦ ⟨⟨subset_univ e, hc⟩, h⟩⟩

/-- When `2 ≤ k`, `K^k(t, t)` is properly `2`-colorable. -/
theorem isColorable_two_completeSplitHypergraph {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    (completeSplitHypergraph k t).IsColorable 2 := by
  rw [isColorable_iff]
  refine ⟨fun v ↦ if v.isLeft then 0 else 1, fun e he ↦ ?_⟩
  rcases mem_edges_completeSplitHypergraph_iff.mp he with ⟨hec, h1 | h1⟩
  · rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
    have huL : u ∈ e.filter fun x ↦ x.isLeft = true := hu ▸ mem_singleton_self u
    have hu_e : u ∈ e := (mem_filter.mp huL).1
    have hu_left : u.isLeft = true := (mem_filter.mp huL).2
    have hdiff : 0 < #(e \ {u}) := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hu_e), card_singleton, hec]; omega
    rcases Finset.card_pos.mp hdiff with ⟨v, hv⟩
    rcases mem_sdiff.mp hv with ⟨hve, hvu⟩
    have hv_not : ¬ v.isLeft := fun hvl ↦ by
      have hvL : v ∈ e.filter fun x ↦ x.isLeft = true := mem_filter.mpr ⟨hve, hvl⟩
      rw [hu, mem_singleton] at hvL
      exact hvu (mem_singleton.mpr hvL)
    exact ⟨u, hu_e, v, hve, by simp [hu_left, hv_not]⟩
  · rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
    have huR : u ∈ e.filter fun x ↦ x.isRight = true := hu ▸ mem_singleton_self u
    have hu_e : u ∈ e := (mem_filter.mp huR).1
    have hu_right : u.isRight = true := (mem_filter.mp huR).2
    have hdiff : 0 < #(e \ {u}) := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hu_e), card_singleton, hec]; omega
    rcases Finset.card_pos.mp hdiff with ⟨v, hv⟩
    rcases mem_sdiff.mp hv with ⟨hve, hvu⟩
    have hv_not : ¬ v.isRight := fun hvr ↦ by
      have hvR : v ∈ e.filter fun x ↦ x.isRight = true := mem_filter.mpr ⟨hve, hvr⟩
      rw [hu, mem_singleton] at hvR
      exact hvu (mem_singleton.mpr hvR)
    have huL : ¬ u.isLeft := by cases u <;> simp at hu_right ⊢
    have hvL : v.isLeft := by cases v <;> simp at hv_not ⊢
    exact ⟨u, hu_e, v, hve, by simp [huL, hvL]⟩

/-- If `K^k(t, t)` (`2 ≤ k`) has a nonempty edge set, then `k - 1 ≤ t`. -/
theorem sub_one_le_of_edges_nonempty_completeSplit {k t : ℕ} (hk : 2 ≤ k)
    (hne : (completeSplitHypergraph k t).edges.Nonempty) : k - 1 ≤ t := by
  rcases hne with ⟨e, he⟩
  rcases mem_edges_completeSplitHypergraph_iff.mp he with ⟨hec, h1 | h1⟩
  · have hpart :
        #(e.filter fun x ↦ x.isLeft = true) + #(e.filter fun x ↦ x.isRight = true) = #e := by
      have hdisj : Disjoint (e.filter fun x ↦ x.isLeft = true)
          (e.filter fun x ↦ x.isRight = true) :=
        disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          have := (mem_filter.mp hx₁).2
          have := (mem_filter.mp hx₂).2
          cases x <;> simp at *
      rw [← card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [mem_union, mem_filter]
      cases x <;> simp
    have hr_card : #(e.filter fun x ↦ x.isRight = true) = k - 1 := by omega
    have hinj : #(e.filter fun x ↦ x.isRight = true) ≤ t := by
      have hsub : (e.filter fun x ↦ x.isRight = true) ⊆
          (univ : Finset (Fin t)).image Sum.inr := fun x hx ↦ by
        rcases x with a | b
        · simp only [mem_filter, Sum.isRight_inl, Bool.false_eq_true, and_false] at hx
        · exact mem_image_of_mem Sum.inr (mem_univ b)
      exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp))
    omega
  · have hpart :
        #(e.filter fun x ↦ x.isLeft = true) + #(e.filter fun x ↦ x.isRight = true) = #e := by
      have hdisj : Disjoint (e.filter fun x ↦ x.isLeft = true)
          (e.filter fun x ↦ x.isRight = true) :=
        disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          have := (mem_filter.mp hx₁).2
          have := (mem_filter.mp hx₂).2
          cases x <;> simp at *
      rw [← card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [mem_union, mem_filter]
      cases x <;> simp
    have hl_card : #(e.filter fun x ↦ x.isLeft = true) = k - 1 := by omega
    have hinj : #(e.filter fun x ↦ x.isLeft = true) ≤ t := by
      have hsub : (e.filter fun x ↦ x.isLeft = true) ⊆
          (univ : Finset (Fin t)).image Sum.inl := fun x hx ↦ by
        rcases x with a | b
        · exact mem_image_of_mem Sum.inl (mem_univ a)
        · simp only [mem_filter, Sum.isLeft_inr, Bool.false_eq_true, and_false] at hx
      exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp))
    omega

/-- The `Fin (2 * t)` standard-vertex hypergraph isomorphic to `K^k(t, t)`. -/
noncomputable def completeSplitFinHypergraph (k t : ℕ) :
    TauCeti.UniformHypergraph k (Fin (Fintype.card (Fin t ⊕ Fin t))) :=
  (completeSplitHypergraph k t).mapEquiv (Fintype.equivFin (Fin t ⊕ Fin t))

/-- `completeSplitHypergraph k t` is isomorphic to `completeSplitFinHypergraph k t`. -/
lemma isIso_completeSplitHypergraph_fin (k t : ℕ) :
    (completeSplitHypergraph k t).IsIso (completeSplitFinHypergraph k t) :=
  isIso_iff.mpr ⟨(completeSplitHypergraph k t).isoMapEquiv (Fintype.equivFin (Fin t ⊕ Fin t))⟩

end CompleteSplit

/-! ### 6. Section 1 Open Conjecture -/

section OpenConjecture

/-- Open conjecture from Section 1 (`arXiv:2601.00758`): for every `k ≥ 3` and every rational
number `α ∈ [0, 1)`, there exists a single `k`-uniform hypergraph `F` with `γ(F) = α`. -/
def singleRationalCodegreeDensityConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ α : ℚ, 0 ≤ α → α < 1 →
    ∃ (m : ℕ) (F : TauCeti.UniformHypergraph k (Fin m)),
      singleMinCodegreeTuranDensity F = (α : ℝ)

/-- Definitional unfolding of `singleRationalCodegreeDensityConjecture`. -/
lemma singleRationalCodegreeDensityConjecture_def :
    singleRationalCodegreeDensityConjecture =
      (∀ k : ℕ, 3 ≤ k → ∀ α : ℚ, 0 ≤ α → α < 1 →
        ∃ (m : ℕ) (F : TauCeti.UniformHypergraph k (Fin m)),
          singleMinCodegreeTuranDensity F = (α : ℝ)) := by
  rfl

/-- Equational characterization of `singleRationalCodegreeDensityConjecture`. -/
@[simp] lemma singleRationalCodegreeDensityConjecture_iff :
    singleRationalCodegreeDensityConjecture ↔
      ∀ k : ℕ, 3 ≤ k → ∀ α : ℚ, 0 ≤ α → α < 1 →
        ∃ (m : ℕ) (F : TauCeti.UniformHypergraph k (Fin m)),
          singleMinCodegreeTuranDensity F = (α : ℝ) := by
  rfl

end OpenConjecture

end Papers.arxiv_2601_00758
