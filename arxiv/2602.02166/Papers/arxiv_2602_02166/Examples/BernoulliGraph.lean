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

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.Expansion.BasicSubgraphs

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Uniform Graph Embeddings and Bernoulli Community Laws

This module develops deterministic degree invariants of injective graph pushforwards
`SimpleGraph.map`, the uniform random injection measure `uniformEmbeddingMeasure` and its
vertex-exchangeable graph pushforward `uniformEmbeddedGraphLaw` (including distributional
equivalence with `permUniformMeasure` relabelings), exact non-isolated vertex and edge-presence
moments for `ProbabilityTheory.erdosRenyiMeasure`, and the random-size random-density Bernoulli
community product law `bernoulliCommunityLaw` and `bernoulliCommunityRVLaw`.

## Main declarations

* **Injective graph pushforwards**: `vertDeg_map_apply`, `vertDeg_map_of_notMem_range`,
  `degVerts_map`, `degCount_map`, `nonIsolatedVerts_map`, `nonIsolatedCount_map`,
  `map_comap_perm`.
* **Uniform random embeddings and deterministic communities**: `uniformEmbeddingMeasure`,
  `uniformEmbeddedGraphLaw`, `isProbabilityMeasure_uniformEmbeddedGraphLaw`,
  `identDistrib_comap_uniformEmbeddedGraphLaw`,
  `map_comap_permUniformMeasure_eq_uniformEmbeddedGraphLaw`,
  `example1Measure`, `example1Graph`, `isProbabilityMeasure_example1Measure`,
  `iIndepFun_example1Graph`, `identDistrib_comap_example1Graph`.
* **Erdős–Rényi vertex and edge moments**: `bernoulliNonIsoProb`,
  `erdosRenyiMeasure_real_vertDeg_eq_zero`, `erdosRenyiMeasure_real_vertDeg_pos`,
  `integral_nonIsolatedCount_erdosRenyiMeasure`,
  `erdosRenyiMeasure_real_nonIsolatedCount_pos`,
  `integral_degCount_one_erdosRenyiMeasure_ge`,
  `erdosRenyiMeasure_zero_eq_dirac_bot`, `erdosRenyiMeasure_one_eq_dirac_top`.
* **Bernoulli community mixture laws**: `bernoulliCommunitySingleLaw`,
  `measurable_bernoulliCommunitySingleLaw`, `bernoulliCommunityLaw`,
  `bernoulliCommunityRVLaw`, `bernoulliCommunityGraph`,
  `isProbabilityMeasure_bernoulliCommunityRVLaw`, `iIndepFun_bernoulliCommunityGraph`,
  `identDistrib_comap_bernoulliCommunityGraph`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 1 (`Example 1`, lines 159–175): `uniformEmbeddingMeasure`, `uniformEmbeddedGraphLaw`,
  `example1Measure`, `example1Graph`.
* Section 1 & Section 2.2 (`Example 2`, lines 179–192, 340–356, 1503–1509):
  `bernoulliNonIsoProb`, `integral_nonIsolatedCount_erdosRenyiMeasure`,
  `erdosRenyiMeasure_real_nonIsolatedCount_pos`, `bernoulliCommunitySingleLaw`,
  `bernoulliCommunityLaw`, `bernoulliCommunityRVLaw`, `bernoulliCommunityGraph`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Deterministic Degree Preservation under Injective Graph Embeddings -/

section InjectiveGraphPushforwards

/-- Pushing a graph `F` forward along an injection `e : V' ↪ W` preserves the degree of every
embedded vertex `e x`. -/
@[simp]
theorem vertDeg_map_apply {V' W : Type*} (F : SimpleGraph V') (e : V' ↪ W) (x : V') :
    vertDeg (F.map e) (e x) = vertDeg F x := by
  rw [vertDeg_def, vertDeg_def, SimpleGraph.neighborSet_map,
    Set.ncard_image_of_injective _ e.injective]

/-- Every vertex outside `Set.range e` is isolated in `F.map e`. -/
theorem vertDeg_map_of_notMem_range {V' W : Type*} (F : SimpleGraph V') (e : V' ↪ W) {u : W}
    (hu : u ∉ Set.range e) : vertDeg (F.map e) u = 0 := by
  rw [vertDeg_def]
  have hemp : (F.map e).neighborSet u = ∅ := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨x, _, _, hxu, _⟩
    exact hu ⟨x, hxu⟩
  rw [hemp, Set.ncard_empty]

/-- For `1 ≤ t`, the degree-`t` vertex finset of `F.map e` is the `e`-image of `degVerts F t`. -/
theorem degVerts_map {V' W : Type*} [Fintype V'] [Fintype W] (F : SimpleGraph V') (e : V' ↪ W)
    {t : ℕ} (ht : 1 ≤ t) :
    degVerts (F.map e) t = (degVerts F t).map e := by
  ext u
  simp only [mem_degVerts, Finset.mem_map]
  constructor
  · intro hu
    have hmem : u ∈ Set.range e := by
      by_contra hnot
      have h0 := vertDeg_map_of_notMem_range F e hnot
      omega
    obtain ⟨x, rfl⟩ := hmem
    rw [vertDeg_map_apply] at hu
    exact ⟨x, hu, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [vertDeg_map_apply]

/-- For `1 ≤ t`, `degCount` is invariant under injective graph pushforward `SimpleGraph.map`. -/
@[simp]
theorem degCount_map {V' W : Type*} [Fintype V'] [Fintype W] (F : SimpleGraph V') (e : V' ↪ W)
    {t : ℕ} (ht : 1 ≤ t) :
    degCount (F.map e) t = degCount F t := by
  rw [degCount_def, degVerts_map F e ht, Finset.card_map, ← degCount_def]

/-- The finset of non-isolated vertices of `F.map e` is the `e`-image of `nonIsolatedVerts F`. -/
theorem nonIsolatedVerts_map {V' W : Type*} [Fintype V'] [Fintype W] (F : SimpleGraph V')
    (e : V' ↪ W) :
    nonIsolatedVerts (F.map e) = (nonIsolatedVerts F).map e := by
  ext u
  simp only [mem_nonIsolatedVerts, Finset.mem_map]
  constructor
  · intro hu
    have hmem : u ∈ Set.range e := by
      by_contra hnot
      have h0 := vertDeg_map_of_notMem_range F e hnot
      omega
    obtain ⟨x, rfl⟩ := hmem
    rw [vertDeg_map_apply] at hu
    exact ⟨x, hu, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [vertDeg_map_apply]

/-- The non-isolated vertex count `nonIsolatedCount` is invariant under injective pushforward. -/
@[simp]
theorem nonIsolatedCount_map {V' W : Type*} [Fintype V'] [Fintype W] (F : SimpleGraph V')
    (e : V' ↪ W) :
    nonIsolatedCount (F.map e) = nonIsolatedCount F := by
  rw [nonIsolatedCount_def, nonIsolatedVerts_map F e, Finset.card_map, ← nonIsolatedCount_def]

/-- Pulling `F.map e` back along a permutation `σ` equals pushing `F` along `σ.symm ∘ e`. -/
theorem map_comap_perm {V' W : Type*} (F : SimpleGraph V') (e : V' ↪ W) (σ : Equiv.Perm W) :
    (F.map e).comap σ = F.map (e.trans σ.symm.toEmbedding) := by
  ext u v
  simp only [SimpleGraph.comap_adj, SimpleGraph.map_adj, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, y, hxy, hxu, hyv⟩
    exact ⟨x, y, hxy, σ.symm_apply_eq.mpr hxu, σ.symm_apply_eq.mpr hyv⟩
  · rintro ⟨x, y, hxy, hxu, hyv⟩
    exact ⟨x, y, hxy, σ.symm_apply_eq.mp hxu, σ.symm_apply_eq.mp hyv⟩

end InjectiveGraphPushforwards

/-! ### 2. Uniform Random Embeddings and Deterministic Community Product Law -/

section UniformEmbeddings

/-- The uniform measure over all injective maps `V' ↪ Fin n` equipped with the discrete
`⊤` measurable space. -/
noncomputable def uniformEmbeddingMeasure (V' : Type*) [Fintype V'] (n : ℕ) :
    @Measure (V' ↪ Fin n) ⊤ :=
  @Measure.uniformOfFinset (V' ↪ Fin n) ⊤ Finset.univ

/-- Definitional unfolding of `uniformEmbeddingMeasure`. -/
theorem uniformEmbeddingMeasure_def (V' : Type*) [Fintype V'] (n : ℕ) :
    uniformEmbeddingMeasure V' n = @Measure.uniformOfFinset (V' ↪ Fin n) ⊤ Finset.univ := (rfl)

/-- Real-valued event mass under `uniformEmbeddingMeasure V' n`. -/
theorem uniformEmbeddingMeasure_real_apply (V' : Type*) [Fintype V'] (n : ℕ)
    (A : Set (V' ↪ Fin n)) :
    (uniformEmbeddingMeasure V' n).real A =
      (Nat.card A : ℝ) / (n.descFactorial (Fintype.card V') : ℝ) := by
  classical
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  have hm : MeasurableSingletonClass (V' ↪ Fin n) := ⟨fun _ ↦ trivial⟩
  rw [uniformEmbeddingMeasure_def, measureReal_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- When `Fintype.card V' ≤ n`, `uniformEmbeddingMeasure V' n` is a probability measure. -/
theorem uniformEmbeddingMeasure_isProb {V' : Type*} [Fintype V'] {n : ℕ}
    (hcard : Fintype.card V' ≤ n) :
    @IsProbabilityMeasure (V' ↪ Fin n) ⊤ (uniformEmbeddingMeasure V' n) := by
  classical
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  refine ⟨?_⟩
  rw [uniformEmbeddingMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin]
  exact ENNReal.div_self
    (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hcard).ne')
    (ENNReal.natCast_ne_top _)

/-- Post-composition by a permutation `τ : Equiv.Perm (Fin n)` preserves
`uniformEmbeddingMeasure V' n`. -/
theorem map_perm_uniformEmbeddingMeasure (V' : Type*) [Fintype V'] (n : ℕ)
    (τ : Equiv.Perm (Fin n)) :
    @Measure.map (V' ↪ Fin n) (V' ↪ Fin n) ⊤ ⊤
      (fun e ↦ e.trans τ.toEmbedding) (uniformEmbeddingMeasure V' n) =
      uniformEmbeddingMeasure V' n := by
  classical
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  ext s hs
  rw [Measure.map_apply measurable_from_top hs, uniformEmbeddingMeasure_def,
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  congr 2
  let eqv : (V' ↪ Fin n) ≃ (V' ↪ Fin n) :=
    { toFun := fun e ↦ e.trans τ.toEmbedding
      invFun := fun e ↦ e.trans τ.symm.toEmbedding
      left_inv := fun e ↦ by ext x; simp
      right_inv := fun e ↦ by ext x; simp }
  exact Finset.card_bij (fun e _ ↦ eqv e)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ eqv.injective h)
    (fun e he ↦ ⟨eqv.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change eqv (eqv.symm e) ∈ s
      rw [eqv.apply_symm_apply]
      exact (Finset.mem_filter.mp he).2⟩, eqv.apply_symm_apply e⟩)

/-- The distribution on `SimpleGraph (Fin n)` obtained by embedding `F : SimpleGraph V'` along a
uniformly chosen random injection `V' ↪ Fin n`. -/
noncomputable def uniformEmbeddedGraphLaw {V' : Type*} [Fintype V'] (n : ℕ)
    (F : SimpleGraph V') : Measure (SimpleGraph (Fin n)) :=
  @Measure.map (V' ↪ Fin n) (SimpleGraph (Fin n)) ⊤ inferInstance
    (fun e ↦ F.map e) (uniformEmbeddingMeasure V' n)

/-- Definitional unfolding of `uniformEmbeddedGraphLaw`. -/
theorem uniformEmbeddedGraphLaw_def {V' : Type*} [Fintype V'] (n : ℕ) (F : SimpleGraph V') :
    uniformEmbeddedGraphLaw n F =
      @Measure.map (V' ↪ Fin n) (SimpleGraph (Fin n)) ⊤ inferInstance
        (fun e ↦ F.map e) (uniformEmbeddingMeasure V' n) := (rfl)

private lemma measurableSet_simpleGraph {V : Type*} [Finite V] (s : Set (SimpleGraph V)) :
    MeasurableSet s :=
  (SimpleGraph.measurableSpace_simpleGraph_eq_top V).ge s trivial

private lemma integrable_simpleGraph {n : ℕ} {P : Measure (SimpleGraph (Fin n))}
    [IsFiniteMeasure P] (f : SimpleGraph (Fin n) → ℝ) : Integrable f P :=
  integrable_of_simpleGraph (G := id) measurable_id f

private lemma isProbabilityMeasure_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply₀ hf MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ,
    measure_univ]⟩

/-- Real-valued probability under `uniformEmbeddedGraphLaw n F`. -/
theorem uniformEmbeddedGraphLaw_real_apply {V' : Type*} [Fintype V'] (n : ℕ)
    (F : SimpleGraph V') (A : Set (SimpleGraph (Fin n))) :
    (uniformEmbeddedGraphLaw n F).real A =
      (uniformEmbeddingMeasure V' n).real {e : V' ↪ Fin n | F.map e ∈ A} := by
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  rw [uniformEmbeddedGraphLaw_def, measureReal_def,
    Measure.map_apply measurable_from_top (measurableSet_simpleGraph A), ← measureReal_def]
  rfl

/-- When `Fintype.card V' ≤ n`, `uniformEmbeddedGraphLaw n F` is a probability measure. -/
theorem isProbabilityMeasure_uniformEmbeddedGraphLaw {V' : Type*} [Fintype V'] {n : ℕ}
    (hcard : Fintype.card V' ≤ n) (F : SimpleGraph V') :
    IsProbabilityMeasure (uniformEmbeddedGraphLaw n F) := by
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  let _ : IsProbabilityMeasure (uniformEmbeddingMeasure V' n) :=
    uniformEmbeddingMeasure_isProb hcard
  rw [uniformEmbeddedGraphLaw_def]
  exact isProbabilityMeasure_of_map measurable_from_top.aemeasurable

/-- `uniformEmbeddedGraphLaw n F` is invariant under relabeling by any permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem map_comap_uniformEmbeddedGraphLaw {V' : Type*} [Fintype V'] (n : ℕ)
    (F : SimpleGraph V') (σ : Equiv.Perm (Fin n)) :
    (uniformEmbeddedGraphLaw n F).map (fun H ↦ H.comap σ) = uniformEmbeddedGraphLaw n F := by
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  have hm1 : Measurable (fun H : SimpleGraph (Fin n) ↦ H.comap σ) :=
    measurable_of_simpleGraph _
  have hm2 : Measurable (fun e : V' ↪ Fin n ↦ F.map e) := measurable_from_top
  have hm3 : Measurable (fun e : V' ↪ Fin n ↦ e.trans σ.symm.toEmbedding) := measurable_from_top
  rw [uniformEmbeddedGraphLaw_def, Measure.map_map hm1 hm2]
  have hcomp : ((fun H : SimpleGraph (Fin n) ↦ H.comap σ) ∘ fun e : V' ↪ Fin n ↦ F.map e) =
      ((fun e : V' ↪ Fin n ↦ F.map e) ∘ fun e : V' ↪ Fin n ↦ e.trans σ.symm.toEmbedding) := by
    ext e u v
    change ((F.map e).comap σ).Adj u v ↔ (F.map (e.trans σ.symm.toEmbedding)).Adj u v
    rw [map_comap_perm]
  rw [hcomp, ← Measure.map_map hm2 hm3, map_perm_uniformEmbeddingMeasure]

/-- Vertex-exchangeability of `uniformEmbeddedGraphLaw n F` under `Equiv.Perm (Fin n)`. -/
theorem identDistrib_comap_uniformEmbeddedGraphLaw {V' : Type*} [Fintype V'] (n : ℕ)
    (F : SimpleGraph V') (σ : Equiv.Perm (Fin n)) :
    IdentDistrib (fun H : SimpleGraph (Fin n) ↦ H.comap σ) id
      (uniformEmbeddedGraphLaw n F) (uniformEmbeddedGraphLaw n F) :=
  { aemeasurable_fst := (measurable_of_simpleGraph _).aemeasurable
    aemeasurable_snd := aemeasurable_id
    map_eq := by rw [Measure.map_id]; exact map_comap_uniformEmbeddedGraphLaw n F σ }

private lemma eq_of_measureReal_eq_simpleGraph {n : ℕ}
    {μ ν : Measure (SimpleGraph (Fin n))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Set (SimpleGraph (Fin n)), μ.real A = ν.real A) : μ = ν := by
  ext A _
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top ν A)).mp (h A)

/-- For any fixed injection `e₀ : V' ↪ Fin n`, relabeling `F.map e₀` by a uniform random
permutation `σ ~ permUniformMeasure n` has the exact same law on `SimpleGraph (Fin n)` as
`uniformEmbeddedGraphLaw n F`. -/
theorem map_comap_permUniformMeasure_eq_uniformEmbeddedGraphLaw {V' : Type*} [Fintype V']
    {n : ℕ} (F : SimpleGraph V') (e₀ : V' ↪ Fin n) :
    @Measure.map (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) ⊤ inferInstance
      (fun σ ↦ (F.map e₀).comap σ) (permUniformMeasure n) =
      uniformEmbeddedGraphLaw n F := by
  classical
  have hcard : Fintype.card V' ≤ n := by
    simpa using Fintype.card_le_of_injective e₀ e₀.injective
  let k := Fintype.card V'
  let eqV : Fin k ≃ V' := (Fintype.equivFin V').symm
  let f₀ : Fin k ↪ Fin n := eqV.toEmbedding.trans e₀
  let μ₁ : Measure (SimpleGraph (Fin n)) :=
    @Measure.map (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) ⊤ inferInstance
      (fun σ ↦ (F.map e₀).comap σ) (permUniformMeasure n)
  let _ : IsProbabilityMeasure μ₁ := by
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let _ : IsProbabilityMeasure (permUniformMeasure n) := permUniformMeasure_isProb n
    exact isProbabilityMeasure_of_map measurable_from_top.aemeasurable
  let _ : IsProbabilityMeasure (uniformEmbeddedGraphLaw n F) :=
    isProbabilityMeasure_uniformEmbeddedGraphLaw hcard F
  refine eq_of_measureReal_eq_simpleGraph fun A ↦ ?_
  have hμ₁ : μ₁.real A =
      (permUniformMeasure n).real
        {σ : Equiv.Perm (Fin n) |
          F.map (eqV.symm.toEmbedding.trans (f₀.trans σ.symm.toEmbedding)) ∈ A} := by
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    rw [measureReal_def,
      Measure.map_apply measurable_from_top (measurableSet_simpleGraph A), ← measureReal_def]
    congr 1
    ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_comap_perm]
    have hemb : eqV.symm.toEmbedding.trans (f₀.trans σ.symm.toEmbedding) =
        e₀.trans σ.symm.toEmbedding := by
      ext x; simp [f₀]
    rw [hemb]
  rw [hμ₁, probReal_perm_comp_emb hcard f₀
    (fun g ↦ F.map (eqV.symm.toEmbedding.trans g) ∈ A),
    uniformEmbeddedGraphLaw_real_apply, uniformEmbeddingMeasure_real_apply]
  congr 2
  exact Nat.card_congr
    { toFun := fun ⟨g, hg⟩ ↦ ⟨eqV.symm.toEmbedding.trans g, hg⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨eqV.toEmbedding.trans e, by
        dsimp only [Set.mem_ofPred_eq]
        have heq : eqV.symm.toEmbedding.trans (eqV.toEmbedding.trans e) = e := by ext x; simp
        rwa [heq]⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by ext i; simp)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by ext x; simp) }

/-- Expectation under `uniformEmbeddedGraphLaw n F` of any functional that takes a constant value
`c` on all embedded copies `F.map e`. -/
theorem integral_uniformEmbeddedGraphLaw_of_const {V' : Type*} [Fintype V'] {n : ℕ}
    (hcard : Fintype.card V' ≤ n) (F : SimpleGraph V') (g : SimpleGraph (Fin n) → ℝ) (c : ℝ)
    (hg : ∀ e : V' ↪ Fin n, g (F.map e) = c) :
    ∫ H, g H ∂(uniformEmbeddedGraphLaw n F) = c := by
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  let _ : IsProbabilityMeasure (uniformEmbeddingMeasure V' n) :=
    uniformEmbeddingMeasure_isProb hcard
  rw [uniformEmbeddedGraphLaw_def,
    integral_map measurable_from_top.aemeasurable
      (measurable_of_simpleGraph g).aestronglyMeasurable]
  simp_rw [hg]
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- When `Fintype.card V' ≤ n`, the expected non-isolated vertex count under
`uniformEmbeddedGraphLaw n F` equals `nonIsolatedCount F`. -/
@[simp]
theorem integral_nonIsolatedCount_uniformEmbeddedGraphLaw {V' : Type*} [Fintype V'] {n : ℕ}
    (hcard : Fintype.card V' ≤ n) (F : SimpleGraph V') :
    ∫ H, (nonIsolatedCount H : ℝ) ∂(uniformEmbeddedGraphLaw n F) = (nonIsolatedCount F : ℝ) :=
  integral_uniformEmbeddedGraphLaw_of_const hcard F _ _ fun e ↦ by simp

/-- When `Fintype.card V' ≤ n` and `1 ≤ t`, the expected degree-`t` vertex count under
`uniformEmbeddedGraphLaw n F` equals `degCount F t`. -/
@[simp]
theorem integral_degCount_uniformEmbeddedGraphLaw {V' : Type*} [Fintype V'] {n t : ℕ}
    (hcard : Fintype.card V' ≤ n) (ht : 1 ≤ t) (F : SimpleGraph V') :
    ∫ H, (degCount H t : ℝ) ∂(uniformEmbeddedGraphLaw n F) = (degCount F t : ℝ) :=
  integral_uniformEmbeddedGraphLaw_of_const hcard F _ _ fun e ↦ by simp [ht]

/-- Event probability `{0 < nonIsolatedCount H}` under `uniformEmbeddedGraphLaw n F`. -/
theorem probReal_nonIsolatedCount_pos_uniformEmbeddedGraphLaw {V' : Type*} [Fintype V'] {n : ℕ}
    (hcard : Fintype.card V' ≤ n) (F : SimpleGraph V') :
    (uniformEmbeddedGraphLaw n F).real {H | 0 < nonIsolatedCount H} =
      if 0 < nonIsolatedCount F then 1 else 0 := by
  let _ : MeasurableSpace (V' ↪ Fin n) := ⊤
  let _ : IsProbabilityMeasure (uniformEmbeddingMeasure V' n) :=
    uniformEmbeddingMeasure_isProb hcard
  rw [uniformEmbeddedGraphLaw_real_apply]
  split_ifs with hpos
  · have huniv : {e : V' ↪ Fin n | 0 < nonIsolatedCount (F.map e)} = Set.univ := by
      ext e; simp [hpos]
    change (uniformEmbeddingMeasure V' n).real
      {e : V' ↪ Fin n | 0 < nonIsolatedCount (F.map e)} = _
    rw [huniv, probReal_univ]
  · have hemp : {e : V' ↪ Fin n | 0 < nonIsolatedCount (F.map e)} = ∅ := by
      ext e; simp [hpos]
    change (uniformEmbeddingMeasure V' n).real
      {e : V' ↪ Fin n | 0 < nonIsolatedCount (F.map e)} = _
    rw [hemp, measureReal_empty]

/-- Joint product probability measure on `Fin m → SimpleGraph (Fin n)` generated by independently
embedding `F 0, …, F (m - 1)` into `Fin n` via uniform random injections. -/
noncomputable def example1Measure (n m : ℕ) {V' : Fin m → Type*} [∀ i, Fintype (V' i)]
    (F : ∀ i : Fin m, SimpleGraph (V' i)) : Measure (Fin m → SimpleGraph (Fin n)) :=
  Measure.pi fun i : Fin m ↦ uniformEmbeddedGraphLaw n (F i)

/-- Definitional unfolding of `example1Measure`. -/
theorem example1Measure_def (n m : ℕ) {V' : Fin m → Type*} [∀ i, Fintype (V' i)]
    (F : ∀ i : Fin m, SimpleGraph (V' i)) :
    example1Measure n m F = Measure.pi fun i : Fin m ↦ uniformEmbeddedGraphLaw n (F i) := (rfl)

/-- Canonical `i`-th coordinate random graph on the product space `Fin m → SimpleGraph (Fin n)`. -/
def example1Graph (n m : ℕ) (i : Fin m) (ω : Fin m → SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) :=
  ω i

/-- Definitional unfolding of `example1Graph`. -/
theorem example1Graph_def (n m : ℕ) (i : Fin m) (ω : Fin m → SimpleGraph (Fin n)) :
    example1Graph n m i ω = ω i := (rfl)

/-- Coordinate evaluation rule for `example1Graph`. -/
@[simp]
theorem example1Graph_apply (n m : ℕ) (i : Fin m) (ω : Fin m → SimpleGraph (Fin n)) :
    example1Graph n m i ω = ω i := (rfl)

/-- When every graph `F i` has at most `n` vertices, `example1Measure n m F` is a probability
measure. -/
theorem isProbabilityMeasure_example1Measure {n m : ℕ} {V' : Fin m → Type*}
    [∀ i, Fintype (V' i)] (F : ∀ i : Fin m, SimpleGraph (V' i))
    (hcard : ∀ i : Fin m, Fintype.card (V' i) ≤ n) :
    IsProbabilityMeasure (example1Measure n m F) := by
  let _ : ∀ i : Fin m, IsProbabilityMeasure (uniformEmbeddedGraphLaw n (F i)) :=
    fun i ↦ isProbabilityMeasure_uniformEmbeddedGraphLaw (hcard i) (F i)
  rw [example1Measure_def]
  infer_instance

/-- Measure-preserving coordinate projection from `example1Measure n m F` to
`uniformEmbeddedGraphLaw n (F i)`. -/
theorem measurePreserving_example1Graph {n m : ℕ} {V' : Fin m → Type*} [∀ i, Fintype (V' i)]
    (F : ∀ i : Fin m, SimpleGraph (V' i)) (hcard : ∀ i : Fin m, Fintype.card (V' i) ≤ n)
    (i : Fin m) :
    MeasurePreserving (example1Graph n m i) (example1Measure n m F)
      (uniformEmbeddedGraphLaw n (F i)) := by
  let _ : ∀ j : Fin m, IsProbabilityMeasure (uniformEmbeddedGraphLaw n (F j)) :=
    fun j ↦ isProbabilityMeasure_uniformEmbeddedGraphLaw (hcard j) (F j)
  rw [example1Measure_def]
  exact measurePreserving_eval (μ := fun j ↦ uniformEmbeddedGraphLaw n (F j)) i

/-- Mutual independence of the coordinate random graphs `example1Graph n m` under
`example1Measure n m F`. -/
theorem iIndepFun_example1Graph {n m : ℕ} {V' : Fin m → Type*} [∀ i, Fintype (V' i)]
    (F : ∀ i : Fin m, SimpleGraph (V' i)) (hcard : ∀ i : Fin m, Fintype.card (V' i) ≤ n) :
    iIndepFun (example1Graph n m) (example1Measure n m F) := by
  let _ : ∀ j : Fin m, IsProbabilityMeasure (uniformEmbeddedGraphLaw n (F j)) :=
    fun j ↦ isProbabilityMeasure_uniformEmbeddedGraphLaw (hcard j) (F j)
  rw [example1Measure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Vertex-exchangeability of each coordinate `example1Graph n m i` under `example1Measure n m F`.
-/
theorem identDistrib_comap_example1Graph {n m : ℕ} {V' : Fin m → Type*} [∀ i, Fintype (V' i)]
    (F : ∀ i : Fin m, SimpleGraph (V' i)) (hcard : ∀ i : Fin m, Fintype.card (V' i) ≤ n)
    (i : Fin m) (σ : Equiv.Perm (Fin n)) :
    IdentDistrib (fun ω ↦ (example1Graph n m i ω).comap σ) (example1Graph n m i)
      (example1Measure n m F) (example1Measure n m F) := by
  have hmp := measurePreserving_example1Graph F hcard i
  have hm_comap : Measurable (fun H : SimpleGraph (Fin n) ↦ H.comap σ) :=
    measurable_of_simpleGraph _
  refine
    { aemeasurable_fst := (hm_comap.comp (measurable_pi_apply i)).aemeasurable
      aemeasurable_snd := (measurable_pi_apply i).aemeasurable
      map_eq := ?_ }
  have hcomp : (fun ω : Fin m → SimpleGraph (Fin n) ↦ (example1Graph n m i ω).comap σ) =
      (fun H : SimpleGraph (Fin n) ↦ H.comap σ) ∘ example1Graph n m i := rfl
  rw [hcomp, ← Measure.map_map hm_comap (measurable_pi_apply i), hmp.map_eq,
    map_comap_uniformEmbeddedGraphLaw]

end UniformEmbeddings

/-! ### 3. Erdős–Rényi Non-Isolated Vertex and Positive-Edge Formulas -/

section ErdosRenyiMoments

/-- Probability `h(k, q) = 1 - (1 - q)^{k - 1}` that a given vertex is non-isolated in an
Erdős–Rényi random graph on `k` vertices (for `k ≥ 1`, and `0` at `k = 0`). -/
def bernoulliNonIsoProb (k : ℕ) (q : ℝ) : ℝ :=
  1 - (1 - q) ^ (k - 1)

/-- Definitional unfolding of `bernoulliNonIsoProb`. -/
theorem bernoulliNonIsoProb_def (k : ℕ) (q : ℝ) :
    bernoulliNonIsoProb k q = 1 - (1 - q) ^ (k - 1) := (rfl)

/-- At `k = 0`, `bernoulliNonIsoProb 0 q = 0`. -/
@[simp]
theorem bernoulliNonIsoProb_zero (q : ℝ) : bernoulliNonIsoProb 0 q = 0 := by
  simp [bernoulliNonIsoProb_def]

/-- At `k = 1`, `bernoulliNonIsoProb 1 q = 0`. -/
@[simp]
theorem bernoulliNonIsoProb_one (q : ℝ) : bernoulliNonIsoProb 1 q = 0 := by
  simp [bernoulliNonIsoProb_def]

/-- For `q ∈ [0, 1]`, `0 ≤ bernoulliNonIsoProb k q`. -/
theorem bernoulliNonIsoProb_nonneg {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ bernoulliNonIsoProb k q := by
  rw [bernoulliNonIsoProb_def, sub_nonneg]
  exact pow_le_one₀ (by linarith) (by linarith)

/-- For `q ≤ 1`, `bernoulliNonIsoProb k q ≤ 1`. -/
theorem bernoulliNonIsoProb_le_one {k : ℕ} {q : ℝ} (hq1 : q ≤ 1) :
    bernoulliNonIsoProb k q ≤ 1 := by
  rw [bernoulliNonIsoProb_def]
  linarith [pow_nonneg (by linarith : 0 ≤ 1 - q) (k - 1)]

/-- Monotonicity of `bernoulliNonIsoProb k q` in `k` for `q ∈ [0, 1]`. -/
theorem bernoulliNonIsoProb_mono_left {k₁ k₂ : ℕ} {q : ℝ} (hk : k₁ ≤ k₂) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    bernoulliNonIsoProb k₁ q ≤ bernoulliNonIsoProb k₂ q := by
  rw [bernoulliNonIsoProb_def, bernoulliNonIsoProb_def]
  have hpow : (1 - q) ^ (k₂ - 1) ≤ (1 - q) ^ (k₁ - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le_sub_right hk 1)
  linarith

/-- Strict positivity of `bernoulliNonIsoProb k q` when `2 ≤ k` and `0 < q ≤ 1`. -/
theorem bernoulliNonIsoProb_pos {k : ℕ} {q : ℝ} (hk : 2 ≤ k) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < bernoulliNonIsoProb k q := by
  have h2 : bernoulliNonIsoProb 2 q ≤ bernoulliNonIsoProb k q :=
    bernoulliNonIsoProb_mono_left hk hq0.le hq1
  have hbase : bernoulliNonIsoProb 2 q = q := by
    rw [bernoulliNonIsoProb_def]; norm_num
  linarith

private lemma bernoulliHomMeasure_real_forall_mem_false {ι : Type*}
    (p : unitInterval) (E : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ e ∈ E, ω e = false} =
      (1 - (p : ℝ)) ^ E.card := by
  let S : Set ι := (E : Set ι)
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({fun _ : S ↦ false} : Set (S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | ∀ e ∈ E, ω e = false} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ false} : Set (S → Bool)) := by
    ext ω; simp [S, Set.domRestrict, funext_iff]
  rw [hpre, bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  simp [S, Finset.prod_const]

private def incidentEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  Finset.univ.filter fun e ↦ v ∈ e.1

private lemma card_incidentEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (incidentEdgeFinset v).card = Fintype.card V - 1 := by
  have hbij : (incidentEdgeFinset v).card = ((Finset.univ : Finset V).erase v).card := by
    refine (Finset.card_bij
      (fun w hw ↦ ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase hw).symm⟩)
      (fun w _ ↦ by simp [incidentEdgeFinset])
      (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
      (fun ⟨e, hnd⟩ he ↦ ?_)).symm
    · have hpair : s(v, w₁) = s(v, w₂) := Subtype.mk.inj heq
      rcases Sym2.eq_iff.mp hpair with ⟨-, rfl⟩ | ⟨-, hvw⟩
      · rfl
      · exact ((Finset.ne_of_mem_erase hw₁) hvw).elim
    · simp only [incidentEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he
      subst hw
      have hvw : w ≠ v := fun h ↦ hnd (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      exact ⟨w, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ w⟩, rfl⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Under `erdosRenyiMeasure V q`, the probability that a vertex `v : V` is isolated equals
`(1 - q)^{|V| - 1}`. -/
theorem erdosRenyiMeasure_real_vertDeg_eq_zero {V : Type*} [Fintype V] (q : unitInterval)
    (v : V) :
    (erdosRenyiMeasure V q).real {G : SimpleGraph V | vertDeg G v = 0} =
      (1 - (q : ℝ)) ^ (Fintype.card V - 1) := by
  classical
  rw [erdosRenyiMeasure_real_apply]
  have hpre : SimpleGraph.edgeBoolEquiv V ⁻¹' {G : SimpleGraph V | vertDeg G v = 0} =
      {ω | ∀ e ∈ incidentEdgeFinset v, ω e = false} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, vertDeg_eq_zero_iff,
      SimpleGraph.edgeBoolEquiv_adj, not_exists]
    constructor
    · intro h ⟨e, hnd⟩ he
      simp only [incidentEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he
      have hvw : v ≠ w := Sym2.mk_isDiag_iff.not.mp hnd
      exact Bool.eq_false_iff.mpr (h w hvw)
    · intro h w hvw
      have he : ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr hvw⟩ ∈ incidentEdgeFinset v := by
        simp [incidentEdgeFinset]
      rw [h _ he]
      decide
  rw [hpre, bernoulliHomMeasure_real_forall_mem_false, card_incidentEdgeFinset]

/-- Under `erdosRenyiMeasure V q`, the probability that a vertex `v : V` is non-isolated equals
`bernoulliNonIsoProb (Fintype.card V) (q : ℝ)`. -/
theorem erdosRenyiMeasure_real_vertDeg_pos {V : Type*} [Fintype V] (q : unitInterval) (v : V) :
    (erdosRenyiMeasure V q).real {G : SimpleGraph V | 0 < vertDeg G v} =
      bernoulliNonIsoProb (Fintype.card V) (q : ℝ) := by
  have hs : MeasurableSet {G : SimpleGraph V | vertDeg G v = 0} :=
    measurableSet_simpleGraph _
  have hcomp : {G : SimpleGraph V | 0 < vertDeg G v} =
      {G : SimpleGraph V | vertDeg G v = 0}ᶜ := by
    ext G; simp [Nat.pos_iff_ne_zero]
  rw [hcomp, measureReal_compl hs, probReal_univ, erdosRenyiMeasure_real_vertDeg_eq_zero,
    bernoulliNonIsoProb_def]

/-- Expected number of non-isolated vertices under `erdosRenyiMeasure (Fin k) q`:
`E[X] = k * (1 - (1 - q)^{k - 1})`. -/
theorem integral_nonIsolatedCount_erdosRenyiMeasure (k : ℕ) (q : unitInterval) :
    ∫ G, (nonIsolatedCount G : ℝ) ∂(erdosRenyiMeasure (Fin k) q) =
      (k : ℝ) * bernoulliNonIsoProb k (q : ℝ) := by
  let μ := erdosRenyiMeasure (Fin k) q
  have hfun : (fun G : SimpleGraph (Fin k) ↦ (nonIsolatedCount G : ℝ)) =
      fun G ↦ ∑ v : Fin k,
        ({H : SimpleGraph (Fin k) | 0 < vertDeg H v}).indicator (fun _ ↦ (1 : ℝ)) G := by
    ext G
    rw [nonIsolatedCount_def, nonIsolatedVerts_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < vertDeg G v <;> simp [hv]
  rw [hfun, integral_finsetSum _ fun v _ ↦ integrable_simpleGraph _]
  have hterm : ∀ v : Fin k,
      ∫ G, ({H : SimpleGraph (Fin k) | 0 < vertDeg H v}).indicator (fun _ ↦ (1 : ℝ)) G ∂μ =
        bernoulliNonIsoProb k (q : ℝ) := fun v ↦ by
    rw [integral_indicator (measurableSet_simpleGraph _), setIntegral_const, smul_eq_mul,
      mul_one]
    exact (erdosRenyiMeasure_real_vertDeg_pos q v).trans (by rw [Fintype.card_fin])
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Probability that `erdosRenyiMeasure (Fin k) q` has at least one non-isolated vertex (i.e., at
least one edge): `1 - (1 - q)^{k(k - 1)/2}`. -/
theorem erdosRenyiMeasure_real_nonIsolatedCount_pos (k : ℕ) (q : unitInterval) :
    (erdosRenyiMeasure (Fin k) q).real {G : SimpleGraph (Fin k) | 0 < nonIsolatedCount G} =
      1 - (1 - (q : ℝ)) ^ (k * (k - 1) / 2) := by
  let μ := erdosRenyiMeasure (Fin k) q
  have h0 : μ.real {G : SimpleGraph (Fin k) | nonIsolatedCount G = 0} =
      (1 - (q : ℝ)) ^ (k * (k - 1) / 2) := by
    have hm_c : Measurable (Compl.compl : SimpleGraph (Fin k) → SimpleGraph (Fin k)) :=
      measurable_of_simpleGraph _
    have hset : {G : SimpleGraph (Fin k) | nonIsolatedCount G = 0} =
        Compl.compl ⁻¹' {H : SimpleGraph (Fin k) | H.IsClique (Set.univ : Set (Fin k))} := by
      ext G
      have hzero : nonIsolatedCount G = 0 ↔ ∀ u v, ¬ G.Adj u v := by
        rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, nonIsolatedCount_pos_iff]
        push Not; rfl
      rw [Set.mem_ofPred_eq, hzero]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, SimpleGraph.isClique_iff, Set.Pairwise,
        Set.mem_univ, true_implies, SimpleGraph.compl_adj]
      exact ⟨fun h u v huv ↦ ⟨huv, h u v⟩, fun h u v ↦ by
        by_cases huv : u = v
        · subst huv; exact G.irrefl
        · exact (h huv).2⟩
    rw [hset, measureReal_def,
      ← Measure.map_apply hm_c (measurableSet_simpleGraph _),
      erdosRenyiMeasure_map_compl, ← measureReal_def]
    have hcl := erdosRenyiMeasure_real_isClique (Fin k) (unitInterval.symm q) Finset.univ
    simp only [Finset.coe_univ, Finset.card_univ, Fintype.card_fin, unitInterval.coe_symm_eq,
      Nat.choose_two_right] at hcl
    exact hcl
  have hs : MeasurableSet {G : SimpleGraph (Fin k) | nonIsolatedCount G = 0} :=
    measurableSet_simpleGraph _
  have hcomp : {G : SimpleGraph (Fin k) | 0 < nonIsolatedCount G} =
      {G : SimpleGraph (Fin k) | nonIsolatedCount G = 0}ᶜ := by
    ext G; simp [Nat.pos_iff_ne_zero]
  rw [hcomp, measureReal_compl hs, probReal_univ, h0]

/-- At edge density `0`, `erdosRenyiMeasure V 0` is the Dirac measure at the empty graph `⊥`. -/
theorem erdosRenyiMeasure_zero_eq_dirac_bot (V : Type*) [Fintype V] :
    erdosRenyiMeasure V 0 = Measure.dirac ⊥ := by
  have hm : Measurable (SimpleGraph.edgeBoolEquiv V) :=
    (SimpleGraph.edgeBoolMeasurableEquiv V).measurable
  rw [erdosRenyiMeasure_def, bernoulliHomMeasure_zero, Measure.map_dirac' hm]
  congr 1
  ext u v
  simp

/-- At edge density `1`, `erdosRenyiMeasure V 1` is the Dirac measure at the complete graph `⊤`. -/
theorem erdosRenyiMeasure_one_eq_dirac_top (V : Type*) [Fintype V] :
    erdosRenyiMeasure V 1 = Measure.dirac ⊤ := by
  have hm : Measurable (SimpleGraph.edgeBoolEquiv V) :=
    (SimpleGraph.edgeBoolMeasurableEquiv V).measurable
  rw [erdosRenyiMeasure_def, bernoulliHomMeasure_one, Measure.map_dirac' hm]
  congr 1
  ext u v
  simp [SimpleGraph.top_adj]

/-- For `2 ≤ k`, the expected number of degree-`1` vertices in `erdosRenyiMeasure (Fin k) q` is
at least `2 * q * (1 - q)^{k.choose 2 - 1}` via single-edge graphs. -/
theorem integral_degCount_one_erdosRenyiMeasure_ge {k : ℕ} (hk : 2 ≤ k) (q : unitInterval) :
    2 * (q : ℝ) * (1 - (q : ℝ)) ^ (k.choose 2 - 1) ≤
      ∫ G, (degCount G 1 : ℝ) ∂(erdosRenyiMeasure (Fin k) q) := by
  classical
  let u₀ : Fin k := ⟨0, by omega⟩
  let v₀ : Fin k := ⟨1, by omega⟩
  have huv₀ : u₀ ≠ v₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [u₀, v₀] at hv
  let e₀ : {e : Sym2 (Fin k) // ¬ e.IsDiag} := ⟨s(u₀, v₀), Sym2.mk_isDiag_iff.not.mpr huv₀⟩
  let ω₀ : {e : Sym2 (Fin k) // ¬ e.IsDiag} → Bool := fun e ↦ decide (e = e₀)
  let G₀ : SimpleGraph (Fin k) := SimpleGraph.edgeBoolEquiv (Fin k) ω₀
  have hdeg_u₀ : vertDeg G₀ u₀ = 1 := by
    have hnb : G₀.neighborSet u₀ = {v₀} := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, G₀, SimpleGraph.edgeBoolEquiv_adj, ω₀,
        decide_eq_true_eq, Subtype.mk.injEq, e₀, Sym2.eq_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨-, rfl⟩ | ⟨huv, -⟩⟩
        · rfl
        · exact (huv₀ huv).elim
      · rintro rfl
        exact ⟨huv₀, Or.inl ⟨trivial, rfl⟩⟩
    rw [vertDeg_def, hnb, Set.ncard_singleton]
  have hdeg_v₀ : vertDeg G₀ v₀ = 1 := by
    have hnb : G₀.neighborSet v₀ = {u₀} := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, G₀, SimpleGraph.edgeBoolEquiv_adj, ω₀,
        decide_eq_true_eq, Subtype.mk.injEq, e₀, Sym2.eq_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨hvu, -⟩ | ⟨-, rfl⟩⟩
        · exact (huv₀ hvu.symm).elim
        · rfl
      · rintro rfl
        exact ⟨huv₀.symm, Or.inr ⟨trivial, rfl⟩⟩
    rw [vertDeg_def, hnb, Set.ncard_singleton]
  have hcount_G₀ : 2 ≤ degCount G₀ 1 := by
    rw [degCount_def, ← Finset.card_pair huv₀]
    refine Finset.card_le_card fun w hw ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_degVerts]
    rcases hw with rfl | rfl <;> assumption
  have hprob_G₀ : (erdosRenyiMeasure (Fin k) q).real {G₀} =
      (q : ℝ) * (1 - (q : ℝ)) ^ (k.choose 2 - 1) := by
    rw [erdosRenyiMeasure_real_apply]
    have hpre : SimpleGraph.edgeBoolEquiv (Fin k) ⁻¹' {G₀} = {ω₀} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, G₀, Equiv.apply_eq_iff_eq]
    rw [hpre, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    have hcard_all : Fintype.card {e : Sym2 (Fin k) // ¬ e.IsDiag} = k.choose 2 := by
      simpa [Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin k)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have hhead : (if ω₀ e₀ then (q : ℝ) else 1 - (q : ℝ)) = (q : ℝ) := by simp [ω₀]
    have hrest : ∀ e ∈ Finset.univ.erase e₀,
        (if ω₀ e then (q : ℝ) else 1 - (q : ℝ)) = 1 - (q : ℝ) := fun e he ↦ by
      simp [ω₀, Finset.ne_of_mem_erase he]
    rw [hhead, Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ, hcard_all]
  let μ := erdosRenyiMeasure (Fin k) q
  calc 2 * (q : ℝ) * (1 - (q : ℝ)) ^ (k.choose 2 - 1)
      = 2 * μ.real {G₀} := by rw [hprob_G₀]; ring
    _ = ∫ G, ({G₀} : Set (SimpleGraph (Fin k))).indicator (fun _ ↦ (2 : ℝ)) G ∂μ := by
        rw [integral_indicator (measurableSet_simpleGraph _), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∫ G, (degCount G 1 : ℝ) ∂μ := by
        refine integral_mono (integrable_simpleGraph _) (integrable_simpleGraph _) fun G ↦ ?_
        by_cases hG : G = G₀
        · subst hG
          simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
          exact_mod_cast hcount_G₀
        · simp only [Set.mem_singleton_iff, hG, not_false_eq_true, Set.indicator_of_notMem]
          exact Nat.cast_nonneg _

end ErdosRenyiMoments

/-! ### 4. Bernoulli Random-Community Mixture and Product Laws -/

section BernoulliCommunityModel

/-- Single-community law on `SimpleGraph (Fin n)` given size-density parameters
`yq : ℕ × unitInterval`: sample `G' ~ erdosRenyiMeasure (Fin (min yq.1 n)) yq.2` and embed it
into `Fin n` via an independent uniform random injection. -/
noncomputable def bernoulliCommunitySingleLaw (n : ℕ) (yq : ℕ × unitInterval) :
    Measure (SimpleGraph (Fin n)) :=
  (erdosRenyiMeasure (Fin (min yq.1 n)) yq.2).bind (uniformEmbeddedGraphLaw n)

/-- Definitional unfolding of `bernoulliCommunitySingleLaw`. -/
theorem bernoulliCommunitySingleLaw_def (n : ℕ) (yq : ℕ × unitInterval) :
    bernoulliCommunitySingleLaw n yq =
      (erdosRenyiMeasure (Fin (min yq.1 n)) yq.2).bind (uniformEmbeddedGraphLaw n) := (rfl)

/-- `bernoulliCommunitySingleLaw n yq` is a probability measure for all `n` and `yq`. -/
instance instIsProbabilityMeasureBernoulliCommunitySingleLaw (n : ℕ) (yq : ℕ × unitInterval) :
    IsProbabilityMeasure (bernoulliCommunitySingleLaw n yq) := by
  have hcard : Fintype.card (Fin (min yq.1 n)) ≤ n := by
    rw [Fintype.card_fin]; exact Nat.min_le_right yq.1 n
  rw [bernoulliCommunitySingleLaw_def]
  exact isProbabilityMeasure_bind
    (measurable_of_simpleGraph _).aemeasurable
    (Filter.Eventually.of_forall fun G' ↦
      isProbabilityMeasure_uniformEmbeddedGraphLaw hcard G')

private lemma measurable_erdosRenyiMeasure_apply (k : ℕ) (s : Set (SimpleGraph (Fin k))) :
    Measurable fun q : unitInterval ↦ erdosRenyiMeasure (Fin k) q s := by
  classical
  let ι := {e : Sym2 (Fin k) // ¬ e.IsDiag}
  let B : Finset (ι → Bool) := (SimpleGraph.edgeBoolEquiv (Fin k) ⁻¹' s).toFinset
  have hm_eq : Measurable (SimpleGraph.edgeBoolEquiv (Fin k)) :=
    (SimpleGraph.edgeBoolMeasurableEquiv (Fin k)).measurable
  have heq : ∀ q : unitInterval,
      erdosRenyiMeasure (Fin k) q s =
        ∑ ω ∈ B, ∏ e : ι,
          if ω e then (ENNReal.ofReal (q : ℝ)) else ENNReal.ofReal (1 - (q : ℝ)) := fun q ↦ by
    rw [erdosRenyiMeasure_def, Measure.map_apply hm_eq (measurableSet_simpleGraph s)]
    have hpre : SimpleGraph.edgeBoolEquiv (Fin k) ⁻¹' s = ⋃ ω ∈ B, ({ω} : Set (ι → Bool)) := by
      ext ω; simp [B]
    rw [hpre, measure_biUnion_finset (fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun ω _ ↦ by rw [measurableSpace_pi_bool_eq_top]; trivial)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    cases ω e
    · simp [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr q.2.2)]
      rfl
    · simp [ENNReal.ofReal_eq_coe_nnreal q.2.1]
      rfl
  simp_rw [heq]
  refine Finset.measurable_sum B fun ω _ ↦ Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  cases ω e
  · exact ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_subtype_coe)
  · exact ENNReal.measurable_ofReal.comp measurable_subtype_coe

/-- Measurability of the single-community kernel `yq ↦ bernoulliCommunitySingleLaw n yq`. -/
theorem measurable_bernoulliCommunitySingleLaw (n : ℕ) :
    Measurable (bernoulliCommunitySingleLaw n) := by
  classical
  rw [Measure.measurable_measure]
  intro s hs
  have hrow : ∀ y : ℕ, Measurable fun q : unitInterval ↦
      bernoulliCommunitySingleLaw n (y, q) s := fun y ↦ by
    let k := min y n
    let _ : MeasurableSingletonClass (SimpleGraph (Fin k)) :=
      ⟨fun G' ↦ measurableSet_simpleGraph {G'}⟩
    have hsum : ∀ q : unitInterval,
        bernoulliCommunitySingleLaw n (y, q) s =
          ∑ G' : SimpleGraph (Fin k),
            erdosRenyiMeasure (Fin k) q {G'} * uniformEmbeddedGraphLaw n G' s := fun q ↦ by
      rw [bernoulliCommunitySingleLaw_def,
        Measure.bind_apply hs (measurable_of_simpleGraph _).aemeasurable,
        lintegral_fintype]
      exact Finset.sum_congr rfl fun G' _ ↦ mul_comm _ _
    simp_rw [hsum]
    exact Finset.measurable_sum Finset.univ fun G' _ ↦
      (measurable_erdosRenyiMeasure_apply k {G'}).mul_const _
  intro t ht
  have hpre : (fun yq : ℕ × unitInterval ↦ bernoulliCommunitySingleLaw n yq s) ⁻¹' t =
      ⋃ y : ℕ, ({y} : Set ℕ) ×ˢ
        ((fun q : unitInterval ↦ bernoulliCommunitySingleLaw n (y, q) s) ⁻¹' t) := by
    ext ⟨y, q⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (MeasurableSet.singleton y).prod (hrow y ht)

/-- Vertex-exchangeability of `bernoulliCommunitySingleLaw n yq` under `Equiv.Perm (Fin n)`. -/
theorem map_comap_bernoulliCommunitySingleLaw (n : ℕ) (yq : ℕ × unitInterval)
    (σ : Equiv.Perm (Fin n)) :
    (bernoulliCommunitySingleLaw n yq).map (fun H ↦ H.comap σ) =
      bernoulliCommunitySingleLaw n yq := by
  rw [bernoulliCommunitySingleLaw_def,
    Measure.map_bind (measurable_of_simpleGraph _).aemeasurable
      (measurable_of_simpleGraph _).aemeasurable]
  simp_rw [map_comap_uniformEmbeddedGraphLaw]

/-- Expectation of `nonIsolatedCount` under `bernoulliCommunitySingleLaw n yq`. -/
theorem integral_nonIsolatedCount_bernoulliCommunitySingleLaw (n : ℕ) (yq : ℕ × unitInterval) :
    ∫ H, (nonIsolatedCount H : ℝ) ∂(bernoulliCommunitySingleLaw n yq) =
      ((min yq.1 n : ℕ) : ℝ) * bernoulliNonIsoProb (min yq.1 n) (yq.2 : ℝ) := by
  have hcard : Fintype.card (Fin (min yq.1 n)) ≤ n := by
    rw [Fintype.card_fin]; exact Nat.min_le_right yq.1 n
  have hf : Integrable (fun H : SimpleGraph (Fin n) ↦ (nonIsolatedCount H : ℝ))
      (bernoulliCommunitySingleLaw n yq) := integrable_simpleGraph _
  rw [bernoulliCommunitySingleLaw_def] at hf ⊢
  rw [Measure.integral_bind (measurable_of_simpleGraph _).aemeasurable hf]
  simp_rw [integral_nonIsolatedCount_uniformEmbeddedGraphLaw hcard]
  exact integral_nonIsolatedCount_erdosRenyiMeasure (min yq.1 n) yq.2

/-- Probability of `{0 < nonIsolatedCount H}` under `bernoulliCommunitySingleLaw n yq`. -/
theorem probReal_nonIsolatedCount_pos_bernoulliCommunitySingleLaw (n : ℕ)
    (yq : ℕ × unitInterval) :
    (bernoulliCommunitySingleLaw n yq).real {H | 0 < nonIsolatedCount H} =
      1 - (1 - (yq.2 : ℝ)) ^ (min yq.1 n * (min yq.1 n - 1) / 2) := by
  have hcard : Fintype.card (Fin (min yq.1 n)) ≤ n := by
    rw [Fintype.card_fin]; exact Nat.min_le_right yq.1 n
  rw [bernoulliCommunitySingleLaw_def,
    Measure.bind_apply_real (measurable_of_simpleGraph _).aemeasurable
      (measurableSet_simpleGraph _)
      (Filter.Eventually.of_forall fun G' ↦ by
        let _ := isProbabilityMeasure_uniformEmbeddedGraphLaw hcard G'
        exact measure_ne_top _ _)]
  simp_rw [probReal_nonIsolatedCount_pos_uniformEmbeddedGraphLaw hcard]
  have hind : (fun G' : SimpleGraph (Fin (min yq.1 n)) ↦
        if 0 < nonIsolatedCount G' then (1 : ℝ) else 0) =
      {G' : SimpleGraph (Fin (min yq.1 n)) | 0 < nonIsolatedCount G'}.indicator (fun _ ↦ 1) := by
    ext G'; by_cases h : 0 < nonIsolatedCount G' <;> simp [h]
  rw [hind, integral_indicator (measurableSet_simpleGraph _), setIntegral_const, smul_eq_mul,
    mul_one]
  exact erdosRenyiMeasure_real_nonIsolatedCount_pos (min yq.1 n) yq.2

/-- Expectation of any function of `nonIsolatedCount` under `bernoulliCommunitySingleLaw n yq`
reduces to `erdosRenyiMeasure (Fin (min yq.1 n)) yq.2`. -/
theorem integral_comp_nonIsolatedCount_bernoulliCommunitySingleLaw (n : ℕ)
    (yq : ℕ × unitInterval) (g : ℕ → ℝ) :
    ∫ H, g (nonIsolatedCount H) ∂(bernoulliCommunitySingleLaw n yq) =
      ∫ G', g (nonIsolatedCount G') ∂(erdosRenyiMeasure (Fin (min yq.1 n)) yq.2) := by
  have hcard : Fintype.card (Fin (min yq.1 n)) ≤ n := by
    rw [Fintype.card_fin]; exact Nat.min_le_right yq.1 n
  have hf : Integrable (fun H : SimpleGraph (Fin n) ↦ g (nonIsolatedCount H))
      (bernoulliCommunitySingleLaw n yq) := integrable_simpleGraph _
  rw [bernoulliCommunitySingleLaw_def] at hf ⊢
  rw [Measure.integral_bind (measurable_of_simpleGraph _).aemeasurable hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G' ↦ ?_)
  exact integral_uniformEmbeddedGraphLaw_of_const hcard G' (fun H ↦ g (nonIsolatedCount H))
    (g (nonIsolatedCount G')) fun e ↦ by simp

/-- For `1 ≤ t`, the expected degree-`t` vertex count under `bernoulliCommunitySingleLaw n yq`
reduces to `erdosRenyiMeasure (Fin (min yq.1 n)) yq.2`. -/
theorem integral_degCount_bernoulliCommunitySingleLaw (n : ℕ) (yq : ℕ × unitInterval)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ H, (degCount H t : ℝ) ∂(bernoulliCommunitySingleLaw n yq) =
      ∫ G', (degCount G' t : ℝ) ∂(erdosRenyiMeasure (Fin (min yq.1 n)) yq.2) := by
  have hcard : Fintype.card (Fin (min yq.1 n)) ≤ n := by
    rw [Fintype.card_fin]; exact Nat.min_le_right yq.1 n
  have hf : Integrable (fun H : SimpleGraph (Fin n) ↦ (degCount H t : ℝ))
      (bernoulliCommunitySingleLaw n yq) := integrable_simpleGraph _
  rw [bernoulliCommunitySingleLaw_def] at hf ⊢
  rw [Measure.integral_bind (measurable_of_simpleGraph _).aemeasurable hf]
  simp_rw [integral_degCount_uniformEmbeddedGraphLaw hcard ht]

/-- Joint product law of `m` independent Bernoulli random communities on `Fin n` with parameter
distribution `μ : Measure (ℕ × unitInterval)`. -/
noncomputable def bernoulliCommunityLaw (n m : ℕ) (μ : Measure (ℕ × unitInterval)) :
    Measure (Fin m → SimpleGraph (Fin n)) :=
  Measure.pi fun _ : Fin m ↦ μ.bind (bernoulliCommunitySingleLaw n)

/-- Definitional unfolding of `bernoulliCommunityLaw`. -/
theorem bernoulliCommunityLaw_def (n m : ℕ) (μ : Measure (ℕ × unitInterval)) :
    bernoulliCommunityLaw n m μ =
      Measure.pi fun _ : Fin m ↦ μ.bind (bernoulliCommunitySingleLaw n) := (rfl)

/-- Joint product law of `m` independent Bernoulli random communities on `Fin n` parameterized by
random variables `(Y₁, Q₁)` on a probability space `(Ω₀, P₀)`. -/
noncomputable def bernoulliCommunityRVLaw (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) :
    Measure (Fin m → SimpleGraph (Fin n)) :=
  bernoulliCommunityLaw n m (P₀.map fun ω₀ ↦ (Y₁ ω₀, Q₁ ω₀))

/-- Definitional unfolding of `bernoulliCommunityRVLaw`. -/
theorem bernoulliCommunityRVLaw_def (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) :
    bernoulliCommunityRVLaw n m P₀ Y₁ Q₁ =
      bernoulliCommunityLaw n m (P₀.map fun ω₀ ↦ (Y₁ ω₀, Q₁ ω₀)) := (rfl)

/-- Canonical `i`-th coordinate projection for `bernoulliCommunityLaw` and
`bernoulliCommunityRVLaw`. -/
def bernoulliCommunityGraph (n m : ℕ) (i : Fin m) (ω : Fin m → SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) :=
  ω i

/-- Definitional unfolding of `bernoulliCommunityGraph`. -/
theorem bernoulliCommunityGraph_def (n m : ℕ) (i : Fin m) (ω : Fin m → SimpleGraph (Fin n)) :
    bernoulliCommunityGraph n m i ω = ω i := (rfl)

/-- Coordinate evaluation rule for `bernoulliCommunityGraph`. -/
@[simp]
theorem bernoulliCommunityGraph_apply (n m : ℕ) (i : Fin m) (ω : Fin m → SimpleGraph (Fin n)) :
    bernoulliCommunityGraph n m i ω = ω i := (rfl)

/-- When `μ` is a probability measure on `ℕ × unitInterval`, `bernoulliCommunityLaw n m μ` is a
probability measure. -/
instance instIsProbabilityMeasureBernoulliCommunityLaw (n m : ℕ)
    (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (bernoulliCommunityLaw n m μ) := by
  let _ : IsProbabilityMeasure (μ.bind (bernoulliCommunitySingleLaw n)) :=
    isProbabilityMeasure_bind (measurable_bernoulliCommunitySingleLaw n).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  rw [bernoulliCommunityLaw_def]
  infer_instance

/-- When `Y₁` and `Q₁` are a.e.-measurable on a probability space `(Ω₀, P₀)`,
`bernoulliCommunityRVLaw n m P₀ Y₁ Q₁` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliCommunityRVLaw (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) :
    IsProbabilityMeasure (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) := by
  let _ : IsProbabilityMeasure (P₀.map fun ω₀ ↦ (Y₁ ω₀, Q₁ ω₀)) :=
    isProbabilityMeasure_of_map (hY₁.prodMk hQ₁)
  rw [bernoulliCommunityRVLaw_def]
  infer_instance

private lemma singleMarginal_eq_bind_rv (n : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) :
    (P₀.map fun ω₀ ↦ (Y₁ ω₀, Q₁ ω₀)).bind (bernoulliCommunitySingleLaw n) =
      P₀.bind (fun ω₀ ↦ bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) :=
  Measure.bind_map (hY₁.prodMk hQ₁) (measurable_bernoulliCommunitySingleLaw n).aemeasurable

/-- Measure-preserving coordinate projection from `bernoulliCommunityRVLaw n m P₀ Y₁ Q₁` to
`P₀.bind (fun ω₀ ↦ bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀))`. -/
theorem measurePreserving_bernoulliCommunityGraph (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) (i : Fin m) :
    MeasurePreserving (bernoulliCommunityGraph n m i)
      (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁)
      (P₀.bind fun ω₀ ↦ bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) := by
  let μ := P₀.map fun ω₀ ↦ (Y₁ ω₀, Q₁ ω₀)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_map (hY₁.prodMk hQ₁)
  let _ : IsProbabilityMeasure (μ.bind (bernoulliCommunitySingleLaw n)) :=
    isProbabilityMeasure_bind (measurable_bernoulliCommunitySingleLaw n).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  rw [bernoulliCommunityRVLaw_def, bernoulliCommunityLaw_def,
    ← singleMarginal_eq_bind_rv n hY₁ hQ₁]
  exact measurePreserving_eval (μ := fun _ : Fin m ↦ μ.bind (bernoulliCommunitySingleLaw n)) i

/-- Mutual independence of the coordinates `bernoulliCommunityGraph n m` under
`bernoulliCommunityRVLaw n m P₀ Y₁ Q₁`. -/
theorem iIndepFun_bernoulliCommunityGraph (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) :
    iIndepFun (bernoulliCommunityGraph n m) (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) := by
  let μ := P₀.map fun ω₀ ↦ (Y₁ ω₀, Q₁ ω₀)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_map (hY₁.prodMk hQ₁)
  let _ : IsProbabilityMeasure (μ.bind (bernoulliCommunitySingleLaw n)) :=
    isProbabilityMeasure_bind (measurable_bernoulliCommunitySingleLaw n).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  rw [bernoulliCommunityRVLaw_def, bernoulliCommunityLaw_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Vertex-exchangeability of each coordinate `bernoulliCommunityGraph n m i` under
`bernoulliCommunityRVLaw n m P₀ Y₁ Q₁`. -/
theorem identDistrib_comap_bernoulliCommunityGraph (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) (i : Fin m)
    (σ : Equiv.Perm (Fin n)) :
    IdentDistrib (fun ω ↦ (bernoulliCommunityGraph n m i ω).comap σ)
      (bernoulliCommunityGraph n m i)
      (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) := by
  have hmp := measurePreserving_bernoulliCommunityGraph n m hY₁ hQ₁ i
  have hm_comap : Measurable (fun H : SimpleGraph (Fin n) ↦ H.comap σ) :=
    measurable_of_simpleGraph _
  have hK : AEMeasurable (fun ω₀ ↦ bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) P₀ :=
    (measurable_bernoulliCommunitySingleLaw n).comp_aemeasurable (hY₁.prodMk hQ₁)
  refine
    { aemeasurable_fst := (hm_comap.comp (measurable_pi_apply i)).aemeasurable
      aemeasurable_snd := (measurable_pi_apply i).aemeasurable
      map_eq := ?_ }
  have hcomp : (fun ω : Fin m → SimpleGraph (Fin n) ↦
        (bernoulliCommunityGraph n m i ω).comap σ) =
      (fun H : SimpleGraph (Fin n) ↦ H.comap σ) ∘ bernoulliCommunityGraph n m i := rfl
  rw [hcomp, ← Measure.map_map hm_comap hmp.measurable, hmp.map_eq,
    Measure.map_bind hK hm_comap.aemeasurable]
  simp_rw [map_comap_bernoulliCommunitySingleLaw]

/-- Expectation of any coordinate graph functional under `bernoulliCommunityRVLaw n m P₀ Y₁ Q₁`.
-/
theorem integral_bernoulliCommunityGraph (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) (i : Fin m)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ ω, f (bernoulliCommunityGraph n m i ω) ∂(bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) =
      ∫ ω₀, (∫ H, f H ∂(bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀))) ∂P₀ := by
  have hmp := measurePreserving_bernoulliCommunityGraph n m hY₁ hQ₁ i
  have hK : AEMeasurable (fun ω₀ ↦ bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) P₀ :=
    (measurable_bernoulliCommunitySingleLaw n).comp_aemeasurable (hY₁.prodMk hQ₁)
  let _ : IsProbabilityMeasure
      (P₀.bind fun ω₀ ↦ bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) :=
    isProbabilityMeasure_bind hK (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  rw [← integral_map hmp.measurable.aemeasurable
      (measurable_of_simpleGraph f).aestronglyMeasurable,
    hmp.map_eq, Measure.integral_bind hK (integrable_simpleGraph f)]

/-- Event probability of a coordinate graph event under `bernoulliCommunityRVLaw n m P₀ Y₁ Q₁`.
-/
theorem probReal_bernoulliCommunityGraph (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) (i : Fin m)
    (A : Set (SimpleGraph (Fin n))) :
    (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁).real {ω | bernoulliCommunityGraph n m i ω ∈ A} =
      ∫ ω₀, (bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)).real A ∂P₀ := by
  have hmp := measurePreserving_bernoulliCommunityGraph n m hY₁ hQ₁ i
  have hK : AEMeasurable (fun ω₀ ↦ bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) P₀ :=
    (measurable_bernoulliCommunitySingleLaw n).comp_aemeasurable (hY₁.prodMk hQ₁)
  have hpre : {ω | bernoulliCommunityGraph n m i ω ∈ A} =
      bernoulliCommunityGraph n m i ⁻¹' A := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply hmp.measurable (measurableSet_simpleGraph A), hmp.map_eq,
    ← measureReal_def,
    Measure.bind_apply_real hK (measurableSet_simpleGraph A)
      (Filter.Eventually.of_forall fun _ ↦ measure_ne_top _ _)]

end BernoulliCommunityModel

end Papers.arxiv_2602_02166

end
