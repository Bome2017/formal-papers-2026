module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Xiangxiang Nie, Simón Piga,
   Bjarne Schülke, "Upper bounds on the running time of bootstrap percolation",
   arXiv:2604.22630v1, https://arxiv.org/abs/2604.22630. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Blowup
public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.StepIndex
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith

/-!
# Copy-Counting and Step-Edge Extraction for Hypergraph Bootstrap Percolation

This module provides the shared combinatorial infrastructure for formalizing the proofs in
*Upper bounds on the running time of bootstrap percolation* (`arXiv:2604.22630v1`):

1. Elementary binomial inequalities (`choose_ge_self`, `choose_le_pow`) and vertex-count lower
   bounds for hypergraphs with at least two edges (`card_le_of_two_le_edges`).
2. The trivial small-edge regime (`maxBootstrapTime_le_one_of_card_edges_le_one`): every
   `k`-uniform hypergraph `F` with at most one edge satisfies `F.maxBootstrapTime n ≤ 1`.
3. Embedding extraction from unlabelled copies (`exists_emb_of_mem_copiesIn`) and the general
   pinned-vertex copy-counting bounds (`card_copiesIn_containing_le`,
   `card_vertexSets_containing_le`): the number of unlabelled copies of `F` in `G` whose vertex
   set contains a fixed set `T` of at least `m` vertices is at most
   `(Fintype.card U).descFactorial m * (Fintype.card V) ^ (Fintype.card U - m)`, while the number
   of distinct such vertex sets is at most `(Fintype.card V) ^ (Fintype.card U - m)`.
4. Step-edge extraction (`exists_stepEdges_of_bootstrapTime`, `stepGraph`,
   `bootstrapAddStep_stepEdge`) producing a `k`-graph `G` with `τ = H.bootstrapTime F` edges
   `e_1, ..., e_τ`, one newly added at each step of the `F`-bootstrap percolation process starting
   from `H`.

All declarations in this file rely only on standard Lean axioms.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2604_22630

/-! ### 1. Elementary Binomial and Edge-Count Bounds -/

/-- For `1 ≤ k` and `k + 1 ≤ n`, we have `n ≤ n.choose k`. -/
lemma choose_ge_self {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) : n ≤ n.choose k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hlt
    · rw [Nat.choose_succ_self_right]
    · have hkm : k + 1 ≤ m := hlt
      have hm : m ≤ m.choose k := ih hkm
      cases k with
      | zero => omega
      | succ k' =>
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
        have hpos : 1 ≤ m.choose k' := Nat.choose_pos (by omega)
        omega

/-- For all natural numbers `n` and `k`, `n.choose k ≤ n ^ k`. -/
lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k ≤ k.factorial * n.choose k :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow n k)

/-- Any `k`-uniform hypergraph with at least two edges has at least `k + 1` vertices. -/
lemma card_le_of_two_le_edges {k : ℕ} {U : Type*} [Fintype U]
    {F : UniformHypergraph k U} (hF : 2 ≤ #F.edges) : k + 1 ≤ Fintype.card U := by
  classical
  rcases Finset.one_lt_card.mp (by omega : 1 < #F.edges) with ⟨e₁, he₁, e₂, he₂, hne⟩
  have hc₁ : #e₁ = k := F.edge_card e₁ he₁
  have hc₂ : #e₂ = k := F.edge_card e₂ he₂
  have hnot_sub : ¬ e₂ ⊆ e₁ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rcases Finset.not_subset.mp hnot_sub with ⟨v, hv₂, hv₁⟩
  have hcard : #(insert v e₁) = k + 1 := by rw [card_insert_of_notMem hv₁, hc₁]
  calc
    k + 1 = #(insert v e₁) := hcard.symm
    _ ≤ #(univ : Finset U) := card_le_card (subset_univ _)
    _ = Fintype.card U := card_univ

/-! ### 2. Hypergraphs with at Most One Edge -/

private lemma exists_emb_map_eq_of_card_eq {U V : Type*} [Fintype U] [Fintype V]
    {f : Finset U} {e : Finset V}
    (hfe : #f = #e) (hcard : Fintype.card U ≤ Fintype.card V) :
    ∃ φ : U ↪ V, f.map φ = e := by
  classical
  have heq_fe : Fintype.card ↥f = Fintype.card ↥e := by simp [hfe]
  let α : ↥f ≃ ↥e := Fintype.equivOfCardEq heq_fe
  have hcompl : Fintype.card ↥((univ : Finset U) \ f) ≤ Fintype.card ↥((univ : Finset V) \ e) := by
    simp only [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le hcompl
  let φ_fn : U → V := fun u ↦
    if hu : u ∈ f then (α ⟨u, hu⟩).1
    else (β ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩).1
  have hφ_inj : Function.Injective φ_fn := by
    intro u₁ u₂ h
    by_cases h₁ : u₁ ∈ f <;> by_cases h₂ : u₂ ∈ f
    · simp only [φ_fn, h₁, h₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (α.injective (Subtype.ext h))
    · simp only [φ_fn, h₁, h₂, ↓reduceDIte] at h
      have hm₁ : (α ⟨u₁, h₁⟩).1 ∈ e := (α ⟨u₁, h₁⟩).2
      have hm₂ : (β ⟨u₂, mem_sdiff.mpr ⟨mem_univ u₂, h₂⟩⟩).1 ∉ e :=
        (mem_sdiff.mp (β ⟨u₂, mem_sdiff.mpr ⟨mem_univ u₂, h₂⟩⟩).2).2
      exact (hm₂ (h ▸ hm₁)).elim
    · simp only [φ_fn, h₁, h₂, ↓reduceDIte] at h
      have hm₂ : (α ⟨u₂, h₂⟩).1 ∈ e := (α ⟨u₂, h₂⟩).2
      have hm₁ : (β ⟨u₁, mem_sdiff.mpr ⟨mem_univ u₁, h₁⟩⟩).1 ∉ e :=
        (mem_sdiff.mp (β ⟨u₁, mem_sdiff.mpr ⟨mem_univ u₁, h₁⟩⟩).2).2
      exact (hm₁ (h.symm ▸ hm₂)).elim
    · simp only [φ_fn, h₁, h₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (β.injective (Subtype.ext h))
  refine ⟨⟨φ_fn, hφ_inj⟩, ?_⟩
  ext v
  simp only [mem_map, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [φ_fn, hu, ↓reduceDIte]
    exact (α ⟨u, hu⟩).2
  · refine ⟨(α.symm ⟨v, hv⟩).1, (α.symm ⟨v, hv⟩).2, ?_⟩
    simp only [φ_fn, (α.symm ⟨v, hv⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Every `k`-uniform hypergraph `F` with at most one edge has maximum bootstrap percolation
running time at most `1` on every number of vertices `n`. -/
theorem maxBootstrapTime_le_one_of_card_edges_le_one {k : ℕ} {U : Type*} [Finite U]
    (F : UniformHypergraph k U) (hF : #F.edges ≤ 1) (n : ℕ) :
    F.maxBootstrapTime n ≤ 1 := by
  classical
  have := Fintype.ofFinite U
  rw [UniformHypergraph.maxBootstrapTime_le_iff]
  intro H
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF with h0 | h1
  · have hemp : F = UniformHypergraph.empty k U :=
      UniformHypergraph.ext (by rw [UniformHypergraph.edges_empty]; exact Finset.card_eq_zero.mp h0)
    rw [hemp, UniformHypergraph.bootstrapTime_empty_right]
    exact Nat.zero_le 1
  · rcases Finset.card_eq_one.mp h1 with ⟨f, hfEq⟩
    by_cases hcard : Fintype.card U ≤ n
    · have hstep : H.bootstrapStep F = UniformHypergraph.complete k (Fin n) := by
        ext e
        rw [UniformHypergraph.mem_bootstrapStep_edges_iff, UniformHypergraph.mem_edges_complete]
        refine ⟨?_, fun he ↦ ?_⟩
        · rintro (heH | ⟨f', hf', φ, rfl, -⟩)
          · exact H.edge_card e heH
          · rw [card_map, F.edge_card f' hf']
        · right
          have hfF : f ∈ F.edges := by rw [hfEq]; exact mem_singleton_self f
          have hfe : #f = #e := (F.edge_card f hfF).trans he.symm
          obtain ⟨φ, hφ⟩ := exists_emb_map_eq_of_card_eq hfe (by simpa using hcard)
          refine ⟨f, hfF, φ, hφ, fun f' hf' hne ↦ ?_⟩
          rw [hfEq, mem_singleton] at hf'
          exact (hne hf').elim
      rw [UniformHypergraph.bootstrapTime_le_iff]
      simp only [UniformHypergraph.bootstrapIter_succ, UniformHypergraph.bootstrapIter_zero, hstep,
        UniformHypergraph.bootstrapStep_complete_left]
    · have hstep : H.bootstrapStep F = H := by
        ext e
        rw [UniformHypergraph.mem_bootstrapStep_edges_iff]
        refine ⟨?_, .inl⟩
        rintro (heH | ⟨_, _, φ, _, _⟩)
        · exact heH
        · have hle : Fintype.card U ≤ n := by
            simpa using Fintype.card_le_of_injective φ φ.injective
          exact (hcard hle).elim
      have hzero : H.bootstrapTime F = 0 :=
        UniformHypergraph.bootstrapTime_eq_zero_iff.mpr
          (UniformHypergraph.isBootstrapStable_iff.mpr hstep)
      omega

/-! ### 3. Unlabelled Copy Embedding Extraction and Pinned-Vertex Copy Counting -/

private lemma image_val_map_equiv {U V : Type*} [DecidableEq V] {S : Finset V}
    (ψ : U ≃ ↥S) (f : Finset U) :
    (f.map ψ.toEmbedding).image Subtype.val =
      f.map (ψ.toEmbedding.trans (Function.Embedding.subtype _)) := by
  ext v
  simp only [mem_image, mem_map, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
    Function.Embedding.coe_subtype]
  refine ⟨?_, fun ⟨u, hu, hvu⟩ ↦ ⟨ψ u, ⟨u, hu, rfl⟩, hvu⟩⟩
  rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨u, hu, rfl⟩

private lemma subtype_image_val_eq_self {V : Type*} [DecidableEq V] {S f : Finset V}
    (hfS : f ⊆ S) : (f.subtype (· ∈ S)).image Subtype.val = f := by
  ext x
  simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfS hx, hx⟩⟩

/-- Every unlabelled copy `D ∈ F.copiesIn H` arises from an injective map `φ : U ↪ V` whose image
is `D.1` and whose edge image on `F.edges` is `D.2`. -/
theorem exists_emb_of_mem_copiesIn {k : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    {D : Finset V × Finset (Finset V)} (hD : D ∈ F.copiesIn H) :
    ∃ φ : U ↪ V, D.1 = (univ : Finset U).map φ ∧ D.2 = F.edges.image (fun f ↦ f.map φ) := by
  rcases D with ⟨S, E'⟩
  rcases UniformHypergraph.mem_copiesIn_iff.mp hD with ⟨_, hE', hiso⟩
  rcases UniformHypergraph.isIso_iff.mp hiso with ⟨ψ⟩
  let φ : U ↪ V := ψ.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have himg_eq : ∀ f : Finset U, (f.map ψ.toEquiv.toEmbedding).image Subtype.val = f.map φ :=
    image_val_map_equiv ψ.toEquiv
  refine ⟨φ, ?_, ?_⟩
  · ext v
    simp only [mem_map, mem_univ, true_and]
    refine ⟨fun hvS ↦ ⟨ψ.toEquiv.symm ⟨v, hvS⟩, ?_⟩, ?_⟩
    · change (ψ.toEquiv (ψ.toEquiv.symm ⟨v, hvS⟩)).1 = v
      simp
    · rintro ⟨u, rfl⟩
      exact (ψ.toEquiv u).2
  · ext d
    simp only [mem_image]
    refine ⟨fun hdE' ↦ ?_, fun ⟨f, hfF, hEq⟩ ↦ hEq ▸ by
      rw [← himg_eq f]
      exact UniformHypergraph.mem_edges_restrictSubhypergraph_iff.mp
        (ψ.map_mem_edges_iff.mpr hfF)⟩
    let dS : Finset ↥S := d.subtype (· ∈ S)
    let f : Finset U := dS.map ψ.symm.toEquiv.toEmbedding
    have hdS_sub : d ⊆ S := (UniformHypergraph.mem_induce_edges_iff.mp (hE' hdE')).2
    have hfF : f ∈ F.edges := ψ.symm.map_mem_edges_iff.mpr
      (UniformHypergraph.mem_edges_restrictSubhypergraph_iff.mpr
        (by rwa [subtype_image_val_eq_self hdS_sub]))
    refine ⟨f, hfF, ?_⟩
    have hf_map : f.map ψ.toEquiv.toEmbedding = dS := by
      dsimp only [f]
      rw [UniformHypergraph.Iso.symm_toEquiv]
      ext x
      simp
    rw [← himg_eq f, hf_map, subtype_image_val_eq_self hdS_sub]

/-- Every unlabelled copy `D ∈ F.copiesIn H` has `D.2 ⊆ H.edges`, `#D.2 = #F.edges`, and every
edge `d ∈ D.2` satisfies `d ⊆ D.1`. -/
lemma mem_copiesIn_props {k : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    {D : Finset V × Finset (Finset V)} (hD : D ∈ F.copiesIn H) :
    D.2 ⊆ H.edges ∧ #D.2 = #F.edges ∧ ∀ d ∈ D.2, d ⊆ D.1 := by
  rcases UniformHypergraph.mem_copiesIn_iff.mp hD with ⟨_, hE', _⟩
  obtain ⟨φ, -, hD2⟩ := exists_emb_of_mem_copiesIn hD
  refine ⟨fun d hd ↦ (UniformHypergraph.mem_induce_edges_iff.mp (hE' hd)).1, ?_,
    fun d hd ↦ (UniformHypergraph.mem_induce_edges_iff.mp (hE' hd)).2⟩
  rw [hD2, card_image_of_injective _ (Finset.map_injective φ)]

private noncomputable def preimageEmb {U V : Type*} [Fintype U] {m : ℕ} {T₀ : Finset V}
    (eT : Fin m ≃ ↥T₀) (φ : U ↪ V) (hφ : T₀ ⊆ (univ : Finset U).map φ) : Fin m ↪ U :=
  have hex : ∀ i : Fin m, ∃ u : U, φ u = (eT i).1 := fun i ↦ by
    rcases mem_map.mp (hφ (eT i).2) with ⟨u, -, hu⟩
    exact ⟨u, hu⟩
  ⟨fun i ↦ Classical.choose (hex i), fun i j hij ↦ by
    have hi : φ (Classical.choose (hex i)) = (eT i).1 := Classical.choose_spec (hex i)
    have hj : φ (Classical.choose (hex j)) = (eT j).1 := Classical.choose_spec (hex j)
    have hEq : (eT i).1 = (eT j).1 := hi.symm.trans (congrArg φ hij |>.trans hj)
    exact eT.injective (Subtype.ext hEq)⟩

private lemma apply_preimageEmb {U V : Type*} [Fintype U] {m : ℕ} {T₀ : Finset V}
    (eT : Fin m ≃ ↥T₀) (φ : U ↪ V) (hφ : T₀ ⊆ (univ : Finset U).map φ) (i : Fin m) :
    φ (preimageEmb eT φ hφ i) = (eT i).1 :=
  Classical.choose_spec (show ∃ u : U, φ u = (eT i).1 by
    rcases mem_map.mp (hφ (eT i).2) with ⟨u, -, hu⟩; exact ⟨u, hu⟩)

private lemma card_emb_containing_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {m : ℕ} {T₀ : Finset V} (hT₀ : #T₀ = m) :
    Fintype.card {φ : U ↪ V // T₀ ⊆ (univ : Finset U).map φ} ≤
      (Fintype.card U).descFactorial m * (Fintype.card V) ^ (Fintype.card U - m) := by
  classical
  let eT : Fin m ≃ ↥T₀ := (Fintype.equivFinOfCardEq (by simp [hT₀])).symm
  let encode :
      {φ : U ↪ V // T₀ ⊆ (univ : Finset U).map φ} →
        Σ ψ : Fin m ↪ U, (↥((univ : Finset U) \ (univ : Finset (Fin m)).map ψ) → V) :=
    fun ⟨φ, hφ⟩ ↦ ⟨preimageEmb eT φ hφ, fun u ↦ φ u.1⟩
  have henc_inj : Function.Injective encode := by
    rintro ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ hEq
    refine Subtype.ext ?_
    ext u
    rcases Sigma.mk.inj_iff.mp hEq with ⟨hψ, hfun⟩
    by_cases hu : u ∈ (univ : Finset (Fin m)).map (preimageEmb eT φ₁ hφ₁)
    · rcases mem_map.mp hu with ⟨i, -, rfl⟩
      have h1 := apply_preimageEmb eT φ₁ hφ₁ i
      have h2 := apply_preimageEmb eT φ₂ hφ₂ i
      rw [← hψ] at h2
      exact h1.trans h2.symm
    · have hu₁ : u ∈ (univ : Finset U) \ (univ : Finset (Fin m)).map (preimageEmb eT φ₁ hφ₁) :=
        mem_sdiff.mpr ⟨mem_univ u, hu⟩
      have hu₂ : u ∈ (univ : Finset U) \ (univ : Finset (Fin m)).map (preimageEmb eT φ₂ hφ₂) := by
        rwa [← hψ]
      have harg_eq : ∀ {ψ₁ ψ₂ : Fin m ↪ U} (h : ψ₁ = ψ₂)
          (h₁ : u ∈ (univ : Finset U) \ (univ : Finset (Fin m)).map ψ₁)
          (h₂ : u ∈ (univ : Finset U) \ (univ : Finset (Fin m)).map ψ₂),
          HEq (⟨u, h₁⟩ : ↥((univ : Finset U) \ (univ : Finset (Fin m)).map ψ₁))
              (⟨u, h₂⟩ : ↥((univ : Finset U) \ (univ : Finset (Fin m)).map ψ₂)) := by
        rintro ψ₁ _ rfl h₁ h₂
        rfl
      have hres := congr_heq hfun (harg_eq hψ hu₁ hu₂)
      exact hres
  calc
    Fintype.card {φ : U ↪ V // T₀ ⊆ (univ : Finset U).map φ}
        ≤ Fintype.card
            (Σ ψ : Fin m ↪ U, (↥((univ : Finset U) \ (univ : Finset (Fin m)).map ψ) → V)) :=
          Fintype.card_le_of_injective encode henc_inj
    _ = ∑ ψ : Fin m ↪ U,
          Fintype.card (↥((univ : Finset U) \ (univ : Finset (Fin m)).map ψ) → V) :=
          Fintype.card_sigma
    _ = ∑ _ψ : Fin m ↪ U, (Fintype.card V) ^ (Fintype.card U - m) := by
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          rw [Fintype.card_fun, Fintype.card_coe, card_sdiff_of_subset (subset_univ _),
            card_univ, card_map, card_univ, Fintype.card_fin]
    _ = Fintype.card (Fin m ↪ U) * (Fintype.card V) ^ (Fintype.card U - m) := by
          rw [sum_const, card_univ, smul_eq_mul]
    _ = (Fintype.card U).descFactorial m * (Fintype.card V) ^ (Fintype.card U - m) := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin]

/-- Pinned-vertex copy-counting bound: the number of unlabelled copies of `F` in `G` whose vertex
set contains a fixed subset `T` of size at least `m` is at most
`(Fintype.card U).descFactorial m * (Fintype.card V) ^ (Fintype.card U - m)`. -/
theorem card_copiesIn_containing_le {k m : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (F : UniformHypergraph k U) (G : UniformHypergraph k V)
    {T : Finset V} (hT : m ≤ #T) :
    #((F.copiesIn G).filter fun D ↦ T ⊆ D.1) ≤
      (Fintype.card U).descFactorial m * (Fintype.card V) ^ (Fintype.card U - m) := by
  classical
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hT
  have hsub_filter :
      (F.copiesIn G).filter (fun D ↦ T ⊆ D.1) ⊆ (F.copiesIn G).filter (fun D ↦ T₀ ⊆ D.1) := by
    intro D hD
    rcases mem_filter.mp hD with ⟨hDF, hTD⟩
    exact mem_filter.mpr ⟨hDF, hT₀_sub.trans hTD⟩
  refine (card_le_card hsub_filter).trans ?_
  let S := (F.copiesIn G).filter (fun D ↦ T₀ ⊆ D.1)
  let toEmb : ↥S → {φ : U ↪ V // T₀ ⊆ (univ : Finset U).map φ} := fun ⟨D, hDS⟩ ↦
    have hD : D ∈ F.copiesIn G := (mem_filter.mp hDS).1
    have hTD : T₀ ⊆ D.1 := (mem_filter.mp hDS).2
    let φ := Classical.choose (exists_emb_of_mem_copiesIn hD)
    have hφ := Classical.choose_spec (exists_emb_of_mem_copiesIn hD)
    ⟨φ, hφ.1 ▸ hTD⟩
  have htoEmb_inj : Function.Injective toEmb := by
    rintro ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ hEq
    have hφ_eq : Classical.choose (exists_emb_of_mem_copiesIn (mem_filter.mp hD₁).1) =
        Classical.choose (exists_emb_of_mem_copiesIn (mem_filter.mp hD₂).1) :=
      congrArg Subtype.val hEq
    have h₁ := Classical.choose_spec (exists_emb_of_mem_copiesIn (mem_filter.mp hD₁).1)
    have h₂ := Classical.choose_spec (exists_emb_of_mem_copiesIn (mem_filter.mp hD₂).1)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [h₁.1, h₂.1, hφ_eq]
    · rw [h₁.2, h₂.2, hφ_eq]
  calc
    #S = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card {φ : U ↪ V // T₀ ⊆ (univ : Finset U).map φ} :=
        Fintype.card_le_of_injective toEmb htoEmb_inj
    _ ≤ (Fintype.card U).descFactorial m * (Fintype.card V) ^ (Fintype.card U - m) :=
        card_emb_containing_le hT₀_card

/-- Pinned-vertex vertex-set counting bound: the number of distinct vertex sets of unlabelled
copies of `F` in `G` that contain a fixed subset `T` of size at least `m` is at most
`(Fintype.card V) ^ (Fintype.card U - m)`. -/
theorem card_vertexSets_containing_le {k m : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (F : UniformHypergraph k U) (G : UniformHypergraph k V)
    {T : Finset V} (hT : m ≤ #T) :
    #(((F.copiesIn G).image Prod.fst).filter fun S ↦ T ⊆ S) ≤
      (Fintype.card V) ^ (Fintype.card U - m) := by
  classical
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hT
  let 𝒮 := ((F.copiesIn G).image Prod.fst).filter fun S ↦ T ⊆ S
  let 𝒯 := ((univ : Finset V) \ T₀).powersetCard (Fintype.card U - m)
  have hmap : 𝒮.image (fun S ↦ S \ T₀) ⊆ 𝒯 := by
    intro A hA
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases mem_filter.mp hS with ⟨hSimg, hTS⟩
    rcases mem_image.mp hSimg with ⟨D, hD, rfl⟩
    obtain ⟨φ, hD1, -⟩ := exists_emb_of_mem_copiesIn hD
    have hcardD1 : #D.1 = Fintype.card U := by rw [hD1, card_map, card_univ]
    have hT₀D1 : T₀ ⊆ D.1 := hT₀_sub.trans hTS
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro v hv
      rcases mem_sdiff.mp hv with ⟨_, hvT₀⟩
      exact mem_sdiff.mpr ⟨mem_univ v, hvT₀⟩
    · rw [card_sdiff_of_subset hT₀D1, hcardD1, hT₀_card]
  have hinj : Set.InjOn (fun S : Finset V ↦ S \ T₀) (𝒮 : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    dsimp only at hEq
    have h₁ : T₀ ⊆ S₁ := hT₀_sub.trans (mem_filter.mp hS₁).2
    have h₂ : T₀ ⊆ S₂ := hT₀_sub.trans (mem_filter.mp hS₂).2
    rw [← sdiff_union_of_subset h₁, ← sdiff_union_of_subset h₂, hEq]
  calc
    #𝒮 = #(𝒮.image (fun S ↦ S \ T₀)) := (card_image_of_injOn hinj).symm
    _ ≤ #𝒯 := card_le_card hmap
    _ = ((univ : Finset V) \ T₀).card.choose (Fintype.card U - m) := card_powersetCard _ _
    _ ≤ (Fintype.card V).choose (Fintype.card U - m) := by
          refine Nat.choose_le_choose _ ?_
          rw [card_sdiff_of_subset (subset_univ _), card_univ]
          exact Nat.sub_le _ _
    _ ≤ (Fintype.card V) ^ (Fintype.card U - m) := choose_le_pow _ _

/-! ### 4. Step-Edge Extraction for an `F`-Bootstrap Process -/

/-- Given an `F`-bootstrap process starting from `H` of running time `τ = H.bootstrapTime F`,
there exists a family of `τ` edges `e : Fin τ → Finset V` such that `e i` is newly added at
step `i.1 + 1`. -/
theorem exists_stepEdges_of_bootstrapTime {k : ℕ} {U V : Type*} [Fintype V]
    (H : UniformHypergraph k V) (F : UniformHypergraph k U) :
    ∃ e : Fin (H.bootstrapTime F) → Finset V,
      ∀ i : Fin (H.bootstrapTime F),
        e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges := by
  classical
  have hex : ∀ i : Fin (H.bootstrapTime F),
      ∃ e : Finset V,
        e ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e ∉ (H.bootstrapIter F i.1).edges := by
    intro i
    have hne : H.bootstrapIter F i.1 ≠ H.bootstrapIter F (i.1 + 1) :=
      (UniformHypergraph.le_bootstrapTime_iff.mp le_rfl) i.1 i.2
    have hsub : (H.bootstrapIter F i.1).edges ⊆ (H.bootstrapIter F (i.1 + 1)).edges :=
      UniformHypergraph.bootstrapIter_mono_nat H F (Nat.le_succ i.1)
    have hne_edges : (H.bootstrapIter F i.1).edges ≠ (H.bootstrapIter F (i.1 + 1)).edges :=
      fun hEq ↦ hne (UniformHypergraph.ext hEq)
    have hssub : (H.bootstrapIter F i.1).edges ⊂ (H.bootstrapIter F (i.1 + 1)).edges :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_edges⟩
    exact Finset.exists_of_ssubset hssub
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩

/-- The `k`-uniform hypergraph `G` whose edge set consists of one chosen newly-added edge `e i`
from each step `i + 1 ∈ {1, ..., τ}` of a `k`-uniform hypergraph process, given
`e : Fin τ → Finset V`. -/
@[expose] noncomputable def stepGraph {k τ : ℕ} {V : Type*} [DecidableEq V]
    (e : Fin τ → Finset V) (he : ∀ i, #(e i) = k) :
    UniformHypergraph k V where
  edges := (univ : Finset (Fin τ)).image e
  edge_card d hd := by
    rcases mem_image.mp hd with ⟨i, -, rfl⟩
    exact he i

/-- Edge-set specification for `stepGraph`. -/
@[simp] lemma edges_stepGraph {k τ : ℕ} {V : Type*} [DecidableEq V]
    (e : Fin τ → Finset V) (he : ∀ i, #(e i) = k) :
    (stepGraph e he).edges = (univ : Finset (Fin τ)).image e := rfl

/-- Helper showing every step edge `e i` has cardinality `k`. -/
lemma stepEdges_card {k : ℕ} {U V : Type*} [Fintype V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Fin (H.bootstrapTime F) → Finset V}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges) :
    ∀ i, #(e i) = k :=
  fun i ↦ (H.bootstrapIter F (i.1 + 1)).edge_card (e i) (he i).1

/-- The step-edge selection `e : Fin (H.bootstrapTime F) → Finset V` is injective. -/
lemma stepEdges_injective {k : ℕ} {U V : Type*} [Fintype V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Fin (H.bootstrapTime F) → Finset V}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges) :
    Function.Injective e := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i.1 + 1 ≤ j.1 := hlt
    have hmem : e i ∈ (H.bootstrapIter F j.1).edges :=
      UniformHypergraph.bootstrapIter_mono_nat H F hle (he i).1
    exact (he j).2 (hij ▸ hmem)
  · have hle : j.1 + 1 ≤ i.1 := hgt
    have hmem : e j ∈ (H.bootstrapIter F i.1).edges :=
      UniformHypergraph.bootstrapIter_mono_nat H F hle (he j).1
    exact (he i).2 (hij.symm ▸ hmem)

/-- The step-edge `e i` has edge-addition step index `i.1 + 1`. -/
lemma bootstrapAddStep_stepEdge {k : ℕ} {U V : Type*} [Fintype V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Fin (H.bootstrapTime F) → Finset V}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges)
    (i : Fin (H.bootstrapTime F)) :
    H.bootstrapAddStep F (e i) = i.1 + 1 :=
  UniformHypergraph.bootstrapAddStep_eq_succ_iff.mpr (he i)

/-- The hypergraph `stepGraph e hcard` has exactly `H.bootstrapTime F` edges. -/
lemma card_edges_stepGraph {k : ℕ} {U V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e i) = k}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges) :
    #(stepGraph e hcard).edges = H.bootstrapTime F := by
  rw [edges_stepGraph, card_image_of_injective _ (stepEdges_injective he), card_univ,
    Fintype.card_fin]

/-- Every edge of `stepGraph e hcard` belongs to `H.bootstrapClosure F`. -/
lemma stepGraph_edges_subset_bootstrapClosure {k : ℕ} {U V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e i) = k}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges) :
    (stepGraph e hcard).edges ⊆ (H.bootstrapClosure F).edges := by
  intro d hd
  rw [edges_stepGraph, mem_image] at hd
  rcases hd with ⟨i, -, rfl⟩
  rw [UniformHypergraph.bootstrapClosure_def]
  exact UniformHypergraph.bootstrapIter_mono_nat H F i.2 (he i).1

/-- Membership characterization for `(stepGraph e hcard).edges`. -/
lemma mem_stepGraph_edges_iff {k τ : ℕ} {V : Type*} [DecidableEq V]
    {e : Fin τ → Finset V} (hcard : ∀ i, #(e i) = k) {d : Finset V} :
    d ∈ (stepGraph e hcard).edges ↔ ∃ i : Fin τ, e i = d := by
  rw [edges_stepGraph, mem_image]
  simp

/-- The step-index map `H.bootstrapAddStep F` is injective on `stepGraph e hcard`. -/
lemma bootstrapAddStep_injOn_stepGraph {k : ℕ} {U V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e i) = k}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges) :
    Set.InjOn (H.bootstrapAddStep F)
      ((stepGraph e hcard).edges : Set (Finset V)) := by
  intro d₁ hd₁ d₂ hd₂ hEq
  rcases (mem_stepGraph_edges_iff hcard).mp hd₁ with ⟨i₁, rfl⟩
  rcases (mem_stepGraph_edges_iff hcard).mp hd₂ with ⟨i₂, rfl⟩
  rw [bootstrapAddStep_stepEdge he i₁, bootstrapAddStep_stepEdge he i₂] at hEq
  have hi : i₁ = i₂ := Fin.ext (Nat.succ.inj hEq)
  rw [hi]

end Papers.arxiv_2604_22630
