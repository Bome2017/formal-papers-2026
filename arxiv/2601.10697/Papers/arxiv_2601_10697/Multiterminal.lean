module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Mukherjee, Sagnik Chatterjee, Alhad
   Sethi, "Perfect Secret Key Generation for a class of Hypergraphical Sources",
   arXiv:2601.10697 (v3), https://arxiv.org/abs/2601.10697. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2601_10697.SourceModel

import Mathlib.FieldTheory.Finiteness

/-!
# Hypergraphical Secret Key Generation, Linear Omniscience, and Packing

This module formalizes Section II-B and Appendix A of Manuj Mukherjee, Sagnik Chatterjee, and Alhad
Sethi, *"Perfect Secret Key Generation for a Class of Hypergraphical Sources"*
(`arXiv:2601.10697v3`), building on the Section II-A multiterminal source and interactive public
communication definitions in `Papers.arxiv_2601_10697.SourceModel`.

## Main declarations

* `lemma_rank`, `lemma_rank_split`: Appendix A Lemma 12 (`lem:rank`).
* `SimpleHypergraph`, `incidentEdges`, `vertexIncidentEdges`, `fictitiousCopies`,
  `hypergraphPMF`, `hypergraphBlockPMF`, `hypergraphDMMS`, `hypergraphPartitionInfo`,
  `hypergraphSingletonInfo`, `hypergraphSKCapacity`, `IsTypeSHypergraph`,
  `hypergraphSingletonInfo_of_uniform`, `hypergraphSKCapacity_of_isTypeS_of_uniform`: Section II-B
  hypergraphical model and Equation (3) (`eq:typeS`).
* `HypergraphSKProtocol`, `HypergraphSKProtocol.IsPerfect`, `LinearCommScheme`,
  `LinearCommScheme.partyLocalMsg`, `LinearCommScheme.isInteractiveComm`, `lemma_master_exact`,
  `lemma_master`, `packedHypergraphSKProtocol`, `lemma_packedkeys`,
  `linearOmniscience_rate_le_hypergraphPartitionInfo`,
  `packed_linearOmniscience_rate_le_hypergraphPartitionInfo`,
  `isTypeSHypergraph_of_packed_linearOmniscience_rate`,
  `isTypeSHypergraph_of_linearOmniscience_rate`: Section II-B and Appendix A Lemmas 1 & 2,
  interactivity of linear communication schemes, partition upper bound, and Type-$\mathcal{S}$
  capacity optimality criterion.
* `not_exists_pos_perfect_hypergraph_sk_of_bipartition`,
  `not_exists_pos_perfect_hypergraph_sk_disconnected_two`,
  `not_exists_pos_perfect_hypergraph_sk_disconnected_three`: bipartition soundness theorem and
  disconnected-hypergraph soundness witnesses for interactive `HypergraphSKProtocol`s.

## Source correspondence

* Section II-B, Equation (3), Lemma 1, Lemma 2, and Appendix A, Lemma 12
  (`main.tex`) $\leftrightarrow$
  `hypergraphSKCapacity_of_isTypeS_of_uniform`, `LinearCommScheme.isInteractiveComm`,
  `lemma_master`, `lemma_packedkeys`, `lemma_rank`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10697

open scoped BigOperators
open Finset Matrix

/-! ### 1. Appendix A (`lem:rank`): Matrix Multiplication on Uniform Binary Vectors -/

section LemmaRank

/-- Pushforward of `PMF.uniformFintype V` along a surjective `ZMod 2`-linear map is uniform. -/
theorem map_uniformOfFintype_surjective_linearMap {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (L : V →ₗ[ZMod 2] W) (hsurj : Function.Surjective L) :
    (PMF.uniformFintype V).map L = PMF.uniformFintype W := by
  classical
  refine pmf_eq_uniformOfFintype_of_const _ fun w₁ w₂ ↦ ?_
  obtain ⟨v₁, rfl⟩ := hsurj w₁; obtain ⟨v₂, rfl⟩ := hsurj w₂
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  let shift : V ≃ V := Equiv.addRight (v₂ - v₁)
  conv_rhs => rw [← Equiv.sum_comp shift]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hiff : L v₂ = L (shift v) ↔ L v₁ = L v := by
    dsimp [shift]; rw [map_add, map_sub]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h]; abel⟩
    have hsub := congrArg (fun x ↦ x - (L v₂ - L v₁)) h
    rwa [sub_sub_cancel, add_sub_cancel_right] at hsub
  by_cases hv : L v₁ = L v
  · simp only [hv, hiff.mpr hv, ↓reduceIte, PMF.uniformFintype_apply]
  · simp only [hv, mt hiff.mp hv, ↓reduceIte]

private lemma logb_two_card_zmod2_module (W : Type*) [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] : Real.logb 2 (Fintype.card W) = (Module.finrank (ZMod 2) W : ℝ) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card 2, Nat.cast_pow,
    Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- For `L : V →ₗ[ZMod 2] W`, $H(L(Y)) = \dim(\mathrm{range}(L))$ for $Y \sim \mathrm{unif}(V)$. -/
theorem rvEntropyBits_uniformOfFintype_linearMap {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] (L : V →ₗ[ZMod 2] W) :
    rvEntropyBits (PMF.uniformFintype V) L =
      (Module.finrank (ZMod 2) (LinearMap.range L) : ℝ) := by
  let _ : Fintype ↥(LinearMap.range L) := Fintype.ofFinite _
  have hcomp : (L : V → W) = fun v ↦ Subtype.val (L.rangeRestrict v) := rfl
  rw [hcomp, rvEntropyBits_comp_of_injective _ L.rangeRestrict Subtype.val_injective,
    rvEntropyBits_def,
    map_uniformOfFintype_surjective_linearMap L.rangeRestrict L.surjective_rangeRestrict,
    pmfEntropyBits_uniformOfFintype, logb_two_card_zmod2_module]

/-- **Lemma 12 (`lem:rank`, entropy formula)**: $H(B Y) = \dim(\mathrm{span}(\mathrm{rows}(B)))$. -/
theorem rvEntropyBits_uniformOfFintype_mulVec {R₂ S : Type*} [Fintype R₂] [DecidableEq R₂]
    [Fintype S] [DecidableEq S] (B : Matrix R₂ S (ZMod 2)) :
    rvEntropyBits (PMF.uniformFintype (S → ZMod 2)) B.mulVec =
      (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) : ℝ) := by
  change rvEntropyBits (PMF.uniformFintype (S → ZMod 2)) B.mulVecLin = _
  rw [rvEntropyBits_uniformOfFintype_linearMap B.mulVecLin]
  exact congrArg Nat.cast B.rank_eq_finrank_span_row

/-- For uniform binary $Y$, $I(A Y; B Y) = \dim(\mathrm{rowSpan}(A) \cap \mathrm{rowSpan}(B))$. -/
theorem rvMutualInfoBits_uniformOfFintype_mulVec_eq_finrank_inf {R₁ R₂ S : Type*}
    [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂] [Fintype S] [DecidableEq S]
    (A : Matrix R₁ S (ZMod 2)) (B : Matrix R₂ S (ZMod 2)) :
    rvMutualInfoBits (PMF.uniformFintype (S → ZMod 2)) A.mulVec B.mulVec =
      (Module.finrank (ZMod 2)
        ↥(Submodule.span (ZMod 2) (Set.range A) ⊓
          Submodule.span (ZMod 2) (Set.range B)) : ℝ) := by
  rw [rvMutualInfoBits_def, rvEntropyBits_uniformOfFintype_mulVec A,
    rvEntropyBits_uniformOfFintype_mulVec B]
  let e : ((R₁ ⊕ R₂) → ZMod 2) ≃ (R₁ → ZMod 2) × (R₂ → ZMod 2) :=
    Equiv.sumArrowEquivProdArrow R₁ R₂ (ZMod 2)
  have hjoint_fn : (fun y : S → ZMod 2 ↦ (A.mulVec y, B.mulVec y)) =
      fun y ↦ e ((Matrix.of (Sum.elim A B)).mulVec y) := by ext y i <;> rfl
  have hrange : Set.range (Matrix.of (Sum.elim A B)) = Set.range A ∪ Set.range B := by
    ext v; refine ⟨?_, ?_⟩
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  rw [hjoint_fn, rvEntropyBits_comp_equiv,
    rvEntropyBits_uniformOfFintype_mulVec (Matrix.of (Sum.elim A B)), hrange, Submodule.span_union]
  have hdim_real :
      (Module.finrank (ZMod 2)
          ↥(Submodule.span (ZMod 2) (Set.range A) ⊔
            Submodule.span (ZMod 2) (Set.range B)) : ℝ) +
        (Module.finrank (ZMod 2)
          ↥(Submodule.span (ZMod 2) (Set.range A) ⊓
            Submodule.span (ZMod 2) (Set.range B)) : ℝ) =
      (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A)) : ℝ) +
        (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) (Set.range A)) (Submodule.span (ZMod 2) (Set.range B))
  linarith

/-- **Lemma 12 (`lem:rank`, Appendix A, lines 390–407)**:
$I(A Y; B Y) = 0$ and $H(B Y) = \dim(\mathrm{rowSpan}(B))$. -/
theorem lemma_rank {R₁ R₂ S : Type*} [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
    [Fintype S] [DecidableEq S] (A : Matrix R₁ S (ZMod 2)) (B : Matrix R₂ S (ZMod 2))
    (hdisj : Submodule.span (ZMod 2) (Set.range A) ⊓ Submodule.span (ZMod 2) (Set.range B) = ⊥) :
    rvMutualInfoBits (PMF.uniformFintype (S → ZMod 2)) A.mulVec B.mulVec = 0 ∧
      rvEntropyBits (PMF.uniformFintype (S → ZMod 2)) B.mulVec =
        (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) : ℝ) := by
  refine ⟨?_, rvEntropyBits_uniformOfFintype_mulVec B⟩
  rw [rvMutualInfoBits_uniformOfFintype_mulVec_eq_finrank_inf, hdisj, finrank_bot, Nat.cast_zero]

/-- Row-split specialization of **Lemma 12 (`lem:rank`)** for `Matrix (Fin l) (Fin s) (ZMod 2)`. -/
theorem lemma_rank_split {l s : ℕ} (M : Matrix (Fin l) (Fin s) (ZMod 2)) (l' : ℕ)
    (hdisj : Submodule.span (ZMod 2) (Set.range (fun i : {i : Fin l // i.1 < l'} ↦ M i.1)) ⊓
      Submodule.span (ZMod 2) (Set.range (fun i : {i : Fin l // l' ≤ i.1} ↦ M i.1)) = ⊥) :
    rvMutualInfoBits (PMF.uniformFintype (Fin s → ZMod 2))
        (Matrix.of (fun i : {i : Fin l // i.1 < l'} ↦ M i.1)).mulVec
        (Matrix.of (fun i : {i : Fin l // l' ≤ i.1} ↦ M i.1)).mulVec = 0 ∧
      rvEntropyBits (PMF.uniformFintype (Fin s → ZMod 2))
        (Matrix.of (fun i : {i : Fin l // l' ≤ i.1} ↦ M i.1)).mulVec =
        (Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            (Set.range (fun i : {i : Fin l // l' ≤ i.1} ↦ M i.1))) : ℝ) :=
  lemma_rank (Matrix.of (fun i : {i : Fin l // i.1 < l'} ↦ M i.1))
    (Matrix.of (fun i : {i : Fin l // l' ≤ i.1} ↦ M i.1)) hdisj

end LemmaRank

/-! ### 2. Section II-B: Hypergraphical Source Model, Partition Information, and Equation (3) -/

section HypergraphicalModel

variable {α M : Type*}

/-- A simple hypergraph on vertex set `M` is a finite set of finite vertex subsets. -/
abbrev SimpleHypergraph (M : Type*) : Type _ := Finset (Finset M)

/-- Hyperedges $\mathcal{E}_C$ incident to a coalition $C \subseteq M$ (Section II-B, line 202). -/
@[expose] def incidentEdges [DecidableEq M] (E : Finset α) (verts : α → Finset M) (C : Finset M) :
    Finset α := E.filter fun e ↦ (verts e ∩ C).Nonempty

/-- Definitional unfolding of `incidentEdges`. -/
theorem incidentEdges_def [DecidableEq M] (E : Finset α) (verts : α → Finset M) (C : Finset M) :
    incidentEdges E verts C = E.filter fun e ↦ (verts e ∩ C).Nonempty := rfl

/-- Membership characterization for `incidentEdges E verts C`. -/
@[simp, grind =]
theorem mem_incidentEdges [DecidableEq M] {E : Finset α} {verts : α → Finset M} {C : Finset M}
    {e : α} : e ∈ incidentEdges E verts C ↔ e ∈ E ∧ (verts e ∩ C).Nonempty := Finset.mem_filter

/-- `incidentEdges E verts C` is a subset of `E`. -/
theorem incidentEdges_subset [DecidableEq M] (E : Finset α) (verts : α → Finset M) (C : Finset M) :
    incidentEdges E verts C ⊆ E := Finset.filter_subset _ E

/-- Hyperedges $\mathcal{E}_i$ incident to vertex $i \in M$ (Section II-B, line 202). -/
@[expose] def vertexIncidentEdges [DecidableEq M] (E : Finset α) (verts : α → Finset M) (i : M) :
    Finset α := E.filter fun e ↦ i ∈ verts e

/-- Definitional unfolding of `vertexIncidentEdges`. -/
theorem vertexIncidentEdges_def [DecidableEq M] (E : Finset α) (verts : α → Finset M) (i : M) :
    vertexIncidentEdges E verts i = E.filter fun e ↦ i ∈ verts e := rfl

/-- Membership characterization for `vertexIncidentEdges E verts i`. -/
@[simp, grind =]
theorem mem_vertexIncidentEdges [DecidableEq M] {E : Finset α} {verts : α → Finset M} {i : M}
    {e : α} : e ∈ vertexIncidentEdges E verts i ↔ e ∈ E ∧ i ∈ verts e := Finset.mem_filter

/-- `vertexIncidentEdges E verts i` is a subset of `E`. -/
theorem vertexIncidentEdges_subset [DecidableEq M] (E : Finset α) (verts : α → Finset M) (i : M) :
    vertexIncidentEdges E verts i ⊆ E := Finset.filter_subset _ E

/-- For a singleton coalition `{i}`, `incidentEdges E verts {i} = vertexIncidentEdges E verts i`. -/
@[simp, grind =]
theorem incidentEdges_singleton [DecidableEq M] (E : Finset α) (verts : α → Finset M) (i : M) :
    incidentEdges E verts {i} = vertexIncidentEdges E verts i := by
  ext e; simp only [mem_incidentEdges, mem_vertexIncidentEdges, Finset.inter_singleton]
  split_ifs with h <;> simp [h]

/-- Double counting of vertex-hyperedge incidences: $\sum_i |\mathcal{E}_i| = \sum_e |e|$. -/
theorem sum_card_vertexIncidentEdges [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) :
    ∑ i : M, (vertexIncidentEdges E verts i).card = ∑ e ∈ E, (verts e).card := by
  have h1 : ∀ i : M, (vertexIncidentEdges E verts i).card =
      ∑ e ∈ E, if i ∈ verts e then 1 else 0 := fun i ↦ by
    rw [vertexIncidentEdges_def, Finset.card_filter]
  have h2 : ∀ e ∈ E, (verts e).card = ∑ i : M, if i ∈ verts e then 1 else 0 := fun e _ ↦ by
    rw [← Finset.card_filter, Finset.filter_univ_mem]
  simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e he ↦ (h2 e he).symm

/-- In a $t$-uniform hypergraph, $\sum_{i \in M} |\mathcal{E}_i| = t |\mathcal{E}|$. -/
theorem sum_card_vertexIncidentEdges_of_uniform [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) {t : ℕ} (hunif : ∀ e ∈ E, (verts e).card = t) :
    ∑ i : M, (vertexIncidentEdges E verts i).card = t * E.card := by
  rw [sum_card_vertexIncidentEdges, Finset.sum_congr rfl fun e he ↦ hunif e he,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- The $n|\mathcal{E}|$ fictitious hyperedge copies $\mathcal{E}^{(n)}$ (Section II-B). -/
@[expose] def fictitiousCopies (E : Finset α) (n : ℕ) : Finset (α × Fin n) :=
  E ×ˢ (Finset.univ : Finset (Fin n))

/-- Definitional unfolding of `fictitiousCopies`. -/
theorem fictitiousCopies_def (E : Finset α) (n : ℕ) :
    fictitiousCopies E n = E ×ˢ (Finset.univ : Finset (Fin n)) := rfl

/-- Membership characterization for `fictitiousCopies E n`. -/
@[simp, grind =]
theorem mem_fictitiousCopies {E : Finset α} {n : ℕ} {ej : α × Fin n} :
    ej ∈ fictitiousCopies E n ↔ ej.1 ∈ E := by simp [fictitiousCopies]

/-- Cardinality of `fictitiousCopies E n`: $|\mathcal{E}^{(n)}| = |\mathcal{E}| \cdot n$. -/
@[simp, grind =]
theorem card_fictitiousCopies (E : Finset α) (n : ℕ) :
    (fictitiousCopies E n).card = E.card * n := by simp [fictitiousCopies]

/-- Single-letter hypergraphical edge distribution $\mathrm{unif}(\{0, 1\}^{\mathcal{E}})$. -/
def hypergraphPMF [DecidableEq α] (E : Finset α) : PMF (E → ZMod 2) :=
  PMF.uniformFintype (E → ZMod 2)

/-- Definitional unfolding of `hypergraphPMF`. -/
theorem hypergraphPMF_def [DecidableEq α] (E : Finset α) :
    hypergraphPMF E = PMF.uniformFintype (E → ZMod 2) := by rw [hypergraphPMF]

/-- Blocklength-$n$ hypergraphical edge distribution on $\mathcal{E}^{(n)}$. -/
def hypergraphBlockPMF [DecidableEq α] (E : Finset α) (n : ℕ) :
    PMF (fictitiousCopies E n → ZMod 2) := PMF.uniformFintype (fictitiousCopies E n → ZMod 2)

/-- Definitional unfolding of `hypergraphBlockPMF`. -/
theorem hypergraphBlockPMF_def [DecidableEq α] (E : Finset α) (n : ℕ) :
    hypergraphBlockPMF E n = PMF.uniformFintype (fictitiousCopies E n → ZMod 2) := by
  rw [hypergraphBlockPMF]

/-- Single-letter coalition observation $X_C = (\xi_e : e \in \mathcal{E}_C)$. -/
@[expose] def hypergraphSubsetObs [DecidableEq M] (E : Finset α) (verts : α → Finset M)
    (C : Finset M) (ξ : E → ZMod 2) : incidentEdges E verts C → ZMod 2 :=
  fun e ↦ ξ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩

/-- Definitional unfolding of `hypergraphSubsetObs`. -/
theorem hypergraphSubsetObs_def [DecidableEq M] (E : Finset α) (verts : α → Finset M)
    (C : Finset M) (ξ : E → ZMod 2) :
    hypergraphSubsetObs E verts C ξ = fun e ↦ ξ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩ := rfl

/-- Pointwise evaluation of `hypergraphSubsetObs`. -/
@[simp, grind =]
theorem hypergraphSubsetObs_apply [DecidableEq M] (E : Finset α) (verts : α → Finset M)
    (C : Finset M) (ξ : E → ZMod 2) (e : incidentEdges E verts C) :
    hypergraphSubsetObs E verts C ξ e = ξ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩ := rfl

/-- Single-letter observation $X_i = (\xi_e : e \in \mathcal{E}_i)$ of party $i \in M$. -/
@[expose] def hypergraphPartyObs [DecidableEq M] (E : Finset α) (verts : α → Finset M) (i : M)
    (ξ : E → ZMod 2) : vertexIncidentEdges E verts i → ZMod 2 :=
  fun e ↦ ξ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩

/-- Definitional unfolding of `hypergraphPartyObs`. -/
theorem hypergraphPartyObs_def [DecidableEq M] (E : Finset α) (verts : α → Finset M) (i : M)
    (ξ : E → ZMod 2) :
    hypergraphPartyObs E verts i ξ = fun e ↦ ξ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩ := rfl

/-- Pointwise evaluation of `hypergraphPartyObs`. -/
@[simp, grind =]
theorem hypergraphPartyObs_apply [DecidableEq M] (E : Finset α) (verts : α → Finset M) (i : M)
    (ξ : E → ZMod 2) (e : vertexIncidentEdges E verts i) :
    hypergraphPartyObs E verts i ξ e = ξ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩ := rfl

/-- Blocklength-$n$ observation $X_i^n$ of party $i \in M$. -/
@[expose] def hypergraphBlockPartyObs [DecidableEq M] (E : Finset α) (verts : α → Finset M)
    (n : ℕ) (i : M) (ξ : fictitiousCopies E n → ZMod 2) :
    Fin n → vertexIncidentEdges E verts i → ZMod 2 :=
  fun t e ↦ ξ ⟨(e.1, t), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp e.2).1, Finset.mem_univ t⟩⟩

/-- Definitional unfolding of `hypergraphBlockPartyObs`. -/
theorem hypergraphBlockPartyObs_def [DecidableEq M] (E : Finset α) (verts : α → Finset M) (n : ℕ)
    (i : M) (ξ : fictitiousCopies E n → ZMod 2) :
    hypergraphBlockPartyObs E verts n i ξ = fun t e ↦
      ξ ⟨(e.1, t), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp e.2).1, Finset.mem_univ t⟩⟩ := rfl

/-- Pointwise evaluation of `hypergraphBlockPartyObs`. -/
@[simp, grind =]
theorem hypergraphBlockPartyObs_apply [DecidableEq M] (E : Finset α) (verts : α → Finset M) (n : ℕ)
    (i : M) (ξ : fictitiousCopies E n → ZMod 2) (t : Fin n) (e : vertexIncidentEdges E verts i) :
    hypergraphBlockPartyObs E verts n i ξ t e =
      ξ ⟨(e.1, t), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp e.2).1, Finset.mem_univ t⟩⟩ := rfl

/-- Restricting a uniform binary vector on `E` to any subset `S ⊆ E` yields a uniform vector. -/
theorem map_restrict_uniformOfFintype [DecidableEq α] {E S : Finset α} (hS : S ⊆ E) :
    (PMF.uniformFintype (E → ZMod 2)).map (fun (ξ : E → ZMod 2) (e : S) ↦ ξ ⟨e.1, hS e.2⟩) =
      PMF.uniformFintype (S → ZMod 2) := by
  let L : (E → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun ξ e ↦ ξ ⟨e.1, hS e.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine map_uniformOfFintype_surjective_linearMap L fun y ↦ ?_
  refine ⟨fun e ↦ if h : e.1 ∈ S then y ⟨e.1, h⟩ else 0, ?_⟩; ext ⟨e, he⟩; simp [L, he]

/-- Coalition observation entropy $H(X_C) = |\mathcal{E}_C|$ (Section II-B, line 193). -/
@[simp, grind =]
theorem rvEntropyBits_hypergraphSubsetObs [DecidableEq α] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) (C : Finset M) :
    rvEntropyBits (hypergraphPMF E) (hypergraphSubsetObs E verts C) =
      ((incidentEdges E verts C).card : ℝ) := by
  rw [rvEntropyBits_def, hypergraphPMF_def,
    show (hypergraphSubsetObs E verts C : (E → ZMod 2) → _) =
      fun ξ e ↦ ξ ⟨e.1, incidentEdges_subset E verts C e.2⟩ from rfl,
    map_restrict_uniformOfFintype (incidentEdges_subset E verts C),
    pmfEntropyBits_uniformOfFintype, logb_two_card_zmod2_module, Module.finrank_pi,
    Fintype.card_coe]

/-- Single-party observation entropy $H(X_i) = |\mathcal{E}_i|$ (Section II-B, line 193). -/
@[simp, grind =]
theorem rvEntropyBits_hypergraphPartyObs [DecidableEq α] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) (i : M) :
    rvEntropyBits (hypergraphPMF E) (hypergraphPartyObs E verts i) =
      ((vertexIncidentEdges E verts i).card : ℝ) := by
  rw [rvEntropyBits_def, hypergraphPMF_def,
    show (hypergraphPartyObs E verts i : (E → ZMod 2) → _) =
      fun ξ e ↦ ξ ⟨e.1, vertexIncidentEdges_subset E verts i e.2⟩ from rfl,
    map_restrict_uniformOfFintype (vertexIncidentEdges_subset E verts i),
    pmfEntropyBits_uniformOfFintype, logb_two_card_zmod2_module, Module.finrank_pi,
    Fintype.card_coe]

/-- Joint edge entropy $H(\xi) = |\mathcal{E}|$ under `hypergraphPMF E`. -/
@[simp, grind =]
theorem rvEntropyBits_hypergraphPMF_id [DecidableEq α] (E : Finset α) :
    rvEntropyBits (hypergraphPMF E) id = (E.card : ℝ) := by
  rw [rvEntropyBits_def, PMF.map_id, hypergraphPMF_def, pmfEntropyBits_uniformOfFintype,
    logb_two_card_zmod2_module, Module.finrank_pi, Fintype.card_coe]

/-- The DMMS `DMMS M (fun i ↦ vertexIncidentEdges E verts i → ZMod 2)` induced by `(E, verts)`. -/
def hypergraphDMMS [DecidableEq α] [DecidableEq M] (E : Finset α) (verts : α → Finset M) :
    DMMS M (fun i ↦ vertexIncidentEdges E verts i → ZMod 2) :=
  (hypergraphPMF E).map (fun ξ i ↦ hypergraphPartyObs E verts i ξ)

/-- Definitional unfolding of `hypergraphDMMS`. -/
theorem hypergraphDMMS_def [DecidableEq α] [DecidableEq M] (E : Finset α) (verts : α → Finset M) :
    hypergraphDMMS E verts =
      (hypergraphPMF E).map (fun ξ i ↦ hypergraphPartyObs E verts i ξ) := by rw [hypergraphDMMS]

/-- Under `hypergraphDMMS E verts`, the coalition entropy $H(X_C)$ equals $|\mathcal{E}_C|$. -/
@[simp, grind =]
theorem rvEntropyBits_hypergraphDMMS_subsetObs [DecidableEq α] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) (C : Finset M) :
    rvEntropyBits (hypergraphDMMS E verts) (dmmsSubsetObs C) =
      ((incidentEdges E verts C).card : ℝ) := by
  let liftC : (incidentEdges E verts C → ZMod 2) →
      (∀ i : C, vertexIncidentEdges E verts i.1 → ZMod 2) :=
    fun y i e ↦ y ⟨e.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e.2).1,
      ⟨i.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp e.2).2, i.2⟩⟩⟩⟩
  have hinj : Function.Injective liftC := fun y₁ y₂ h ↦ by
    ext ⟨e, he⟩; obtain ⟨heE, ⟨i, hi⟩⟩ := Finset.mem_filter.mp he
    obtain ⟨hie, hiC⟩ := Finset.mem_inter.mp hi
    exact congrFun (congrFun h ⟨i, hiC⟩) ⟨e, Finset.mem_filter.mpr ⟨heE, hie⟩⟩
  have hmap : (hypergraphDMMS E verts).map (dmmsSubsetObs C) =
      ((hypergraphPMF E).map (hypergraphSubsetObs E verts C)).map liftC := by
    rw [hypergraphDMMS_def, PMF.map_comp, PMF.map_comp]; rfl
  rw [rvEntropyBits_def, hmap, pmfEntropyBits_map_of_injective _ hinj, ← rvEntropyBits_def,
    rvEntropyBits_hypergraphSubsetObs]

/-- When every edge is nonempty, $H(X_{\mathcal{M}}) = |\mathcal{E}|$ under `hypergraphDMMS`. -/
theorem rvEntropyBits_hypergraphDMMS_id [Fintype M] [DecidableEq α] [DecidableEq M]
    (E : Finset α) (verts : α → Finset M) (hne : ∀ e ∈ E, (verts e).Nonempty) :
    rvEntropyBits (hypergraphDMMS E verts) id = (E.card : ℝ) := by
  have hinj : Function.Injective (fun (ξ : E → ZMod 2) (i : M) ↦ hypergraphPartyObs E verts i ξ) :=
    fun ξ₁ ξ₂ h ↦ by
      ext ⟨e, he⟩; obtain ⟨i, hi⟩ := hne e he
      exact congrFun (congrFun h i) ⟨e, Finset.mem_filter.mpr ⟨he, hi⟩⟩
  rw [rvEntropyBits_def, PMF.map_id, hypergraphDMMS_def,
    pmfEntropyBits_map_of_injective _ hinj, ← PMF.map_id (hypergraphPMF E), ← rvEntropyBits_def,
    rvEntropyBits_hypergraphPMF_id]

/-- Combinatorial partition information $I_{\mathcal{P}}(X_{\mathcal{M}})$ of `(E, verts)`. -/
def hypergraphPartitionInfo [Fintype M] [DecidableEq M] (E : Finset α) (verts : α → Finset M)
    (P : Finpartition (Finset.univ : Finset M)) : ℝ :=
  (1 / ((P.parts.card : ℝ) - 1)) *
    ((∑ C ∈ P.parts, ((incidentEdges E verts C).card : ℝ)) - (E.card : ℝ))

/-- Definitional unfolding of `hypergraphPartitionInfo`. -/
theorem hypergraphPartitionInfo_def [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) (P : Finpartition (Finset.univ : Finset M)) :
    hypergraphPartitionInfo E verts P =
      (1 / ((P.parts.card : ℝ) - 1)) *
        ((∑ C ∈ P.parts, ((incidentEdges E verts C).card : ℝ)) - (E.card : ℝ)) := by
  rw [hypergraphPartitionInfo]

/-- On `hypergraphDMMS`, `dmmsPartitionInfo` equals `hypergraphPartitionInfo`. -/
theorem dmmsPartitionInfo_hypergraphDMMS [Fintype M] [DecidableEq M] [DecidableEq α]
    (E : Finset α) (verts : α → Finset M) (hne : ∀ e ∈ E, (verts e).Nonempty)
    (P : Finpartition (Finset.univ : Finset M)) :
    dmmsPartitionInfo (hypergraphDMMS E verts) P = hypergraphPartitionInfo E verts P := by
  rw [dmmsPartitionInfo_def, hypergraphPartitionInfo_def,
    rvEntropyBits_hypergraphDMMS_id E verts hne]
  simp_rw [rvEntropyBits_hypergraphDMMS_subsetObs]

/-- Combinatorial singleton-partition information $I_{\mathcal{S}}(X_{\mathcal{M}})$. -/
def hypergraphSingletonInfo [Fintype M] [DecidableEq M] (E : Finset α) (verts : α → Finset M) : ℝ :=
  (1 / ((Fintype.card M : ℝ) - 1)) *
    ((∑ i : M, ((vertexIncidentEdges E verts i).card : ℝ)) - (E.card : ℝ))

/-- Definitional unfolding of `hypergraphSingletonInfo`. -/
theorem hypergraphSingletonInfo_def [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) :
    hypergraphSingletonInfo E verts =
      (1 / ((Fintype.card M : ℝ) - 1)) *
        ((∑ i : M, ((vertexIncidentEdges E verts i).card : ℝ)) - (E.card : ℝ)) := by
  rw [hypergraphSingletonInfo]

/-- `hypergraphPartitionInfo` at `singletonFinpartition M` equals `hypergraphSingletonInfo`. -/
@[simp, grind =]
theorem hypergraphPartitionInfo_singletonFinpartition [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) :
    hypergraphPartitionInfo E verts (singletonFinpartition M) =
      hypergraphSingletonInfo E verts := by
  rw [hypergraphPartitionInfo_def, hypergraphSingletonInfo_def,
    card_parts_singletonFinpartition, parts_singletonFinpartition, Finset.sum_map]; simp

/-- Secret key capacity expression $C_{\mathrm{SK}}(\mathcal{H})$ for `(E, verts)`. -/
def hypergraphSKCapacity [Fintype M] [DecidableEq M] (E : Finset α) (verts : α → Finset M) : ℝ :=
  ⨅ P : {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card},
    hypergraphPartitionInfo E verts P.1

/-- Definitional unfolding of `hypergraphSKCapacity`. -/
theorem hypergraphSKCapacity_def [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) :
    hypergraphSKCapacity E verts =
      ⨅ P : {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card},
        hypergraphPartitionInfo E verts P.1 := by rw [hypergraphSKCapacity]

/-- On `hypergraphDMMS`, `chanZhengCapacity` equals `hypergraphSKCapacity`. -/
theorem chanZhengCapacity_hypergraphDMMS [Fintype M] [DecidableEq M] [DecidableEq α]
    (E : Finset α) (verts : α → Finset M) (hne : ∀ e ∈ E, (verts e).Nonempty) :
    chanZhengCapacity (hypergraphDMMS E verts) = hypergraphSKCapacity E verts := by
  rw [chanZhengCapacity_def, hypergraphSKCapacity_def]
  exact iInf_congr fun P ↦ dmmsPartitionInfo_hypergraphDMMS E verts hne P.1

/-- For every nontrivial partition `P`, `hypergraphSKCapacity ≤ hypergraphPartitionInfo`. -/
theorem hypergraphSKCapacity_le_hypergraphPartitionInfo [Fintype M] [DecidableEq M]
    (E : Finset α) (verts : α → Finset M) (P : Finpartition (Finset.univ : Finset M))
    (hP : 1 < P.parts.card) : hypergraphSKCapacity E verts ≤ hypergraphPartitionInfo E verts P :=
  ciInf_le (bddBelow_range_nontrivialFinpartition _) ⟨P, hP⟩

/-- Greatest-lower-bound property of `hypergraphSKCapacity` when `2 ≤ Fintype.card M`. -/
theorem le_hypergraphSKCapacity [Fintype M] [DecidableEq M] (E : Finset α) (verts : α → Finset M)
    (hM : 2 ≤ Fintype.card M) {c : ℝ}
    (hc : ∀ P : Finpartition (Finset.univ : Finset M), 1 < P.parts.card →
      c ≤ hypergraphPartitionInfo E verts P) : c ≤ hypergraphSKCapacity E verts := by
  have : Nonempty {P : Finpartition (Finset.univ : Finset M) // 1 < P.parts.card} :=
    ⟨⟨singletonFinpartition M, one_lt_card_parts_singletonFinpartition hM⟩⟩
  exact le_ciInf fun P ↦ hc P.1 P.2

/-- Type-$\mathcal{S}$ hypergraphical source (Section II-B, line 195). -/
def IsTypeSHypergraph [Fintype M] [DecidableEq M] (E : Finset α) (verts : α → Finset M) : Prop :=
  ∀ P : Finpartition (Finset.univ : Finset M), 1 < P.parts.card →
    hypergraphSingletonInfo E verts ≤ hypergraphPartitionInfo E verts P

/-- Definitional unfolding of `IsTypeSHypergraph`. -/
theorem isTypeSHypergraph_def [Fintype M] [DecidableEq M] (E : Finset α) (verts : α → Finset M) :
    IsTypeSHypergraph E verts = (∀ P : Finpartition (Finset.univ : Finset M), 1 < P.parts.card →
      hypergraphSingletonInfo E verts ≤ hypergraphPartitionInfo E verts P) := by
  rw [IsTypeSHypergraph]

/-- When every hyperedge is nonempty, `IsTypeSDMMS` on `hypergraphDMMS` is `IsTypeSHypergraph`. -/
theorem isTypeSDMMS_hypergraphDMMS_iff [Fintype M] [DecidableEq M] [DecidableEq α]
    (E : Finset α) (verts : α → Finset M) (hne : ∀ e ∈ E, (verts e).Nonempty) :
    IsTypeSDMMS (hypergraphDMMS E verts) ↔ IsTypeSHypergraph E verts := by
  rw [isTypeSDMMS_def, isTypeSHypergraph_def]
  refine forall_congr' fun P ↦ imp_congr_right fun _ ↦ ?_
  rw [dmmsSingletonInfo_def, dmmsPartitionInfo_hypergraphDMMS E verts hne,
    dmmsPartitionInfo_hypergraphDMMS E verts hne, hypergraphPartitionInfo_singletonFinpartition]

/-- For a Type-$\mathcal{S}$ hypergraph with `2 ≤ Fintype.card M`, capacity is singleton info. -/
theorem hypergraphSKCapacity_eq_singletonInfo [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) (hM : 2 ≤ Fintype.card M) (hS : IsTypeSHypergraph E verts) :
    hypergraphSKCapacity E verts = hypergraphSingletonInfo E verts :=
  le_antisymm
    ((hypergraphSKCapacity_le_hypergraphPartitionInfo E verts (singletonFinpartition M)
      (one_lt_card_parts_singletonFinpartition hM)).trans_eq
      (hypergraphPartitionInfo_singletonFinpartition E verts))
    (le_hypergraphSKCapacity E verts hM hS)

/-- **Equation (3) (`eq:typeS`, Section II-B, line 197 — singleton information formula)**. -/
theorem hypergraphSingletonInfo_of_uniform [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) {t : ℕ} (hunif : ∀ e ∈ E, (verts e).card = t) :
    hypergraphSingletonInfo E verts =
      ((t : ℝ) - 1) / ((Fintype.card M : ℝ) - 1) * (E.card : ℝ) := by
  have hsum : (∑ i : M, ((vertexIncidentEdges E verts i).card : ℝ)) = (t : ℝ) * (E.card : ℝ) := by
    exact_mod_cast sum_card_vertexIncidentEdges_of_uniform E verts hunif
  rw [hypergraphSingletonInfo_def, hsum]; ring

/-- **Equation (3) (`eq:typeS`, Section II-B, line 197 — Type-$\mathcal{S}$ uniform capacity)**. -/
theorem hypergraphSKCapacity_of_isTypeS_of_uniform [Fintype M] [DecidableEq M] (E : Finset α)
    (verts : α → Finset M) {t : ℕ} (hM : 2 ≤ Fintype.card M) (hS : IsTypeSHypergraph E verts)
    (hunif : ∀ e ∈ E, (verts e).card = t) :
    hypergraphSKCapacity E verts =
      ((t : ℝ) - 1) / ((Fintype.card M : ℝ) - 1) * (E.card : ℝ) := by
  rw [hypergraphSKCapacity_eq_singletonInfo E verts hM hS,
    hypergraphSingletonInfo_of_uniform E verts hunif]

end HypergraphicalModel

/-! ### 3. Section II-B & Appendix A: Linear Schemes, Lemmas 1 & 2, and Partition Upper Bound -/

section LinearOmniscienceAndPacking

variable {α M : Type*}

/-- Interactive blocklength-$n$ secret key protocol on `(E, verts)` with $k$-bit key
`Fin k → ZMod 2`. -/
structure HypergraphSKProtocol [DecidableEq M] (E : Finset α) (verts : α → Finset M) (n : ℕ)
    (F : Type*) (k : ℕ) where
  /-- Public communication $F(\xi)$ computed from the edge random variables $\xi$. -/
  comm : (fictitiousCopies E n → ZMod 2) → F
  /-- Party $i$'s local key decoder $\varphi_i(X_i^n, F) \in \{0, 1\}^k$. -/
  localKey : (i : M) → (Fin n → vertexIncidentEdges E verts i → ZMod 2) → F → (Fin k → ZMod 2)
  /-- Target $k$-bit secret key random variable $K(\xi) \in \{0, 1\}^k$. -/
  secretKey : (fictitiousCopies E n → ZMod 2) → (Fin k → ZMod 2)
  /-- Interactivity constraint: `comm` is generated round by round from party observations. -/
  interactive : IsInteractiveComm (hypergraphBlockPartyObs E verts n) comm

/-- Perfect secret key condition for `HypergraphSKProtocol`:
$0 < n$, $K_i = K$, $I(K; F) = 0$, $H(K) = k$. -/
def HypergraphSKProtocol.IsPerfect [DecidableEq α] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} {F : Type*} [Fintype F] {k : ℕ}
    (prot : HypergraphSKProtocol E verts n F k) : Prop :=
  0 < n ∧
  (∀ (ξ : fictitiousCopies E n → ZMod 2) (i : M),
    prot.localKey i (hypergraphBlockPartyObs E verts n i ξ) (prot.comm ξ) = prot.secretKey ξ) ∧
  rvMutualInfoBits (hypergraphBlockPMF E n) prot.secretKey prot.comm = 0 ∧
  rvEntropyBits (hypergraphBlockPMF E n) prot.secretKey = (k : ℝ)

/-- Definitional unfolding of `HypergraphSKProtocol.IsPerfect`. -/
theorem HypergraphSKProtocol.isPerfect_def [DecidableEq α] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} {F : Type*} [Fintype F] {k : ℕ}
    (prot : HypergraphSKProtocol E verts n F k) :
    prot.IsPerfect =
      (0 < n ∧
      (∀ (ξ : fictitiousCopies E n → ZMod 2) (i : M),
        prot.localKey i (hypergraphBlockPartyObs E verts n i ξ) (prot.comm ξ) =
          prot.secretKey ξ) ∧
      rvMutualInfoBits (hypergraphBlockPMF E n) prot.secretKey prot.comm = 0 ∧
      rvEntropyBits (hypergraphBlockPMF E n) prot.secretKey = (k : ℝ)) := by
  rw [HypergraphSKProtocol.IsPerfect]

/-- Key rate $k / n$ (in bits per source sample) of a `HypergraphSKProtocol`. -/
def HypergraphSKProtocol.keyRate [DecidableEq M] {E : Finset α} {verts : α → Finset M} {n : ℕ}
    {F : Type*} {k : ℕ} (_prot : HypergraphSKProtocol E verts n F k) : ℝ := (k : ℝ) / (n : ℝ)

/-- Definitional unfolding of `HypergraphSKProtocol.keyRate`. -/
theorem HypergraphSKProtocol.keyRate_def [DecidableEq M] {E : Finset α} {verts : α → Finset M}
    {n : ℕ} {F : Type*} {k : ℕ} (prot : HypergraphSKProtocol E verts n F k) :
    prot.keyRate = (k : ℝ) / (n : ℝ) := by rw [HypergraphSKProtocol.keyRate]

/-- Linear public communication scheme (Section II-B, line 204) on `(E, verts)`. -/
structure LinearCommScheme (E : Finset α) (verts : α → Finset M) (n : ℕ) where
  /-- Number of bits $r_i$ transmitted by party $i$. -/
  numMsgs : M → ℕ
  /-- Party $i$'s communication matrix $M_i \in \{0, 1\}^{r_i \times n|\mathcal{E}|}$. -/
  mat : (i : M) → Matrix (Fin (numMsgs i)) (fictitiousCopies E n) (ZMod 2)
  /-- Locality condition: $M_i(\mathrm{row}, e(t)) \neq 0 \implies i \in \mathrm{verts}(e)$. -/
  local_support : ∀ (i : M) (row : Fin (numMsgs i)) (ej : fictitiousCopies E n),
    mat i row ej ≠ 0 → i ∈ verts ej.1.1

/-- Total number of transmitted bits $r = \sum_{i \in M} r_i$ in a `LinearCommScheme`. -/
@[expose] def LinearCommScheme.totalBits [Fintype M] {E : Finset α} {verts : α → Finset M} {n : ℕ}
    (S : LinearCommScheme E verts n) : ℕ := ∑ i : M, S.numMsgs i

/-- Definitional unfolding of `LinearCommScheme.totalBits`. -/
theorem LinearCommScheme.totalBits_def [Fintype M] {E : Finset α} {verts : α → Finset M} {n : ℕ}
    (S : LinearCommScheme E verts n) : S.totalBits = ∑ i : M, S.numMsgs i := rfl

/-- Party $i$'s transmitted message vector $M_i \xi \in \{0, 1\}^{r_i}$. -/
@[expose] def LinearCommScheme.partyMsg {E : Finset α} {verts : α → Finset M} {n : ℕ}
    (S : LinearCommScheme E verts n) (i : M) (ξ : fictitiousCopies E n → ZMod 2) :
    Fin (S.numMsgs i) → ZMod 2 := (S.mat i).mulVec ξ

/-- Definitional unfolding of `LinearCommScheme.partyMsg`. -/
theorem LinearCommScheme.partyMsg_def {E : Finset α} {verts : α → Finset M}
    {n : ℕ} (S : LinearCommScheme E verts n) (i : M) (ξ : fictitiousCopies E n → ZMod 2) :
    S.partyMsg i ξ = (S.mat i).mulVec ξ := rfl

/-- Full public communication transcript $F(\xi) = (M_i \xi : i \in M)$. -/
@[expose] def LinearCommScheme.comm {E : Finset α} {verts : α → Finset M} {n : ℕ}
    (S : LinearCommScheme E verts n) (ξ : fictitiousCopies E n → ZMod 2) :
    (i : M) → Fin (S.numMsgs i) → ZMod 2 := fun i ↦ S.partyMsg i ξ

/-- Definitional unfolding of `LinearCommScheme.comm`. -/
theorem LinearCommScheme.comm_def {E : Finset α} {verts : α → Finset M} {n : ℕ}
    (S : LinearCommScheme E verts n) (ξ : fictitiousCopies E n → ZMod 2) :
    S.comm ξ = fun i ↦ S.partyMsg i ξ := rfl

/-- Party $i$'s transmitted message computed strictly from its local observation
`obs : Fin n → vertexIncidentEdges E verts i → ZMod 2`. -/
def LinearCommScheme.partyLocalMsg [DecidableEq M] {E : Finset α} {verts : α → Finset M}
    {n : ℕ} (S : LinearCommScheme E verts n) (i : M)
    (obs : Fin n → vertexIncidentEdges E verts i → ZMod 2) :
    Fin (S.numMsgs i) → ZMod 2 :=
  fun row ↦ ∑ ej : fictitiousCopies E n,
    if h : i ∈ verts ej.1.1 then
      S.mat i row ej * obs ej.1.2 ⟨ej.1.1, mem_vertexIncidentEdges.mpr
        ⟨mem_fictitiousCopies.mp ej.2, h⟩⟩
    else 0

/-- Evaluating `S.partyLocalMsg i` on party $i$'s block observation recovers `S.partyMsg i`. -/
@[simp, grind =]
theorem LinearCommScheme.partyLocalMsg_hypergraphBlockPartyObs [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} (S : LinearCommScheme E verts n)
    (i : M) (ξ : fictitiousCopies E n → ZMod 2) :
    S.partyLocalMsg i (hypergraphBlockPartyObs E verts n i ξ) = S.partyMsg i ξ := by
  ext row
  rw [LinearCommScheme.partyLocalMsg, LinearCommScheme.partyMsg_def]
  change (∑ ej : fictitiousCopies E n, _) = ∑ ej : fictitiousCopies E n, S.mat i row ej * ξ ej
  refine Finset.sum_congr rfl fun ej _ ↦ ?_
  split_ifs with h
  · rfl
  · have hmat : S.mat i row ej = 0 := by
      by_contra hne
      exact h (S.local_support i row ej hne)
    rw [hmat, zero_mul]

/-- Every `LinearCommScheme` defines an interactive communication map `S.comm` relative to
`hypergraphBlockPartyObs E verts n`. -/
theorem LinearCommScheme.isInteractiveComm [Finite M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} (S : LinearCommScheme E verts n) :
    IsInteractiveComm (hypergraphBlockPartyObs E verts n) S.comm := by
  have hcomm : S.comm = fun ξ i ↦ S.partyLocalMsg i (hypergraphBlockPartyObs E verts n i ξ) := by
    funext ξ i
    exact (S.partyLocalMsg_hypergraphBlockPartyObs i ξ).symm
  rw [hcomm]
  exact IsInteractiveComm.of_list (hypergraphBlockPartyObs E verts n) S.partyLocalMsg

/-- Combined communication matrix $M = [M_1^T | \dots | M_m^T]^T$ (Appendix A, line 413). -/
def LinearCommScheme.combinedMat {E : Finset α} {verts : α → Finset M} {n : ℕ}
    (S : LinearCommScheme E verts n) :
    Matrix (Σ i : M, Fin (S.numMsgs i)) (fictitiousCopies E n) (ZMod 2) := fun ir ↦ S.mat ir.1 ir.2

/-- Definitional unfolding of `LinearCommScheme.combinedMat`. -/
theorem LinearCommScheme.combinedMat_def {E : Finset α} {verts : α → Finset M} {n : ℕ}
    (S : LinearCommScheme E verts n) : S.combinedMat = fun ir ↦ S.mat ir.1 ir.2 := by
  funext ir
  rw [LinearCommScheme.combinedMat]

/-- Equivalence between uncurried and curried binary message tuples. -/
def sigmaFinEquivPi {M : Type*} (r : M → ℕ) :
    ((Σ i : M, Fin (r i)) → ZMod 2) ≃ ((i : M) → Fin (r i) → ZMod 2) where
  toFun v i row := v ⟨i, row⟩
  invFun f ir := f ir.1 ir.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Perfect omniscience for a linear communication scheme (Section II-B, line 204). -/
def LinearCommScheme.AchievesPerfectOmniscience [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} (S : LinearCommScheme E verts n) : Prop :=
  ∀ i : M, ∃ decode : (Fin n → vertexIncidentEdges E verts i → ZMod 2) →
      ((j : M) → Fin (S.numMsgs j) → ZMod 2) → (fictitiousCopies E n → ZMod 2),
    ∀ ξ : fictitiousCopies E n → ZMod 2,
      decode (hypergraphBlockPartyObs E verts n i ξ) (S.comm ξ) = ξ

/-- Definitional unfolding of `LinearCommScheme.AchievesPerfectOmniscience`. -/
theorem LinearCommScheme.achievesPerfectOmniscience_def [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} (S : LinearCommScheme E verts n) :
    S.AchievesPerfectOmniscience =
      (∀ i : M, ∃ decode : (Fin n → vertexIncidentEdges E verts i → ZMod 2) →
          ((j : M) → Fin (S.numMsgs j) → ZMod 2) → (fictitiousCopies E n → ZMod 2),
        ∀ ξ : fictitiousCopies E n → ZMod 2,
          decode (hypergraphBlockPartyObs E verts n i ξ) (S.comm ξ) = ξ) := by
  rw [LinearCommScheme.AchievesPerfectOmniscience]

/-- `S.AchievesPerfectOmniscience` holds iff $\xi \mapsto (X_i^n(\xi), F(\xi))$ is injective. -/
theorem LinearCommScheme.achievesPerfectOmniscience_iff_injective [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} (S : LinearCommScheme E verts n) :
    S.AchievesPerfectOmniscience ↔
      ∀ i : M, Function.Injective (fun ξ ↦ (hypergraphBlockPartyObs E verts n i ξ, S.comm ξ)) := by
  classical
  refine ⟨fun h i ξ₁ ξ₂ heq ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨decode, hdec⟩ := h i
    have h1 := congrArg (fun p ↦ decode p.1 p.2) heq; dsimp only at h1; rwa [hdec ξ₁, hdec ξ₂] at h1
  · refine ⟨fun obs f ↦
      if hex : ∃ ξ, hypergraphBlockPartyObs E verts n i ξ = obs ∧ S.comm ξ = f
      then hex.choose else 0, fun ξ ↦ ?_⟩
    have hex : ∃ ξ', hypergraphBlockPartyObs E verts n i ξ' =
        hypergraphBlockPartyObs E verts n i ξ ∧ S.comm ξ' = S.comm ξ := ⟨ξ, rfl, rfl⟩
    simp only [hex, ↓reduceDIte]; exact h i (Prod.ext hex.choose_spec.1 hex.choose_spec.2)

/-- **Lemma 1 (`lem:master`, Section II-B line 208 & Appendix A lines 411–416)**. -/
theorem lemma_master_exact [Fintype M] [DecidableEq M] [DecidableEq α]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} (hn : 0 < n)
    (S : LinearCommScheme E verts n) (hOmni : S.AchievesPerfectOmniscience)
    (k₀ : ℕ) (hk₀ : k₀ + S.totalBits ≤ E.card * n) :
    ∃ prot : HypergraphSKProtocol E verts n ((i : M) → Fin (S.numMsgs i) → ZMod 2) k₀,
      prot.IsPerfect ∧ prot.comm = S.comm ∧ prot.keyRate = (k₀ : ℝ) / (n : ℝ) := by
  let W_comm : Submodule (ZMod 2) (fictitiousCopies E n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range S.combinedMat)
  obtain ⟨W_key, hCompl⟩ := Submodule.exists_isCompl W_comm
  let k := Module.finrank (ZMod 2) W_key
  have hsum_dim : Module.finrank (ZMod 2) W_comm + k = E.card * n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hCompl
    rwa [Module.finrank_pi, Fintype.card_coe, card_fictitiousCopies] at h1
  have hcomm_le : Module.finrank (ZMod 2) W_comm ≤ S.totalBits := by
    have h1 : Module.finrank (ZMod 2) W_comm = S.combinedMat.rank :=
      S.combinedMat.rank_eq_finrank_span_row.symm
    have h2 : S.combinedMat.rank ≤ Fintype.card (Σ i : M, Fin (S.numMsgs i)) :=
      S.combinedMat.rank_le_card_height
    have h3 : Fintype.card (Σ i : M, Fin (S.numMsgs i)) = S.totalBits := by
      simp [LinearCommScheme.totalBits]
    omega
  have hk₀_le_k : k₀ ≤ k := by omega
  let b : Module.Basis (Fin k) (ZMod 2) W_key := Module.finBasis (ZMod 2) W_key
  let K_full : Matrix (Fin k) (fictitiousCopies E n) (ZMod 2) := fun j ↦ (b j).1
  let K_mat : Matrix (Fin k₀) (fictitiousCopies E n) (ZMod 2) :=
    fun j ↦ K_full (Fin.castLE hk₀_le_k j)
  have hK_full_span : Submodule.span (ZMod 2) (Set.range K_full) = W_key := by
    have hrange : Set.range K_full = W_key.subtype '' Set.range b := by ext x; simp [K_full]
    rw [hrange, ← LinearMap.map_span, b.span_eq, Submodule.map_subtype_top]
  have hK_mat_le : Submodule.span (ZMod 2) (Set.range K_mat) ≤ W_key := by
    rw [← hK_full_span]; refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩; exact ⟨Fin.castLE hk₀_le_k j, rfl⟩
  have hdisj : Submodule.span (ZMod 2) (Set.range S.combinedMat) ⊓
      Submodule.span (ZMod 2) (Set.range K_mat) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left W_comm hK_mat_le).trans hCompl.inf_eq_bot.le)
  have hfull_ent : rvEntropyBits (hypergraphBlockPMF E n) K_full.mulVec =
      Real.logb 2 (Fintype.card (Fin k → ZMod 2)) := by
    rw [hypergraphBlockPMF_def, rvEntropyBits_uniformOfFintype_mulVec, hK_full_span,
      logb_two_card_zmod2_module, Module.finrank_pi, Fintype.card_fin]
  have hfull_unif : (hypergraphBlockPMF E n).map K_full.mulVec =
      PMF.uniformFintype (Fin k → ZMod 2) :=
    (rvEntropyBits_eq_logb_card_iff (hypergraphBlockPMF E n) K_full.mulVec).mp hfull_ent
  let proj : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k₀ → ZMod 2) :=
    { toFun := fun y j ↦ y (Fin.castLE hk₀_le_k j),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hproj_surj : Function.Surjective proj := fun z ↦
    ⟨fun j ↦ if h : j.1 < k₀ then z ⟨j.1, h⟩ else 0, by ext ⟨j, hj⟩; simp [proj, hj]⟩
  have hK_mat_unif : (hypergraphBlockPMF E n).map K_mat.mulVec =
      PMF.uniformFintype (Fin k₀ → ZMod 2) := by
    have hcomp : K_mat.mulVec = proj ∘ K_full.mulVec := rfl
    rw [hcomp, ← PMF.map_comp, hfull_unif]
    exact map_uniformOfFintype_surjective_linearMap proj hproj_surj
  have hK_mat_ent : rvEntropyBits (hypergraphBlockPMF E n) K_mat.mulVec = (k₀ : ℝ) := by
    rw [rvEntropyBits_def, hK_mat_unif, pmfEntropyBits_uniformOfFintype,
      logb_two_card_zmod2_module, Module.finrank_pi, Fintype.card_fin]
  have hmi_comb : rvMutualInfoBits (hypergraphBlockPMF E n) S.combinedMat.mulVec K_mat.mulVec = 0 :=
    (lemma_rank S.combinedMat K_mat hdisj).1
  have hmi : rvMutualInfoBits (hypergraphBlockPMF E n) K_mat.mulVec S.comm = 0 := by
    rw [rvMutualInfoBits_comm]
    have hcomm_eq : S.comm = fun ξ ↦ sigmaFinEquivPi S.numMsgs (S.combinedMat.mulVec ξ) := rfl
    rw [hcomm_eq, rvMutualInfoBits_comp_equiv_left]; exact hmi_comb
  choose decode hdecode using hOmni
  refine ⟨{
    comm := S.comm
    localKey := fun i obs f ↦ K_mat.mulVec (decode i obs f)
    secretKey := K_mat.mulVec
    interactive := S.isInteractiveComm
  }, ⟨hn, fun ξ i ↦ by dsimp only; rw [hdecode i ξ], hmi, hK_mat_ent⟩, rfl, ?_⟩
  rw [HypergraphSKProtocol.keyRate_def]

/-- **Lemma 1 (`lem:master`, Section II-B line 208 & Appendix A lines 411–416 — rate version)**. -/
theorem lemma_master [Fintype M] [DecidableEq M] [DecidableEq α]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} (hn : 0 < n)
    (S : LinearCommScheme E verts n) (hOmni : S.AchievesPerfectOmniscience)
    (hr : S.totalBits ≤ E.card * n) :
    ∃ prot : HypergraphSKProtocol E verts n
        ((i : M) → Fin (S.numMsgs i) → ZMod 2) (E.card * n - S.totalBits),
      prot.IsPerfect ∧ prot.comm = S.comm ∧
      prot.keyRate = (E.card : ℝ) - (S.totalBits : ℝ) / (n : ℝ) := by
  obtain ⟨prot, hperf, hcomm, hrate⟩ :=
    lemma_master_exact hn S hOmni (E.card * n - S.totalBits) (Nat.sub_add_cancel hr).le
  refine ⟨prot, hperf, hcomm, hrate.trans ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_sub hr, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hn_ne]

/-- Restricting a blocklength-$n$ edge vector to $E_{\mathrm{sub}} \subseteq \mathcal{E}^{(n)}$. -/
def restrictToSubHypergraph {E : Finset α} {n : ℕ} {E_sub : Finset (α × Fin n)}
    (hsub : E_sub ⊆ fictitiousCopies E n) (ξ : fictitiousCopies E n → ZMod 2) :
    fictitiousCopies E_sub 1 → ZMod 2 := fun ej ↦ ξ ⟨ej.1.1, hsub (Finset.mem_product.mp ej.2).1⟩

/-- Definitional unfolding of `restrictToSubHypergraph`. -/
theorem restrictToSubHypergraph_def {E : Finset α} {n : ℕ} {E_sub : Finset (α × Fin n)}
    (hsub : E_sub ⊆ fictitiousCopies E n) (ξ : fictitiousCopies E n → ZMod 2) :
    restrictToSubHypergraph hsub ξ =
      fun ej ↦ ξ ⟨ej.1.1, hsub (Finset.mem_product.mp ej.2).1⟩ := by
  funext ej
  rw [restrictToSubHypergraph]

/-- Restricting party $i$'s blocklength-$n$ local observation to $E_{\mathrm{sub}}$. -/
def restrictPartyObsToSub [DecidableEq M] {E : Finset α} {verts : α → Finset M} {n : ℕ}
    {E_sub : Finset (α × Fin n)} (hsub : E_sub ⊆ fictitiousCopies E n) (i : M)
    (obs : Fin n → vertexIncidentEdges E verts i → ZMod 2) :
    Fin 1 → vertexIncidentEdges E_sub (fun ej ↦ verts ej.1) i → ZMod 2 :=
  fun _ e ↦ obs e.1.2 ⟨e.1.1, Finset.mem_filter.mpr
    ⟨(Finset.mem_product.mp (hsub (Finset.mem_filter.mp e.2).1)).1,
      (Finset.mem_filter.mp e.2).2⟩⟩

/-- `restrictPartyObsToSub` commutes with `hypergraphBlockPartyObs`. -/
@[simp, grind =]
theorem restrictPartyObsToSub_hypergraphBlockPartyObs [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} {E_sub : Finset (α × Fin n)}
    (hsub : E_sub ⊆ fictitiousCopies E n) (i : M) (ξ : fictitiousCopies E n → ZMod 2) :
    restrictPartyObsToSub hsub i (hypergraphBlockPartyObs E verts n i ξ) =
      hypergraphBlockPartyObs E_sub (fun ej ↦ verts ej.1) 1 i
        (restrictToSubHypergraph hsub ξ) := by
  ext t e
  rw [restrictPartyObsToSub, hypergraphBlockPartyObs_apply, hypergraphBlockPartyObs_apply,
    restrictToSubHypergraph]

/-- Equivalence between a tuple of bit-vectors and a flat bit-vector `Fin (∑ l, k l) → ZMod 2`. -/
def flattenBitTupleEquiv {s : ℕ} (k : Fin s → ℕ) :
    (∀ l : Fin s, Fin (k l) → ZMod 2) ≃ (Fin (∑ l : Fin s, k l) → ZMod 2) :=
  (sigmaFinEquivPi k).symm.trans
    (Equiv.arrowCongr (Fintype.equivFinOfCardEq (by simp)) (Equiv.refl (ZMod 2)))

/-- Packed secret key protocol on `(E, verts)` at blocklength $n$ (Lemma 2, lines 418–423). -/
def packedHypergraphSKProtocol [DecidableEq M] {E : Finset α} {verts : α → Finset M}
    {n s : ℕ} {E_sub : Fin s → Finset (α × Fin n)}
    (hsub : ∀ l : Fin s, E_sub l ⊆ fictitiousCopies E n) {F : Fin s → Type*} {k : Fin s → ℕ}
    (prot : ∀ l : Fin s, HypergraphSKProtocol (E_sub l) (fun ej ↦ verts ej.1) 1 (F l) (k l)) :
    HypergraphSKProtocol E verts n (∀ l : Fin s, F l) (∑ l : Fin s, k l) where
  comm ξ l := (prot l).comm (restrictToSubHypergraph (hsub l) ξ)
  localKey i obs f := flattenBitTupleEquiv k fun l ↦
    (prot l).localKey i (restrictPartyObsToSub (hsub l) i obs) (f l)
  secretKey ξ := flattenBitTupleEquiv k fun l ↦
    (prot l).secretKey (restrictToSubHypergraph (hsub l) ξ)
  interactive := IsInteractiveComm.piFin fun l ↦
    ((prot l).interactive).comp_obs
      (φ := restrictToSubHypergraph (hsub l))
      (ψ := fun i ↦ restrictPartyObsToSub (hsub l) i)
      (fun i ξ ↦ (restrictPartyObsToSub_hypergraphBlockPartyObs (hsub l) i ξ).symm)

/-- Key rate of `packedHypergraphSKProtocol` is $(\sum_{l=1}^s k_l) / n$. -/
@[simp, grind =]
theorem packedHypergraphSKProtocol_keyRate [DecidableEq M] {E : Finset α} {verts : α → Finset M}
    {n s : ℕ} {E_sub : Fin s → Finset (α × Fin n)}
    (hsub : ∀ l : Fin s, E_sub l ⊆ fictitiousCopies E n) {F : Fin s → Type*} {k : Fin s → ℕ}
    (prot : ∀ l : Fin s, HypergraphSKProtocol (E_sub l) (fun ej ↦ verts ej.1) 1 (F l) (k l)) :
    (packedHypergraphSKProtocol hsub prot).keyRate = (∑ l : Fin s, (k l : ℝ)) / (n : ℝ) := by
  rw [HypergraphSKProtocol.keyRate_def, Nat.cast_sum]

/-- **Lemma 2 (`lem:packedkeys`, Section II-B line 219 & Appendix A lines 418–423)**. -/
theorem lemma_packedkeys [DecidableEq α] [DecidableEq M] {E : Finset α} {verts : α → Finset M}
    {n s : ℕ} (hn : 0 < n) {E_sub : Fin s → Finset (α × Fin n)}
    (hsub : ∀ l : Fin s, E_sub l ⊆ fictitiousCopies E n)
    (hdisj : Pairwise fun l₁ l₂ : Fin s ↦ Disjoint (E_sub l₁) (E_sub l₂))
    {F : Fin s → Type*} [∀ l, Fintype (F l)] {k : Fin s → ℕ}
    (prot : ∀ l : Fin s, HypergraphSKProtocol (E_sub l) (fun ej ↦ verts ej.1) 1 (F l) (k l))
    (hperf : ∀ l : Fin s, (prot l).IsPerfect) :
    (packedHypergraphSKProtocol hsub prot).IsPerfect ∧
      (packedHypergraphSKProtocol hsub prot).keyRate = (∑ l : Fin s, (k l : ℝ)) / (n : ℝ) := by
  let restrictAll : (fictitiousCopies E n → ZMod 2) →ₗ[ZMod 2]
      (∀ l : Fin s, fictitiousCopies (E_sub l) 1 → ZMod 2) :=
    { toFun := fun ξ l ↦ restrictToSubHypergraph (hsub l) ξ,
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  have hsurj : Function.Surjective restrictAll := fun y ↦ by
    refine ⟨fun ej ↦ if h : ∃ l : Fin s, ej.1 ∈ E_sub l then
      y h.choose ⟨(ej.1, 0), Finset.mem_product.mpr ⟨h.choose_spec, Finset.mem_univ 0⟩⟩ else 0, ?_⟩
    ext l ⟨⟨e, t⟩, he⟩
    have he_sub : e ∈ E_sub l := (Finset.mem_product.mp he).1
    have hex : ∃ l' : Fin s, e ∈ E_sub l' := ⟨l, he_sub⟩
    have hchoose : hex.choose = l := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec he_sub
    have ht : t = 0 := Fin.ext (by omega); subst ht
    simp only [restrictAll, restrictToSubHypergraph, LinearMap.coe_mk, AddHom.coe_mk,
      hex, ↓reduceDIte]
    have hgen : ∀ (l₁ : Fin s) (h₁ : e ∈ E_sub l₁) (_ : l₁ = l),
        y l₁ ⟨(e, 0), Finset.mem_product.mpr ⟨h₁, Finset.mem_univ 0⟩⟩ = y l ⟨(e, 0), he⟩ := by
      rintro _ h₁ rfl; rfl
    exact hgen hex.choose hex.choose_spec hchoose
  have hmap_unif : (hypergraphBlockPMF E n).map restrictAll =
      PMF.uniformFintype (∀ l : Fin s, fictitiousCopies (E_sub l) 1 → ZMod 2) :=
    map_uniformOfFintype_surjective_linearMap restrictAll hsurj
  refine ⟨⟨hn, fun ξ i ↦ ?_, ?_, ?_⟩, packedHypergraphSKProtocol_keyRate hsub prot⟩
  · dsimp [packedHypergraphSKProtocol]
    congr 1; funext l; exact (hperf l).2.1 (restrictToSubHypergraph (hsub l) ξ) i
  · dsimp [packedHypergraphSKProtocol]; rw [rvMutualInfoBits_comp_equiv_left]
    have hpush : rvMutualInfoBits (hypergraphBlockPMF E n)
        (fun ξ l ↦ (prot l).secretKey (restrictToSubHypergraph (hsub l) ξ))
        (fun ξ l ↦ (prot l).comm (restrictToSubHypergraph (hsub l) ξ)) =
        rvMutualInfoBits ((hypergraphBlockPMF E n).map restrictAll)
          (fun z l ↦ (prot l).secretKey (z l)) (fun z l ↦ (prot l).comm (z l)) := by
      simp only [rvMutualInfoBits_def, rvEntropyBits_def, PMF.map_comp]; rfl
    rw [hpush, hmap_unif, rvMutualInfoBits_uniformOfFintype_pi]
    exact Finset.sum_eq_zero fun l _ ↦ (hperf l).2.2.1
  · dsimp [packedHypergraphSKProtocol]; rw [rvEntropyBits_comp_equiv]
    have hpush : rvEntropyBits (hypergraphBlockPMF E n)
        (fun ξ l ↦ (prot l).secretKey (restrictToSubHypergraph (hsub l) ξ)) =
        rvEntropyBits ((hypergraphBlockPMF E n).map restrictAll)
          (fun z l ↦ (prot l).secretKey (z l)) := by
      simp only [rvEntropyBits_def, PMF.map_comp]; rfl
    rw [hpush, hmap_unif, rvEntropyBits_uniformOfFintype_pi, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (hperf l).2.2.2

/-- Coalition cut bound $|\mathcal{E}| - |\mathcal{E}_C| \le \sum_{j \notin C} r_j$. -/
theorem card_sdiff_incidentEdges_le_sum_numMsgs [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} (S : LinearCommScheme E verts 1)
    (hOmni : S.AchievesPerfectOmniscience) {C : Finset M} (hC : C.Nonempty) :
    E.card - (incidentEdges E verts C).card ≤ ∑ j ∈ Finset.univ \ C, S.numMsgs j := by
  classical
  obtain ⟨i, hiC⟩ := hC
  let E_compl := E \ incidentEdges E verts C
  let extZero : (E_compl → ZMod 2) → (fictitiousCopies E 1 → ZMod 2) :=
    fun u ej ↦ if h : ej.1.1 ∈ E_compl then u ⟨ej.1.1, h⟩ else 0
  have hnotMem_compl : ∀ {j : M} {e : α}, j ∈ C → j ∈ verts e → e ∉ E_compl :=
    fun hjC hje he ↦ (Finset.mem_sdiff.mp he).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, ⟨_, Finset.mem_inter.mpr ⟨hje, hjC⟩⟩⟩)
  have hobs_zero : ∀ u : E_compl → ZMod 2,
      hypergraphBlockPartyObs E verts 1 i (extZero u) = 0 := fun u ↦ by
    ext t e; simp [hypergraphBlockPartyObs, extZero, hnotMem_compl hiC (Finset.mem_filter.mp e.2).2]
  have hmsg_zero : ∀ (u : E_compl → ZMod 2) {j : M}, j ∈ C →
      S.partyMsg j (extZero u) = 0 := fun u j hjC ↦ by
    ext row; dsimp [LinearCommScheme.partyMsg, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun ej _ ↦ ?_
    by_cases hmat : S.mat j row ej = 0 <;>
      simp [hmat, extZero, hnotMem_compl hjC, S.local_support j row ej]
  let outsideComm : (E_compl → ZMod 2) →
      (∀ j : ↥(Finset.univ \ C), Fin (S.numMsgs j.1) → ZMod 2) :=
    fun u j ↦ S.partyMsg j.1 (extZero u)
  have hinj : Function.Injective outsideComm := fun u₁ u₂ heq ↦ by
    have hcomm_eq : S.comm (extZero u₁) = S.comm (extZero u₂) := by
      ext j row; change S.partyMsg j (extZero u₁) row = S.partyMsg j (extZero u₂) row
      by_cases hjC : j ∈ C
      · rw [hmsg_zero u₁ hjC, hmsg_zero u₂ hjC]
      · exact congrFun (congrFun heq ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩⟩) row
    have hobs_eq : hypergraphBlockPartyObs E verts 1 i (extZero u₁) =
        hypergraphBlockPartyObs E verts 1 i (extZero u₂) := by rw [hobs_zero u₁, hobs_zero u₂]
    have hext_eq : extZero u₁ = extZero u₂ :=
      (S.achievesPerfectOmniscience_iff_injective.mp hOmni i) (Prod.ext hobs_eq hcomm_eq)
    ext ⟨e, he⟩
    have hval := congrFun hext_eq ⟨(e, 0), Finset.mem_product.mpr
      ⟨(Finset.mem_sdiff.mp he).1, Finset.mem_univ 0⟩⟩
    simpa [extZero, he] using hval
  have hcard_le := Fintype.card_le_of_injective outsideComm hinj
  have hcard_lhs : Fintype.card (E_compl → ZMod 2) = 2 ^ E_compl.card := by simp [ZMod.card]
  have hcard_rhs : Fintype.card (∀ j : ↥(Finset.univ \ C), Fin (S.numMsgs j.1) → ZMod 2) =
      2 ^ (∑ j ∈ Finset.univ \ C, S.numMsgs j) := by
    simp [Fintype.card_pi, ZMod.card, Finset.prod_pow_eq_pow_sum, Finset.sum_attach]
  rw [hcard_lhs, hcard_rhs] at hcard_le
  have hexp_le : E_compl.card ≤ ∑ j ∈ Finset.univ \ C, S.numMsgs j :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le
  rwa [Finset.card_sdiff_of_subset (incidentEdges_subset E verts C)] at hexp_le

/-- **Single-block linear perfect-omniscience partition upper bound**. -/
theorem linearOmniscience_rate_le_hypergraphPartitionInfo [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M}
    (S : LinearCommScheme E verts 1) (hOmni : S.AchievesPerfectOmniscience)
    (P : Finpartition (Finset.univ : Finset M)) (hP : 1 < P.parts.card) :
    (E.card : ℝ) - (S.totalBits : ℝ) ≤ hypergraphPartitionInfo E verts P := by
  have hpart : ∀ C ∈ P.parts,
      (E.card : ℝ) - ((incidentEdges E verts C).card : ℝ) ≤
        (S.totalBits : ℝ) - ∑ j ∈ C, (S.numMsgs j : ℝ) := fun C hC ↦ by
    have hnat := card_sdiff_incidentEdges_le_sum_numMsgs S hOmni (P.nonempty_of_mem_parts hC)
    have hsub : (incidentEdges E verts C).card ≤ E.card :=
      Finset.card_le_card (incidentEdges_subset E verts C)
    have hsum_split :
        (∑ j ∈ Finset.univ \ C, S.numMsgs j) + ∑ j ∈ C, S.numMsgs j = S.totalBits := by
      rw [Finset.sum_sdiff (Finset.subset_univ C), LinearCommScheme.totalBits_def]
    have hreal : ((E.card - (incidentEdges E verts C).card : ℕ) : ℝ) ≤
        ((∑ j ∈ Finset.univ \ C, S.numMsgs j : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hsub] at hreal
    have hsplit_real : ((∑ j ∈ Finset.univ \ C, S.numMsgs j : ℕ) : ℝ) +
        (∑ j ∈ C, (S.numMsgs j : ℝ)) = (S.totalBits : ℝ) := by exact_mod_cast hsum_split
    linarith
  have hsum_le := Finset.sum_le_sum hpart
  have hlhs : ∑ C ∈ P.parts, ((E.card : ℝ) - ((incidentEdges E verts C).card : ℝ)) =
      (P.parts.card : ℝ) * (E.card : ℝ) - ∑ C ∈ P.parts, ((incidentEdges E verts C).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hbiUnion : ∑ C ∈ P.parts, ∑ j ∈ C, (S.numMsgs j : ℝ) = (S.totalBits : ℝ) := by
    have hbi := (Finset.sum_biUnion (s := P.parts) (t := id) (f := fun j ↦ (S.numMsgs j : ℝ))
      P.supIndep.pairwiseDisjoint).symm
    have huniv : P.parts.biUnion id = Finset.univ := by
      rw [← Finset.sup_eq_biUnion, P.sup_parts]
    change ∑ x ∈ P.parts, ∑ i ∈ id x, (S.numMsgs i : ℝ) = _
    rw [hbi, huniv, LinearCommScheme.totalBits_def, Nat.cast_sum]
  have hrhs : ∑ C ∈ P.parts, ((S.totalBits : ℝ) - ∑ j ∈ C, (S.numMsgs j : ℝ)) =
      ((P.parts.card : ℝ) - 1) * (S.totalBits : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hbiUnion]; ring
  rw [hlhs, hrhs] at hsum_le
  have hcard_pos : (0 : ℝ) < (P.parts.card : ℝ) - 1 := by
    have : (1 : ℝ) < (P.parts.card : ℝ) := by exact_mod_cast hP
    linarith
  rw [hypergraphPartitionInfo_def, one_div_mul_eq_div, le_div_iff₀ hcard_pos]; linarith

/-- Sum of sub-hypergraph partition infos across a packing is at most $n \cdot I_{\mathcal{P}}$. -/
theorem sum_hypergraphPartitionInfo_le_mul [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} (hne : ∀ e ∈ E, (verts e).Nonempty)
    {n s : ℕ} {E_sub : Fin s → Finset (α × Fin n)}
    (hsub : ∀ l : Fin s, E_sub l ⊆ fictitiousCopies E n)
    (hdisj : Pairwise fun l₁ l₂ : Fin s ↦ Disjoint (E_sub l₁) (E_sub l₂))
    (P : Finpartition (Finset.univ : Finset M)) (hP : 1 < P.parts.card) :
    ∑ l : Fin s, hypergraphPartitionInfo (E_sub l) (fun ej ↦ verts ej.1) P ≤
      (n : ℝ) * hypergraphPartitionInfo E verts P := by
  classical
  let f : α → ℝ := fun e ↦
    (∑ C ∈ P.parts, if (verts e ∩ C).Nonempty then (1 : ℝ) else 0) - 1
  have hf_nonneg : ∀ e ∈ E, 0 ≤ f e := fun e he ↦ by
    obtain ⟨v, hv⟩ := hne e he
    obtain ⟨C₀, hC₀, hvC₀⟩ := P.exists_mem (Finset.mem_univ v)
    have hne₀ : (verts e ∩ C₀).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv, hvC₀⟩⟩
    have hle := Finset.single_le_sum
      (f := fun C ↦ if (verts e ∩ C).Nonempty then (1 : ℝ) else 0)
      (fun C _ ↦ by positivity) hC₀
    simp only [hne₀, ↓reduceIte] at hle; dsimp [f]; linarith
  have hnum_sub : ∀ l : Fin s,
      (∑ C ∈ P.parts, ((incidentEdges (E_sub l) (fun ej ↦ verts ej.1) C).card : ℝ)) -
        ((E_sub l).card : ℝ) = ∑ ej ∈ E_sub l, f ej.1 := fun l ↦ by
    have hC : ∀ C ∈ P.parts, ((incidentEdges (E_sub l) (fun ej ↦ verts ej.1) C).card : ℝ) =
        ∑ ej ∈ E_sub l, if (verts ej.1 ∩ C).Nonempty then (1 : ℝ) else 0 := fun C _ ↦ by
      rw [incidentEdges_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
    rw [Finset.sum_congr rfl hC, Finset.sum_comm]
    dsimp [f]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnum_E :
      (∑ C ∈ P.parts, ((incidentEdges E verts C).card : ℝ)) - (E.card : ℝ) = ∑ e ∈ E, f e := by
    have hC : ∀ C ∈ P.parts, ((incidentEdges E verts C).card : ℝ) =
        ∑ e ∈ E, if (verts e ∩ C).Nonempty then (1 : ℝ) else 0 := fun C _ ↦ by
      rw [incidentEdges_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
    rw [Finset.sum_congr rfl hC, Finset.sum_comm]
    dsimp [f]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_sub : ∑ l : Fin s, ∑ ej ∈ E_sub l, f ej.1 ≤ (n : ℝ) * ∑ e ∈ E, f e := by
    have hdisj_set : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint E_sub :=
      fun l₁ _ l₂ _ hne ↦ hdisj hne
    rw [← Finset.sum_biUnion hdisj_set]
    have hbi_sub : Finset.univ.biUnion E_sub ⊆ fictitiousCopies E n :=
      Finset.biUnion_subset.mpr fun l _ ↦ hsub l
    refine (Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun ej hej _ ↦
      hf_nonneg ej.1 (mem_fictitiousCopies.mp hej)).trans_eq ?_
    rw [fictitiousCopies_def, Finset.sum_product_right]; simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (P.parts.card : ℝ) - 1 := by
    have : (1 : ℝ) < (P.parts.card : ℝ) := by exact_mod_cast hP
    linarith
  simp only [hypergraphPartitionInfo_def]
  rw [← Finset.mul_sum, ← mul_left_comm (1 / ((P.parts.card : ℝ) - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [hnum_sub, hnum_E]; exact hsum_sub

/-- **Packed linear perfect-omniscience partition upper bound**. -/
theorem packed_linearOmniscience_rate_le_hypergraphPartitionInfo [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} (hne : ∀ e ∈ E, (verts e).Nonempty)
    {n s : ℕ} (hn : 0 < n) {E_sub : Fin s → Finset (α × Fin n)}
    (hsub : ∀ l : Fin s, E_sub l ⊆ fictitiousCopies E n)
    (hdisj : Pairwise fun l₁ l₂ : Fin s ↦ Disjoint (E_sub l₁) (E_sub l₂))
    (S : ∀ l : Fin s, LinearCommScheme (E_sub l) (fun ej ↦ verts ej.1) 1)
    (hOmni : ∀ l : Fin s, (S l).AchievesPerfectOmniscience)
    (P : Finpartition (Finset.univ : Finset M)) (hP : 1 < P.parts.card) :
    (∑ l : Fin s, (((E_sub l).card : ℝ) - ((S l).totalBits : ℝ))) / (n : ℝ) ≤
      hypergraphPartitionInfo E verts P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos, mul_comm]
  refine (Finset.sum_le_sum fun l _ ↦
    linearOmniscience_rate_le_hypergraphPartitionInfo (S l) (hOmni l) P hP).trans ?_
  exact sum_hypergraphPartitionInfo_le_mul hne hsub hdisj P hP

/-- **Packed linear perfect-omniscience capacity upper bound**. -/
theorem packed_linearOmniscience_rate_le_hypergraphSKCapacity [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} (hM : 2 ≤ Fintype.card M)
    (hne : ∀ e ∈ E, (verts e).Nonempty) {n s : ℕ} (hn : 0 < n)
    {E_sub : Fin s → Finset (α × Fin n)}
    (hsub : ∀ l : Fin s, E_sub l ⊆ fictitiousCopies E n)
    (hdisj : Pairwise fun l₁ l₂ : Fin s ↦ Disjoint (E_sub l₁) (E_sub l₂))
    (S : ∀ l : Fin s, LinearCommScheme (E_sub l) (fun ej ↦ verts ej.1) 1)
    (hOmni : ∀ l : Fin s, (S l).AchievesPerfectOmniscience) :
    (∑ l : Fin s, (((E_sub l).card : ℝ) - ((S l).totalBits : ℝ))) / (n : ℝ) ≤
      hypergraphSKCapacity E verts :=
  le_hypergraphSKCapacity E verts hM fun P hP ↦
    packed_linearOmniscience_rate_le_hypergraphPartitionInfo hne hn hsub hdisj S hOmni P hP

/-- **Type-$\mathcal{S}$ and capacity-optimality criterion for packed linear schemes**. -/
theorem isTypeSHypergraph_of_packed_linearOmniscience_rate [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} (hM : 2 ≤ Fintype.card M)
    (hne : ∀ e ∈ E, (verts e).Nonempty) {n s : ℕ} (hn : 0 < n)
    {E_sub : Fin s → Finset (α × Fin n)}
    (hsub : ∀ l : Fin s, E_sub l ⊆ fictitiousCopies E n)
    (hdisj : Pairwise fun l₁ l₂ : Fin s ↦ Disjoint (E_sub l₁) (E_sub l₂))
    (S : ∀ l : Fin s, LinearCommScheme (E_sub l) (fun ej ↦ verts ej.1) 1)
    (hOmni : ∀ l : Fin s, (S l).AchievesPerfectOmniscience)
    (hrate : hypergraphSingletonInfo E verts ≤
      (∑ l : Fin s, (((E_sub l).card : ℝ) - ((S l).totalBits : ℝ))) / (n : ℝ)) :
    IsTypeSHypergraph E verts ∧
      hypergraphSKCapacity E verts = hypergraphSingletonInfo E verts ∧
      (∑ l : Fin s, (((E_sub l).card : ℝ) - ((S l).totalBits : ℝ))) / (n : ℝ) =
        hypergraphSKCapacity E verts := by
  have htypeS : IsTypeSHypergraph E verts := fun P hP ↦
    hrate.trans
      (packed_linearOmniscience_rate_le_hypergraphPartitionInfo hne hn hsub hdisj S hOmni P hP)
  have hcap := hypergraphSKCapacity_eq_singletonInfo E verts hM htypeS
  have hle := packed_linearOmniscience_rate_le_hypergraphSKCapacity hM hne hn hsub hdisj S hOmni
  exact ⟨htypeS, hcap, le_antisymm hle (hcap.symm ▸ hrate)⟩

/-- **Single-block Type-$\mathcal{S}$ and capacity-optimality criterion**. -/
theorem isTypeSHypergraph_of_linearOmniscience_rate [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} (hM : 2 ≤ Fintype.card M)
    (S : LinearCommScheme E verts 1) (hOmni : S.AchievesPerfectOmniscience)
    (hrate : hypergraphSingletonInfo E verts ≤ (E.card : ℝ) - (S.totalBits : ℝ)) :
    IsTypeSHypergraph E verts ∧
      hypergraphSKCapacity E verts = hypergraphSingletonInfo E verts ∧
      (E.card : ℝ) - (S.totalBits : ℝ) = hypergraphSKCapacity E verts := by
  have htypeS : IsTypeSHypergraph E verts := fun P hP ↦
    hrate.trans (linearOmniscience_rate_le_hypergraphPartitionInfo S hOmni P hP)
  have hcap := hypergraphSKCapacity_eq_singletonInfo E verts hM htypeS
  have hle : (E.card : ℝ) - (S.totalBits : ℝ) ≤ hypergraphSKCapacity E verts :=
    le_hypergraphSKCapacity E verts hM fun P hP ↦
      linearOmniscience_rate_le_hypergraphPartitionInfo S hOmni P hP
  exact ⟨htypeS, hcap, le_antisymm hle (hcap.symm ▸ hrate)⟩

/-! ### Soundness for Separated Hypergraphs -/

private lemma isInteractiveTranscript_bipartition_rect {M Ω : Type*} {Obs : M → Type*}
    {partyObs : (i : M) → Ω → Obs i} {F₀ : Type*} {comm₀ : Ω → F₀}
    (htr : IsInteractiveTranscript partyObs comm₀) (A : Finset M) {x y z : Ω}
    (hA : ∀ i ∈ A, partyObs i z = partyObs i x)
    (hAc : ∀ i ∉ A, partyObs i z = partyObs i y)
    (hcomm : comm₀ x = comm₀ y) : comm₀ z = comm₀ x := by
  induction htr with
  | nil => rfl
  | @round Fprev Msg commPrev _ sender send ih =>
      have hprev_eq : commPrev x = commPrev y := (Prod.ext_iff.mp hcomm).1
      have hsend_eq : send (partyObs sender x) (commPrev x) =
          send (partyObs sender y) (commPrev y) := (Prod.ext_iff.mp hcomm).2
      have hz_prev : commPrev z = commPrev x := ih hprev_eq
      refine Prod.ext hz_prev ?_
      dsimp only
      by_cases hs : sender ∈ A
      · rw [hA sender hs, hz_prev]
      · have hy_prev : commPrev z = commPrev y := hz_prev.trans hprev_eq
        rw [hAc sender hs, hy_prev, hsend_eq]

/-- **Bipartition soundness for `HypergraphSKProtocol`**:
If `A : Finset M` separates `E` (every hyperedge lies wholly inside `A` or is disjoint from `A`),
with `i₁ ∈ A` and `i₂ ∉ A`, then any perfect interactive secret key protocol on `(E, verts)`
necessarily has `k = 0` and `prot.keyRate = 0`. -/
theorem not_exists_pos_perfect_hypergraph_sk_of_bipartition [DecidableEq α] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {n : ℕ} {F : Type*} [Fintype F] {k : ℕ}
    (A : Finset M) (hsep : ∀ e ∈ E, verts e ⊆ A ∨ Disjoint (verts e) A)
    {i₁ i₂ : M} (hi₁ : i₁ ∈ A) (hi₂ : i₂ ∉ A)
    (prot : HypergraphSKProtocol E verts n F k) (hperf : prot.IsPerfect) :
    k = 0 ∧ prot.keyRate = 0 := by
  classical
  rcases (isInteractiveComm_def _ _).mp prot.interactive with ⟨F₀, comm₀, e, htr, hcomm⟩
  have hfiber : ∀ ξ₁ ξ₂ : fictitiousCopies E n → ZMod 2,
      prot.comm ξ₁ = prot.comm ξ₂ → prot.secretKey ξ₁ = prot.secretKey ξ₂ := by
    intro ξ₁ ξ₂ hξ
    let ζ : fictitiousCopies E n → ZMod 2 := fun ej ↦
      if verts ej.1.1 ⊆ A then ξ₁ ej else ξ₂ ej
    have hobsA : ∀ i ∈ A, hypergraphBlockPartyObs E verts n i ζ =
        hypergraphBlockPartyObs E verts n i ξ₁ := fun i hiA ↦ by
      ext t ⟨ed, hed⟩
      rcases mem_vertexIncidentEdges.mp hed with ⟨hedE, hid⟩
      have hsubA : verts ed ⊆ A := by
        rcases hsep ed hedE with hsub | hdisj
        · exact hsub
        · exact False.elim (Finset.disjoint_left.mp hdisj hid hiA)
      simp [hypergraphBlockPartyObs_apply, ζ, hsubA]
    have hobsAc : ∀ i ∉ A, hypergraphBlockPartyObs E verts n i ζ =
        hypergraphBlockPartyObs E verts n i ξ₂ := fun i hiAc ↦ by
      ext t ⟨ed, hed⟩
      rcases mem_vertexIncidentEdges.mp hed with ⟨_, hid⟩
      have hnotSub : ¬ verts ed ⊆ A := fun hsub ↦ hiAc (hsub hid)
      simp [hypergraphBlockPartyObs_apply, ζ, hnotSub]
    have hcomm₀ : comm₀ ξ₁ = comm₀ ξ₂ := e.injective (by simpa [hcomm] using hξ)
    have hζ₀ : comm₀ ζ = comm₀ ξ₁ :=
      isInteractiveTranscript_bipartition_rect htr A hobsA hobsAc hcomm₀
    have hcz₁ : prot.comm ζ = prot.comm ξ₁ := by simp [hcomm, hζ₀]
    have hcz₂ : prot.comm ζ = prot.comm ξ₂ := hcz₁.trans hξ
    have hξ₁_ζ : prot.secretKey ξ₁ = prot.secretKey ζ := by
      rw [← hperf.2.1 ξ₁ i₁, ← hperf.2.1 ζ i₁, hobsA i₁ hi₁, hcz₁]
    have hζ_ξ₂ : prot.secretKey ζ = prot.secretKey ξ₂ := by
      rw [← hperf.2.1 ζ i₂, ← hperf.2.1 ξ₂ i₂, hobsAc i₂ hi₂, hcz₂]
    exact hξ₁_ζ.trans hζ_ξ₂
  have hpair_ent :
      rvEntropyBits (hypergraphBlockPMF E n) (fun ξ ↦ (prot.secretKey ξ, prot.comm ξ)) =
        rvEntropyBits (hypergraphBlockPMF E n) prot.comm :=
    rvEntropyBits_pair_eq_snd_of_fiber_const (hypergraphBlockPMF E n) prot.secretKey prot.comm
      fun ξ₁ ξ₂ _ _ hξ ↦ hfiber ξ₁ ξ₂ hξ
  have hsec_zero : rvEntropyBits (hypergraphBlockPMF E n) prot.secretKey = 0 := by
    have hmi := hperf.2.2.1
    rw [rvMutualInfoBits_def, hpair_ent] at hmi
    linarith
  have hk_real : (k : ℝ) = 0 := hperf.2.2.2.symm.trans hsec_zero
  have hk0 : k = 0 := by exact_mod_cast hk_real
  refine ⟨hk0, ?_⟩
  rw [HypergraphSKProtocol.keyRate_def, hk0, Nat.cast_zero, zero_div]

/-- Soundness witness on the disconnected 2-uniform hypergraph `{{0, 1}, {2, 3}}` on `Fin 4`:
every perfect interactive secret key protocol necessarily has `k = 0` and `prot.keyRate = 0`. -/
theorem not_exists_pos_perfect_hypergraph_sk_disconnected_two {n : ℕ} {F : Type*} [Fintype F]
    {k : ℕ}
    (prot : HypergraphSKProtocol ({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset (Finset (Fin 4)))
      id n F k)
    (hperf : prot.IsPerfect) :
    k = 0 ∧ prot.keyRate = 0 :=
  not_exists_pos_perfect_hypergraph_sk_of_bipartition ({0, 1} : Finset (Fin 4))
    (by decide) (i₁ := 0) (i₂ := 2) (by decide) (by decide) prot hperf

/-- Soundness witness on the disconnected 3-uniform hypergraph `{{0, 1, 2}, {3, 4, 5}}` on `Fin 6`:
every perfect interactive secret key protocol necessarily has `k = 0` and `prot.keyRate = 0`. -/
theorem not_exists_pos_perfect_hypergraph_sk_disconnected_three {n : ℕ} {F : Type*} [Fintype F]
    {k : ℕ}
    (prot : HypergraphSKProtocol
      ({({0, 1, 2} : Finset (Fin 6)), {3, 4, 5}} : Finset (Finset (Fin 6))) id n F k)
    (hperf : prot.IsPerfect) :
    k = 0 ∧ prot.keyRate = 0 :=
  not_exists_pos_perfect_hypergraph_sk_of_bipartition ({0, 1, 2} : Finset (Fin 6))
    (by decide) (i₁ := 0) (i₂ := 3) (by decide) (by decide) prot hperf

end LinearOmniscienceAndPacking

end Papers.arxiv_2601_10697

end
