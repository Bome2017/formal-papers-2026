module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, Kinkar
   Chandra Das, "Energy of signed graphs and the vertex cover number", arXiv:2610.24146,
   https://arxiv.org/abs/2610.24146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.Simple
public import PaperLib.Combinatorics.SignedGraph.Spectrum
public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

import PaperLib.Combinatorics.SpectralGraph.SignedSpectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Preliminaries for Signed Graph Energy and Vertex Cover Number

This module sets up the core definitions and preliminary lemmas from Sections 1 and 3 of
Samanta, Deepshikha, and Das (`arXiv:2610.24146`): signed graph energy `signedEnergy`,
Gallai's identity `τ(G) + α(G) = |V|` and its deletion/component formulas, balance and
antibalance for `SimpleGraph.SignedGraph`, matrix facts `(F1)`–`(F4)`, the variational energy
upper bound (`lem-var`), and spectral-part identities (`lem-parts`).

## Main declarations

- `signedEnergy`, `signedEnergy_eq_hermitianEnergy`, `signedEnergy_eq_sum_connectedComponent`
- `vertexCoverNum_toNat_add_indepNum`, `vertexCoverNum_toNat_eq_sum_connectedComponent`
- `IsBalanced`, `IsAntibalanced`, `isBalanced_iff_isSwitchingEquiv_toAllPos`
- `energy_le_trace_add_trace` (`lem-var`)
- `exists_gram_of_posSemidef`, `posSemidef_of_gram` (`(F3)`), `inner_eq_sq_iff_eq`,
  `abs_inner_eq_sq_iff` (`(F4)`)
- `adjPosPart`, `adjNegPart`, `adjAbs`, `adjMatrix_parts_identities`,
  `adjPosPart_eq_half_abs_add`, `adjAbs_sq_diag`, `sum_sq_adjAbs_eq_degree`,
  `adjSwitchBy_parts` (`lem-parts`)
-/

public section

namespace Papers.arxiv_2610_24146

open SimpleGraph Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### 1. Gallai's Identity, Deletion Bounds, and Connected Components -/

section VertexCoverAndGallai

variable {V W : Type*}

/-- Gallai's identity: `G.vertexCoverNum.toNat + G.indepNum = Fintype.card V`. -/
theorem vertexCoverNum_toNat_add_indepNum [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat + G.indepNum = Fintype.card V := by
  have h := G.indepNum_add_vertexCoverNum
  omega

/-- Complement-cover cardinality formula `τ(G) = |V| - α(G)`. -/
theorem vertexCoverNum_toNat_eq_card_sub_indepNum [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat = Fintype.card V - G.indepNum := by
  have h := G.indepNum_add_vertexCoverNum
  omega

/-- Deleting an isolated vertex decreases `α(G)` by `1`. -/
theorem indepNum_deleteVertex_add_one_of_isIsolated [Finite V] (G : SimpleGraph V)
    {v : V} (hv : ∀ u : V, ¬ G.Adj v u) :
    G.indepNum = (G.induce {w : V | w ≠ v}).indepNum + 1 := by
  classical
  let _ := Fintype.ofFinite V
  set H := G.induce {w : V | w ≠ v}
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    let T : Finset {w : V // w ≠ v} := Finset.univ.filter fun w ↦ w.1 ∈ S
    have hT : H.IsIndepSet (T : Set {w : V // w ≠ v}) := by
      intro x hx y hy hxy hAdj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T] at hx hy
      exact hS.isIndepSet hx hy (Subtype.coe_ne_coe.mpr hxy) hAdj
    have hTle : T.card ≤ H.indepNum := hT.card_le_indepNum
    have hTeq : T.map ⟨Subtype.val, Subtype.val_injective⟩ = S.erase v := by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, T, Finset.mem_erase]
      exact ⟨fun ⟨w', hw', hw'S, heq⟩ ↦ heq ▸ ⟨hw', hw'S⟩,
        fun ⟨hwne, hwS⟩ ↦ ⟨w, hwne, hwS, rfl⟩⟩
    have hSle : S.card ≤ T.card + 1 := by
      rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := T), hTeq]
      by_cases hvS : v ∈ S
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
        rw [Finset.card_erase_of_mem hvS]
        omega
      · rw [Finset.erase_eq_of_notMem hvS]
        omega
    have hScard : S.card = G.indepNum := hS.card_eq
    omega
  · obtain ⟨T, hT⟩ := H.exists_isNIndepSet_indepNum
    let S : Finset V := insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hS : G.IsIndepSet (S : Set V) := by
      intro x hx y hy hxy hAdj
      simp only [S, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
        Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Subtype.exists] at hx hy
      rcases hx with rfl | ⟨x', hx'ne, hx'mem, rfl⟩
      · exact hv y hAdj
      · rcases hy with rfl | ⟨y', hy'ne, hy'mem, rfl⟩
        · exact hv x' hAdj.symm
        · have hne : (⟨x', hx'ne⟩ : {w : V // w ≠ v}) ≠ ⟨y', hy'ne⟩ := fun heq ↦
            hxy (congrArg Subtype.val heq)
          exact hT.isIndepSet hx'mem hy'mem hne hAdj
    have hv_not : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      rintro ⟨w, hw, _, rfl⟩
      exact hw rfl
    have hcard : S.card = H.indepNum + 1 := by
      simp [S, hT.card_eq]
    rw [← hcard]
    exact hS.card_le_indepNum

/-- Deleting an isolated vertex leaves `τ(G)` unchanged. -/
theorem vertexCoverNum_toNat_deleteVertex_eq_of_isIsolated [Finite V] (G : SimpleGraph V)
    {v : V} (hv : ∀ u : V, ¬ G.Adj v u) :
    (G.induce {w : V | w ≠ v}).vertexCoverNum.toNat = G.vertexCoverNum.toNat := by
  classical
  let _ := Fintype.ofFinite V
  have hne : Nonempty V := ⟨v⟩
  have h1 := G.indepNum_add_vertexCoverNum
  have h2 := (G.induce {w : V | w ≠ v}).indepNum_add_vertexCoverNum
  have h3 := indepNum_deleteVertex_add_one_of_isIsolated G hv
  have hcard : Fintype.card ({w : V | w ≠ v} : Set V) + 1 = Fintype.card V := by
    have h_eq : Fintype.card ({w : V | w ≠ v} : Set V) = (Finset.univ.erase v).card := by
      trans Fintype.card {w : V // w ≠ v}
      · exact Fintype.card_congr (Equiv.refl _)
      rw [Fintype.card_subtype]
      congr 1
      ext w
      simp [Finset.mem_erase]
    rw [h_eq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr hne)]
  omega

/-- Adding `v` to any independent set of `G - N[v]` yields an independent set of `G`, so
`α(G - N[v]) + 1 ≤ α(G)`. -/
theorem indepNum_induce_sdiff_closedNeighbor_add_one_le [Finite V] (G : SimpleGraph V) (v : V) :
    (G.induce {u : V | u ∉ G.neighborSet v ∧ u ≠ v}).indepNum + 1 ≤ G.indepNum := by
  classical
  let _ := Fintype.ofFinite V
  set Sset : Set V := {u : V | u ∉ G.neighborSet v ∧ u ≠ v}
  set H := G.induce Sset
  obtain ⟨T, hT⟩ := H.exists_isNIndepSet_indepNum
  let S : Finset V := insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hS : G.IsIndepSet (S : Set V) := by
    intro x hx y hy hxy hAdj
    simp only [S, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Subtype.exists] at hx hy
    rcases hx with rfl | ⟨x', hx'mem, hx'T, rfl⟩
    · rcases hy with rfl | ⟨y', hy'mem, _, rfl⟩
      · exact hxy rfl
      · exact hy'mem.1 hAdj
    · rcases hy with rfl | ⟨y', hy'mem, hy'T, rfl⟩
      · exact hx'mem.1 hAdj.symm
      · have hne : (⟨x', hx'mem⟩ : Sset) ≠ ⟨y', hy'mem⟩ := fun heq ↦
          hxy (congrArg Subtype.val heq)
        exact hT.isIndepSet hx'T hy'T hne hAdj
  have hv_not : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    rintro ⟨w, hw, _, rfl⟩
    exact hw.2 rfl
  have hcard : S.card = H.indepNum + 1 := by
    simp [S, hv_not, hT.card_eq]
  rw [← hcard]
  exact hS.card_le_indepNum

/-- Vertex cover bound on `G - N[v]`: `τ(G) - d_v ≤ τ(G - N[v])` in `ℝ`. -/
theorem vertexCoverNum_toNat_sub_degree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.vertexCoverNum.toNat : ℝ) - (G.degree v : ℝ) ≤
      ((G.induce {u : V | u ∉ G.neighborSet v ∧ u ≠ v}).vertexCoverNum.toNat : ℝ) := by
  classical
  set Sset : Set V := {u : V | u ∉ G.neighborSet v ∧ u ≠ v}
  have hα := indepNum_induce_sdiff_closedNeighbor_add_one_le G v
  change (G.induce Sset).indepNum + 1 ≤ G.indepNum at hα
  have hG := G.indepNum_add_vertexCoverNum
  have hH := (G.induce Sset).indepNum_add_vertexCoverNum
  have hcov : ((Finset.univ : Finset V) \ insert v (G.neighborFinset v)).card +
      (insert v (G.neighborFinset v)).card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hsub : Fintype.card Sset =
      ((Finset.univ : Finset V) \ insert v (G.neighborFinset v)).card := by
    trans Fintype.card {u : V // u ∈ Sset}
    · exact Fintype.card_congr (Equiv.refl _)
    rw [Fintype.card_subtype]
    congr 1
    ext u
    simp [Sset, not_or, and_comm]
  have hins : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree v]
  have hcard : Fintype.card Sset + (G.degree v + 1) = Fintype.card V := by
    omega
  have hineq : (G.vertexCoverNum.toNat : ℤ) - (G.degree v : ℤ) ≤
      ((G.induce Sset).vertexCoverNum.toNat : ℤ) := by
    omega
  exact_mod_cast hineq

/-- Independence number is additive under disjoint graph union `G ⊕g H`. -/
theorem indepNum_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepNum = G.indepNum + H.indepNum := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (G ⊕g H).exists_isNIndepSet_indepNum
    let S₁ : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
    let S₂ : Finset W := S.preimage Sum.inr Sum.inr_injective.injOn
    have hS₁ : G.IsIndepSet (S₁ : Set V) := fun a ha b hb hab hAdj ↦ by
      simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, S₁] at ha hb
      exact hS.isIndepSet ha hb (by simp [hab]) (SimpleGraph.sum_adj_inl.mpr hAdj)
    have hS₂ : H.IsIndepSet (S₂ : Set W) := fun a ha b hb hab hAdj ↦ by
      simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, S₂] at ha hb
      exact hS.isIndepSet ha hb (by simp [hab]) (SimpleGraph.sum_adj_inr.mpr hAdj)
    have hcard : S.card = S₁.card + S₂.card := by
      have h_eq : S = (S₁.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        ext x
        cases x <;> simp [S₁, S₂]
      have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
          (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        rintro x hx hy
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨a, _, rfl⟩
        rcases hy with ⟨b, _, hab⟩
        cases hab
      rw [h_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rw [← hS.card_eq, hcard]
    exact Nat.add_le_add hS₁.card_le_indepNum hS₂.card_le_indepNum
  · obtain ⟨S₁, hS₁⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨S₂, hS₂⟩ := H.exists_isNIndepSet_indepNum
    let S : Finset (V ⊕ W) :=
      (S₁.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ (S₂.map ⟨Sum.inr, Sum.inr_injective⟩)
    have hS : (G ⊕g H).IsIndepSet (S : Set (V ⊕ W)) := by
      intro x hx y hy hxy hAdj
      simp only [S, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
        Set.mem_union, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · exact hS₁.isIndepSet ha hb (fun h ↦ hxy (congrArg Sum.inl h))
            (SimpleGraph.sum_adj_inl.mp hAdj)
        · exact SimpleGraph.not_adj_sum_inl_inr a b hAdj
      · rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · exact SimpleGraph.not_adj_sum_inl_inr b a hAdj.symm
        · exact hS₂.isIndepSet ha hb (fun h ↦ hxy (congrArg Sum.inr h))
            (SimpleGraph.sum_adj_inr.mp hAdj)
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro x hx hy
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨a, _, rfl⟩
      rcases hy with ⟨b, _, hab⟩
      cases hab
    have hcard : S.card = G.indepNum + H.indepNum := by
      simp [S, Finset.card_union_of_disjoint hdisj, hS₁.card_eq, hS₂.card_eq]
    rw [← hcard]
    exact hS.card_le_indepNum

/-- Vertex cover number is additive under disjoint graph union `G ⊕g H`. -/
theorem vertexCoverNum_toNat_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).vertexCoverNum.toNat = G.vertexCoverNum.toNat + H.vertexCoverNum.toNat := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have h := (G ⊕g H).indepNum_add_vertexCoverNum
  have hG := G.indepNum_add_vertexCoverNum
  have hH := H.indepNum_add_vertexCoverNum
  rw [indepNum_sum, Fintype.card_sum] at h
  omega

/-- Graph isomorphisms preserve `indepNum`. -/
theorem indepNum_eq_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum = H.indepNum := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    let T : Finset W := S.map e.toEquiv.toEmbedding
    have hT : H.IsIndepSet (T : Set W) := by
      intro x hx y hy hxy hAdj
      simp only [T, Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hS.isIndepSet ha hb (fun hab ↦ hxy (congrArg e hab)) (e.map_rel_iff.mp hAdj)
    have hcard : T.card = G.indepNum := by simpa [T] using hS.card_eq
    rw [← hcard]
    exact hT.card_le_indepNum
  · obtain ⟨T, hT⟩ := H.exists_isNIndepSet_indepNum
    let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hS : G.IsIndepSet (S : Set V) := by
      intro x hx y hy hxy hAdj
      simp only [S, Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hT.isIndepSet ha hb (fun hab ↦ hxy (congrArg e.symm hab))
        (e.symm.map_rel_iff.mp hAdj)
    have hcard : S.card = H.indepNum := by simpa [S] using hT.card_eq
    rw [← hcard]
    exact hS.card_le_indepNum

/-- Graph isomorphisms preserve `vertexCoverNum.toNat`. -/
theorem vertexCoverNum_toNat_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.vertexCoverNum.toNat = H.vertexCoverNum.toNat :=
  congrArg ENat.toNat (vertexCoverNum_congr e)

/-- `indepNum` equals the sum of `indepNum` over all connected components. -/
theorem indepNum_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V) :
    G.indepNum = ∑ c : G.ConnectedComponent, c.toSimpleGraph.indepNum := by
  let P (s : Finset G.ConnectedComponent) : ℕ :=
    (G.induce {v : V | G.connectedComponentMk v ∈ s}).indepNum
  have hP : ∀ s : Finset G.ConnectedComponent,
      P s = ∑ c ∈ s, c.toSimpleGraph.indepNum := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [P, Finset.sum_empty]
      let E₀ := {v : V // v ∈ ({v : V | G.connectedComponentMk v ∈ (∅ : Finset _)} : Set V)}
      have hcard0 : Fintype.card E₀ = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, hv⟩ ↦ Finset.notMem_empty _ hv⟩
      have hcard :=
        (G.induce {v : V | G.connectedComponentMk v ∈ (∅ : Finset _)}).indepNum_add_vertexCoverNum
      change _ + _ = Fintype.card E₀ at hcard
      omega
    | @insert c s hcs ih =>
      let A : Set V := {v : V | G.connectedComponentMk v ∈ s}
      let B : Set V := c.supp
      have hU : {v : V | G.connectedComponentMk v ∈ insert c s} = A ∪ B := by
        ext v
        simp [A, B, ConnectedComponent.mem_supp_iff, or_comm]
      have hdisj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro v hvA hvB
        rw [Set.mem_ofPred_eq] at hvA
        rw [ConnectedComponent.mem_supp_iff] at hvB
        rw [hvB] at hvA
        exact hcs hvA
      let eV : ({v : V // v ∈ {v : V | G.connectedComponentMk v ∈ insert c s}}) ≃
          ({v : V // v ∈ A} ⊕ {v : V // v ∈ B}) :=
        { toFun := fun v ↦
            if h : v.1 ∈ A then Sum.inl ⟨v.1, h⟩
            else Sum.inr ⟨v.1, ((hU ▸ v.2 : v.1 ∈ A ∪ B)).resolve_left h⟩
          invFun := Sum.elim (fun v ↦ ⟨v.1, hU ▸ Or.inl v.2⟩)
            (fun v ↦ ⟨v.1, hU ▸ Or.inr v.2⟩)
          left_inv := fun v ↦ by
            by_cases h : v.1 ∈ A <;> simp [h]
          right_inv := fun v ↦ by
            cases v with
            | inl v => simp [v.2]
            | inr v =>
              have hn : v.1 ∉ A := Set.disjoint_right.mp hdisj v.2
              simp [hn] }
      have heIso : (G.induce {v : V | G.connectedComponentMk v ∈ insert c s}) ≃g
          ((G.induce A) ⊕g c.toSimpleGraph) :=
        { toEquiv := eV
          map_rel_iff' := by
            intro ⟨x, hx⟩ ⟨y, hy⟩
            simp only [eV, Equiv.coe_fn_mk, induce_adj]
            split_ifs with hxA hyA₁ hyA₂
            · simp
            · have hyB : y ∈ B := (hU ▸ hy).resolve_left hyA₁
              refine ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h), fun hAdj ↦ ?_⟩
              have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
              rw [ConnectedComponent.mem_supp_iff] at hyB
              rw [Set.mem_ofPred_eq, hcomp, hyB] at hxA
              exact False.elim (hcs hxA)
            · have hxB : x ∈ B := (hU ▸ hx).resolve_left hxA
              refine ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm),
                fun hAdj ↦ ?_⟩
              have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
              rw [ConnectedComponent.mem_supp_iff] at hxB
              rw [Set.mem_ofPred_eq, ← hcomp, hxB] at hyA₂
              exact False.elim (hcs hyA₂)
            · rfl }
      dsimp only [P] at ih ⊢
      rw [indepNum_eq_of_iso heIso, indepNum_sum, ih, Finset.sum_insert hcs, add_comm]
  let hfull : (G.induce {v : V | G.connectedComponentMk v ∈ (Finset.univ :
      Finset G.ConnectedComponent)}) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hP_univ := hP Finset.univ
  dsimp only [P] at hP_univ
  rwa [indepNum_eq_of_iso hfull] at hP_univ

/-- `vertexCoverNum.toNat` equals the sum of `vertexCoverNum.toNat` over connected components. -/
theorem vertexCoverNum_toNat_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat = ∑ c : G.ConnectedComponent, c.toSimpleGraph.vertexCoverNum.toNat := by
  classical
  have hα : G.indepNum = ∑ c : G.ConnectedComponent, c.toSimpleGraph.indepNum := by
    convert indepNum_eq_sum_connectedComponent G
  have hG := G.indepNum_add_vertexCoverNum
  have hc : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.indepNum + c.toSimpleGraph.vertexCoverNum.toNat = Fintype.card c :=
    fun c ↦ c.toSimpleGraph.indepNum_add_vertexCoverNum
  have hsum : (∑ c : G.ConnectedComponent, c.toSimpleGraph.indepNum) +
      (∑ c : G.ConnectedComponent, c.toSimpleGraph.vertexCoverNum.toNat) =
      ∑ c : G.ConnectedComponent, Fintype.card c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ hc c
  have hcard : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    simpa [Fintype.card_sigma] using
      (Fintype.card_congr G.verticesEquivSigmaConnectedComponent).symm
  have hres : G.vertexCoverNum.toNat =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.vertexCoverNum.toNat := by omega
  convert hres

/-- Any connected graph with `2 ≤ |V|` has an edge, so `1 ≤ τ(G)` and `1 ≤ α(G)`. -/
theorem one_le_vertexCoverNum_and_indepNum_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ G.vertexCoverNum.toNat ∧ 1 ≤ G.indepNum := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, huv⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  have hα : 1 ≤ G.indepNum := by
    have hs : G.IsIndepSet (({u} : Finset V) : Set V) := by simp
    simpa using hs.card_le_indepNum
  have hτ : 1 ≤ G.vertexCoverNum.toNat := by
    by_contra! h0
    have h0' : G.vertexCoverNum.toNat = 0 := by omega
    have hbot : G.vertexCoverNum = 0 := by
      have := ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite
      rw [h0', Nat.cast_zero] at this
      exact this.symm
    have hGb : G = ⊥ := vertexCoverNum_eq_zero.mp hbot
    rw [hGb] at huv
    exact huv
  exact ⟨hτ, hα⟩

end VertexCoverAndGallai

/-! ### 2. Signed Graph Energy and Component Decomposition -/

section SignedEnergyAndComponents

variable {V W : Type*}

/-- The **energy** `ℰ(Γ) = ∑ i, |λᵢ(A(Γ))|` of a finite signed simple graph `Γ`. -/
noncomputable def signedEnergy [Finite V] (S : SignedGraph V) : ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact S.isHermitian_adjMatrix_real.energy

theorem signedEnergy_eq_hermitianEnergy [Fintype V] [DecidableEq V] (S : SignedGraph V) :
    signedEnergy S = S.isHermitian_adjMatrix_real.energy := by
  unfold signedEnergy
  convert rfl

theorem signedEnergy_eq_sum_abs_roots_charpoly [Fintype V] (S : SignedGraph V) :
    signedEnergy S = (S.spectrumMultiset.map abs).sum := by
  classical
  rw [signedEnergy_eq_hermitianEnergy, Matrix.IsHermitian.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_def, ← S.charpoly_eq_charpoly, ← SignedGraph.spectrumMultiset_def]

theorem signedEnergy_nonneg [Finite V] (S : SignedGraph V) : 0 ≤ signedEnergy S := by
  let _ := Fintype.ofFinite V
  classical
  rw [signedEnergy_eq_hermitianEnergy]
  exact S.isHermitian_adjMatrix_real.energy_nonneg

@[simp]
theorem signedEnergy_neg [Finite V] (S : SignedGraph V) :
    signedEnergy (-S) = signedEnergy S := by
  let _ := Fintype.ofFinite V
  rw [signedEnergy_eq_sum_abs_roots_charpoly, signedEnergy_eq_sum_abs_roots_charpoly,
    SignedGraph.spectrumMultiset_neg, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun μ _ ↦ abs_neg μ

@[simp]
theorem signedEnergy_toAllPos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signedEnergy G.toAllPos = G.energy := by
  rw [signedEnergy_eq_hermitianEnergy, Matrix.IsHermitian.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_def, ← G.toAllPos.charpoly_eq_charpoly, SignedGraph.charpoly_toAllPos,
    G.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def]

@[simp]
theorem signedEnergy_toAllNeg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signedEnergy G.toAllNeg = G.energy := by
  rw [← SignedGraph.neg_toAllPos, signedEnergy_neg, signedEnergy_toAllPos]

theorem signedEnergy_eq_of_areCospectral [Fintype V] [Fintype W]
    {S₁ : SignedGraph V} {S₂ : SignedGraph W} (h : S₁.AreCospectral S₂) :
    signedEnergy S₁ = signedEnergy S₂ := by
  rw [signedEnergy_eq_sum_abs_roots_charpoly, signedEnergy_eq_sum_abs_roots_charpoly,
    (SignedGraph.areCospectral_def S₁ S₂).mp h]

@[simp]
theorem signedEnergy_switchBy [Finite V] (S : SignedGraph V) (η : V → ℤˣ) :
    signedEnergy (S.switchBy η) = signedEnergy S := by
  let _ := Fintype.ofFinite V
  exact (signedEnergy_eq_of_areCospectral (S.isSwitchingEquiv_of_switchBy η).areCospectral).symm

theorem signedEnergy_eq_of_isSwitchingEquiv [Finite V]
    {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) :
    signedEnergy S₁ = signedEnergy S₂ := by
  let _ := Fintype.ofFinite V
  exact signedEnergy_eq_of_areCospectral h.areCospectral

theorem signedEnergy_eq_of_isSignedIso [Finite V] [Finite W]
    {S₁ : SignedGraph V} {S₂ : SignedGraph W} (h : S₁.IsSignedIso S₂) :
    signedEnergy S₁ = signedEnergy S₂ := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  exact signedEnergy_eq_of_areCospectral h.areCospectral

theorem signedEnergy_eq_of_isSwitchingIso [Finite V] [Finite W]
    {S₁ : SignedGraph V} {S₂ : SignedGraph W} (h : S₁.IsSwitchingIso S₂) :
    signedEnergy S₁ = signedEnergy S₂ := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  exact signedEnergy_eq_of_areCospectral h.areCospectral

@[simp]
theorem signedEnergy_sum [Finite V] [Finite W] (S₁ : SignedGraph V) (S₂ : SignedGraph W) :
    signedEnergy (S₁.sum S₂) = signedEnergy S₁ + signedEnergy S₂ := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [signedEnergy_eq_sum_abs_roots_charpoly, signedEnergy_eq_sum_abs_roots_charpoly,
    signedEnergy_eq_sum_abs_roots_charpoly, SignedGraph.spectrumMultiset_sum,
    Multiset.map_add, Multiset.sum_add]

theorem signedEnergy_eq_zero_of_isEmpty [Finite V] [IsEmpty V] (S : SignedGraph V) :
    signedEnergy S = 0 := by
  classical
  let _ := Fintype.ofFinite V
  rw [signedEnergy_eq_hermitianEnergy, Matrix.IsHermitian.energy_def]
  simp

theorem signedEnergy_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (S : SignedGraph V) :
    signedEnergy S = 0 := by
  classical
  let _ := Fintype.ofFinite V
  have hAdj : S.adjMatrix ℝ = 0 := by
    ext u v
    rw [Subsingleton.elim u v, S.adjMatrix_apply_self, Matrix.zero_apply]
  have hspec : S.isHermitian_adjMatrix_real.eigenvalues = 0 :=
    S.isHermitian_adjMatrix_real.eigenvalues_eq_zero_iff.mpr hAdj
  rw [signedEnergy_eq_hermitianEnergy, Matrix.IsHermitian.energy_def, hspec]
  simp

/-- Deleting an isolated vertex preserves the energy of a signed graph. -/
theorem signedEnergy_deleteVertex_of_isIsolated [Finite V] (S : SignedGraph V) {v : V}
    (hv : ∀ u : V, ¬ S.ground.Adj v u) :
    signedEnergy (S.deleteVertex v) = signedEnergy S := by
  classical
  let K : SignedGraph Unit := (⊥ : SimpleGraph Unit).toAllPos
  have hK : signedEnergy K = 0 := signedEnergy_eq_zero_of_subsingleton K
  let e : {w : V // w ≠ v} ⊕ Unit ≃ V :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ v)
      invFun := fun w ↦ if h : w = v then Sum.inr () else Sum.inl ⟨w, h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl w => simp [w.2]
        | inr u => cases u; simp
      right_inv := fun w ↦ by
        by_cases h : w = v <;> simp [h] }
  let φ : SignedGraph.SignedIso ((S.deleteVertex v).sum K) S :=
    { toIso :=
        { toEquiv := e
          map_rel_iff' := by
            intro x y
            cases x with
            | inl x =>
              cases y with
              | inl y => simp [e]
              | inr y =>
                simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
                exact ⟨fun hAdj ↦ False.elim (hv x.1 hAdj.symm),
                  fun hAdj ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr x y hAdj)⟩
            | inr x =>
              cases y with
              | inl y =>
                simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
                exact ⟨fun hAdj ↦ False.elim (hv y.1 hAdj),
                  fun hAdj ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr y x hAdj.symm)⟩
              | inr y =>
                simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, S.ground.loopless.irrefl v,
                  false_iff]
                intro hAdj
                exact absurd (congrArg Sum.inr (Subsingleton.elim x y)) hAdj.ne }
      map_edgeSign' := by
        intro x y hAdj
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            have hx : (S.deleteVertex v).ground.Adj x y := SimpleGraph.sum_adj_inl.mp hAdj
            rw [SignedGraph.edgeSign_sum_inl (S.deleteVertex v) K hx]
            rfl
          | inr y => exact False.elim (SimpleGraph.not_adj_sum_inl_inr x y hAdj)
        | inr x =>
          cases y with
          | inl y => exact False.elim (SimpleGraph.not_adj_sum_inl_inr y x hAdj.symm)
          | inr y => exact False.elim (hAdj.ne (congrArg Sum.inr (Subsingleton.elim x y))) }
  have heq := (signedEnergy_eq_of_isSignedIso ⟨φ⟩).symm
  rw [signedEnergy_sum, hK, add_zero] at heq
  exact heq.symm

/-- Energy of a signed graph equals the sum of energies of its connected components. -/
theorem signedEnergy_eq_sum_connectedComponent [Fintype V] (S : SignedGraph V) :
    signedEnergy S = ∑ c : S.ground.ConnectedComponent, signedEnergy (S.induce c.supp) := by
  let P (s : Finset S.ground.ConnectedComponent) : ℝ :=
    signedEnergy (S.induce {v : V | S.ground.connectedComponentMk v ∈ s})
  have hP : ∀ s : Finset S.ground.ConnectedComponent,
      P s = ∑ c ∈ s, signedEnergy (S.induce c.supp) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [P, Finset.sum_empty]
      let _ : IsEmpty ({v : V // v ∈ ({v : V | S.ground.connectedComponentMk v ∈
          (∅ : Finset _)} : Set V)}) :=
        ⟨fun ⟨_, hv⟩ ↦ Finset.notMem_empty _ hv⟩
      exact signedEnergy_eq_zero_of_isEmpty _
    | @insert c s hcs ih =>
      let A : Set V := {v : V | S.ground.connectedComponentMk v ∈ s}
      let B : Set V := c.supp
      have hU : {v : V | S.ground.connectedComponentMk v ∈ insert c s} = A ∪ B := by
        ext v
        simp [A, B, ConnectedComponent.mem_supp_iff, or_comm]
      have hdisj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro v hvA hvB
        rw [Set.mem_ofPred_eq] at hvA
        rw [ConnectedComponent.mem_supp_iff] at hvB
        rw [hvB] at hvA
        exact hcs hvA
      let eV : ({v : V // v ∈ {v : V | S.ground.connectedComponentMk v ∈ insert c s}}) ≃
          ({v : V // v ∈ A} ⊕ {v : V // v ∈ B}) :=
        { toFun := fun v ↦
            if h : v.1 ∈ A then Sum.inl ⟨v.1, h⟩
            else Sum.inr ⟨v.1, ((hU ▸ v.2 : v.1 ∈ A ∪ B)).resolve_left h⟩
          invFun := Sum.elim (fun v ↦ ⟨v.1, hU ▸ Or.inl v.2⟩)
            (fun v ↦ ⟨v.1, hU ▸ Or.inr v.2⟩)
          left_inv := fun v ↦ by
            by_cases h : v.1 ∈ A <;> simp [h]
          right_inv := fun v ↦ by
            cases v with
            | inl v => simp [v.2]
            | inr v =>
              have hn : v.1 ∉ A := Set.disjoint_right.mp hdisj v.2
              simp [hn] }
      let φ : SignedGraph.SignedIso
          (S.induce {v : V | S.ground.connectedComponentMk v ∈ insert c s})
          ((S.induce A).sum (S.induce B)) :=
        { toIso :=
            { toEquiv := eV
              map_rel_iff' := by
                intro ⟨x, hx⟩ ⟨y, hy⟩
                simp only [eV, Equiv.coe_fn_mk, SignedGraph.ground_sum,
                  SignedGraph.ground_induce, induce_adj]
                split_ifs with hxA hyA₁ hyA₂
                · simp
                · have hyB : y ∈ B := (hU ▸ hy).resolve_left hyA₁
                  refine ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h),
                    fun hAdj ↦ ?_⟩
                  have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
                  rw [ConnectedComponent.mem_supp_iff] at hyB
                  rw [Set.mem_ofPred_eq, hcomp, hyB] at hxA
                  exact False.elim (hcs hxA)
                · have hxB : x ∈ B := (hU ▸ hx).resolve_left hxA
                  refine ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm),
                    fun hAdj ↦ ?_⟩
                  have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
                  rw [ConnectedComponent.mem_supp_iff] at hxB
                  rw [Set.mem_ofPred_eq, ← hcomp, hxB] at hyA₂
                  exact False.elim (hcs hyA₂)
                · simp }
          map_edgeSign' := by
            intro ⟨x, hx⟩ ⟨y, hy⟩ hAdj
            simp only [SignedGraph.ground_induce, induce_adj] at hAdj
            by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
            · have hu : eV ⟨x, hx⟩ = Sum.inl ⟨x, hxA⟩ := by simp [eV, hxA]
              have hv : eV ⟨y, hy⟩ = Sum.inl ⟨y, hyA⟩ := by simp [eV, hyA]
              exact (((S.induce A).sum (S.induce B)).edgeSign_congr hu hv _
                (SimpleGraph.sum_adj_inl.mpr hAdj)).trans
                (SignedGraph.edgeSign_sum_inl (S.induce A) (S.induce B)
                  (u := ⟨x, hxA⟩) (v := ⟨y, hyA⟩) hAdj)
            · have hyB : y ∈ B := (hU ▸ hy).resolve_left hyA
              have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
              rw [ConnectedComponent.mem_supp_iff] at hyB
              rw [Set.mem_ofPred_eq, hcomp, hyB] at hxA
              exact False.elim (hcs hxA)
            · have hxB : x ∈ B := (hU ▸ hx).resolve_left hxA
              have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
              rw [ConnectedComponent.mem_supp_iff] at hxB
              rw [Set.mem_ofPred_eq, ← hcomp, hxB] at hyA
              exact False.elim (hcs hyA)
            · have hxB : x ∈ B := (hU ▸ hx).resolve_left hxA
              have hyB : y ∈ B := (hU ▸ hy).resolve_left hyA
              have hu : eV ⟨x, hx⟩ = Sum.inr ⟨x, hxB⟩ := by simp [eV, hxA]
              have hv : eV ⟨y, hy⟩ = Sum.inr ⟨y, hyB⟩ := by simp [eV, hyA]
              exact (((S.induce A).sum (S.induce B)).edgeSign_congr hu hv _
                (SimpleGraph.sum_adj_inr.mpr hAdj)).trans
                (SignedGraph.edgeSign_sum_inr (S.induce A) (S.induce B)
                  (u := ⟨x, hxB⟩) (v := ⟨y, hyB⟩) hAdj) }
      dsimp only [P] at ih ⊢
      rw [signedEnergy_eq_of_isSignedIso ⟨φ⟩, signedEnergy_sum, ih, Finset.sum_insert hcs,
        add_comm]
  let φfull : SignedGraph.SignedIso
      (S.induce {v : V | S.ground.connectedComponentMk v ∈ (Finset.univ :
        Finset S.ground.ConnectedComponent)}) S :=
    { toIso :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, Finset.mem_univ _⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      map_edgeSign' := fun _ ↦ rfl }
  have hP_univ := hP Finset.univ
  dsimp only [P] at hP_univ
  rwa [signedEnergy_eq_of_isSignedIso ⟨φfull⟩] at hP_univ

end SignedEnergyAndComponents

/-! ### 3. Balance and Antibalance for `SimpleGraph.SignedGraph` -/

section Balance

variable {V W : Type*}

/-- A signed simple graph `S` is **balanced** if every cycle of `S.ground` has positive
sign product `+1`. -/
def IsBalanced (S : SignedGraph V) : Prop :=
  SimpleGraph.IsBalanced (S.sign : S.ground.EdgeLabeling ℤˣ)

theorem isBalanced_def (S : SignedGraph V) :
    IsBalanced S ↔ ∀ ⦃u : V⦄ (c : S.ground.Walk u u), c.IsCycle →
      c.sign (S.sign : S.ground.EdgeLabeling ℤˣ) = 1 :=
  SimpleGraph.isBalanced_def _

theorem isBalanced_toAllPos (G : SimpleGraph V) : IsBalanced G.toAllPos :=
  SimpleGraph.isBalanced_allPositive G

/-- Switching equivalence is equivalent to agreement with a vertex potential on finite signed
graphs; hence balance is equivalent to switching equivalence to `S.ground.toAllPos`. -/
theorem isBalanced_iff_isSwitchingEquiv_toAllPos [Finite V] (S : SignedGraph V) :
    IsBalanced S ↔ S.IsSwitchingEquiv S.ground.toAllPos := by
  rw [isBalanced_def]
  have hbal : (∀ ⦃u : V⦄ (c : S.ground.Walk u u), c.IsCycle →
      c.sign (S.sign : S.ground.EdgeLabeling ℤˣ) = 1) ↔
      ∃ η : V → ℤˣ, ∀ ⦃u v : V⦄ (h : S.ground.Adj u v),
        EdgeLabeling.get (C := (S.sign : S.ground.EdgeLabeling ℤˣ)) u v h = η u * η v :=
    SimpleGraph.isBalanced_iff_exists_potential (S.sign : S.ground.EdgeLabeling ℤˣ)
  rw [hbal, SignedGraph.isSwitchingEquiv_iff_exists_potential]
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨rfl, η, fun u v h h' ↦ ?_⟩
    rw [SignedGraph.edgeSign_toAllPos S.ground h']
    have hmul : η u * (S.edgeSign h * η v) = (η u * η v) * S.edgeSign h := by ac_rfl
    have heq : S.edgeSign h =
        EdgeLabeling.get (C := (S.sign : S.ground.EdgeLabeling ℤˣ)) u v h := rfl
    rw [mul_assoc, hmul, heq, ← hη h, Int.units_mul_self]
  · rintro ⟨_, η, hη⟩
    refine ⟨η, fun u v h ↦ ?_⟩
    have h1 := hη h h
    rw [SignedGraph.edgeSign_toAllPos] at h1
    have h2 : η u * S.edgeSign h * η v = 1 := h1.symm
    calc EdgeLabeling.get (C := (S.sign : S.ground.EdgeLabeling ℤˣ)) u v h
      _ = S.edgeSign h := rfl
      _ = η u * (η u * S.edgeSign h * η v) * η v := by
            have : η u * (η u * S.edgeSign h * η v) * η v =
                (η u * η u) * (η v * η v) * S.edgeSign h := by ac_rfl
            rw [this, Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
      _ = η u * η v := by rw [h2, mul_one]

/-- Switching preserves balance. -/
theorem isBalanced_switchBy_iff [Finite V] (S : SignedGraph V) (η : V → ℤˣ) :
    IsBalanced (S.switchBy η) ↔ IsBalanced S := by
  rw [isBalanced_iff_isSwitchingEquiv_toAllPos, isBalanced_iff_isSwitchingEquiv_toAllPos]
  exact ⟨fun h ↦ (S.isSwitchingEquiv_of_switchBy η).trans h,
    fun h ↦ (S.isSwitchingEquiv_of_switchBy η).symm.trans h⟩

/-- Signed isomorphisms preserve balance. -/
theorem isBalanced_iff_of_isSignedIso {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSignedIso S₂) : IsBalanced S₁ ↔ IsBalanced S₂ := by
  obtain ⟨φ⟩ := h
  let σ₁ : S₁.ground.EdgeLabeling ℤˣ := S₁.sign
  let σ₂ : S₂.ground.EdgeLabeling ℤˣ := S₂.sign
  have map_sign : ∀ {x y : V} (w : S₁.ground.Walk x y),
      (w.map φ.toIso.toHom).sign σ₂ = w.sign σ₁ := by
    intro x y w
    induction w with
    | nil => rfl
    | @cons x y z hxy p ih =>
      rw [Walk.map_cons, Walk.sign_cons, Walk.sign_cons, ih]
      congr 1
      exact φ.map_edgeSign hxy
  have map_sign_symm : ∀ {x y : W} (w : S₂.ground.Walk x y),
      (w.map φ.symm.toIso.toHom).sign σ₁ = w.sign σ₂ := by
    intro x y w
    induction w with
    | nil => rfl
    | @cons x y z hxy p ih =>
      rw [Walk.map_cons, Walk.sign_cons, Walk.sign_cons, ih]
      congr 1
      exact φ.symm.map_edgeSign hxy
  rw [isBalanced_def, isBalanced_def]
  constructor
  · intro hbal u c hc
    have hc' : (c.map φ.symm.toIso.toHom).IsCycle :=
      hc.map φ.symm.toIso.toEmbedding.injective
    exact (map_sign_symm c).symm.trans (hbal (c.map φ.symm.toIso.toHom) hc')
  · intro hbal u c hc
    have hc' : (c.map φ.toIso.toHom).IsCycle :=
      hc.map φ.toIso.toEmbedding.injective
    exact (map_sign c).symm.trans (hbal (c.map φ.toIso.toHom) hc')

/-- Switching isomorphism preserves balance. -/
theorem isBalanced_iff_of_isSwitchingIso [Finite W]
    {S₁ : SignedGraph V} {S₂ : SignedGraph W} (h : S₁.IsSwitchingIso S₂) :
    IsBalanced S₁ ↔ IsBalanced S₂ := by
  obtain ⟨T, hiso, hsw⟩ := h
  rw [isBalanced_iff_of_isSignedIso hiso, isBalanced_iff_isSwitchingEquiv_toAllPos,
    isBalanced_iff_isSwitchingEquiv_toAllPos]
  have hg := hsw.ground_eq
  constructor
  · intro h1; rw [← hg]; exact hsw.symm.trans h1
  · intro h2; rw [hg]; exact hsw.trans h2

/-- A signed simple graph `S` is **antibalanced** if `-S` is balanced. -/
def IsAntibalanced (S : SignedGraph V) : Prop := IsBalanced (-S)

theorem isAntibalanced_def (S : SignedGraph V) : IsAntibalanced S ↔ IsBalanced (-S) :=
  Iff.rfl

/-- Switching isomorphism preserves antibalance. -/
theorem isAntibalanced_iff_of_isSwitchingIso [Finite W]
    {S₁ : SignedGraph V} {S₂ : SignedGraph W} (h : S₁.IsSwitchingIso S₂) :
    IsAntibalanced S₁ ↔ IsAntibalanced S₂ :=
  isBalanced_iff_of_isSwitchingIso h.neg

/-- A triangle with product of edge signs `-1` witnesses that `S` is not balanced. -/
theorem not_isBalanced_of_negTriangle {S : SignedGraph V} {u v w : V}
    (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hprod : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    ¬ IsBalanced S := by
  intro hbal
  rw [isBalanced_def] at hbal
  let c : S.ground.Walk u u :=
    Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.cons_isPath_iff, huv.ne.symm, hvw.ne, hwu.ne]
    · simp [huv.ne, hvw.ne, hwu.ne.symm]
  let σ : S.ground.EdgeLabeling ℤˣ := S.sign
  have h1 : c.sign σ = 1 := hbal c hc
  rw [Walk.sign_cons, Walk.sign_cons, Walk.sign_cons, Walk.sign_nil, mul_one] at h1
  change S.edgeSign huv * (S.edgeSign hvw * S.edgeSign hwu) = 1 at h1
  rw [← mul_assoc, hprod] at h1
  exact absurd (congrArg Units.val h1) (by decide)

end Balance

/-! ### 4. Matrix Facts `(F1)`–`(F4)`, Variational Bound (`lem-var`), and `lem-parts` -/

section SpectralPartsAndGram

variable {V : Type*}

/-- `(F4)` Equality in Cauchy–Schwarz on a real inner product space for equal-norm vectors. -/
theorem inner_eq_sq_iff_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {r : ℝ} (hx : ‖x‖ = r) (hy : ‖y‖ = r) :
    ⟪x, y⟫_ℝ = r ^ 2 ↔ x = y := by
  constructor
  · intro h
    have hnorm : ‖x - y‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real E]
      rw [hx, hy, h]
      ring
    have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · intro h
    subst h
    rw [real_inner_self_eq_norm_sq, hx]

/-- `(F4)` Negative-sign equality in Cauchy–Schwarz on a real inner product space. -/
theorem inner_eq_neg_sq_iff_eq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {r : ℝ} (hx : ‖x‖ = r) (hy : ‖y‖ = r) :
    ⟪x, y⟫_ℝ = -(r ^ 2) ↔ x = -y := by
  have h := inner_eq_sq_iff_eq hx (y := -y) (by simpa [norm_neg] using hy)
  rw [inner_neg_right, neg_eq_iff_eq_neg] at h
  exact h

/-- `(F4)` Alternative form: `|⟪x, y⟫| = r^2 ↔ x = y ∨ x = -y` when `‖x‖ = ‖y‖ = r`. -/
theorem abs_inner_eq_sq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {r : ℝ} (hx : ‖x‖ = r) (hy : ‖y‖ = r) :
    |⟪x, y⟫_ℝ| = r ^ 2 ↔ x = y ∨ x = -y := by
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  rw [abs_eq hr2, inner_eq_sq_iff_eq hx hy, inner_eq_neg_sq_iff_eq_neg hx hy]

/-- Lemma `lem-var`: if a real Hermitian matrix `M` equals `X - Y` with `X, Y ≽ 0`, then
`M.energy ≤ X.trace + Y.trace`. -/
theorem energy_le_trace_add_trace [Fintype V] [DecidableEq V] {M X Y : Matrix V V ℝ}
    (hM : M.IsHermitian) (hXY : M = X - Y) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    hM.energy ≤ X.trace + Y.trace := by
  let U : Matrix V V ℝ := (hM.eigenvectorUnitary : Matrix V V ℝ)
  let X' : Matrix V V ℝ := Uᴴ * X * U
  let Y' : Matrix V V ℝ := Uᴴ * Y * U
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hX' : X'.PosSemidef := hX.conjTranspose_mul_mul_same U
  have hY' : Y'.PosSemidef := hY.conjTranspose_mul_mul_same U
  have hdiag : Uᴴ * M * U = Matrix.diagonal hM.eigenvalues := by
    have h1 := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h1
    simpa [U, Matrix.star_eq_conjTranspose] using h1
  have hsub : X' - Y' = Matrix.diagonal hM.eigenvalues := by
    rw [← hdiag, hXY]
    simp only [X', Y', Matrix.mul_sub, Matrix.sub_mul]
  have htrX : X'.trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  have htrY : Y'.trace = Y.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  rw [← htrX, ← htrY, Matrix.IsHermitian.energy_def, Matrix.trace, Matrix.trace,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hx0 : 0 ≤ X' k k := hX'.diag_nonneg
  have hy0 : 0 ≤ Y' k k := hY'.diag_nonneg
  have heig : hM.eigenvalues k = X' k k - Y' k k := by
    have hkk := congrArg (fun Z : Matrix V V ℝ ↦ Z k k) hsub
    simpa using hkk.symm
  change |hM.eigenvalues k| ≤ X' k k + Y' k k
  rw [heig, abs_le]
  constructor <;> linarith

/-- Lemma `lem-var` for `SignedGraph`: if `S.adjMatrix ℝ = X - Y` with `X, Y ≽ 0`, then
`signedEnergy S ≤ X.trace + Y.trace`. -/
theorem signedEnergy_le_trace_add_trace [Fintype V] {S : SignedGraph V} {X Y : Matrix V V ℝ}
    (hXY : S.adjMatrix ℝ = X - Y) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    signedEnergy S ≤ X.trace + Y.trace := by
  classical
  rw [signedEnergy_eq_hermitianEnergy]
  exact energy_le_trace_add_trace S.isHermitian_adjMatrix_real hXY hX hY

section CFCMatrixParts

variable [Fintype V] [DecidableEq V]

/-- `(CFC.abs M).trace = hM.energy` for any real Hermitian matrix `M`. -/
theorem trace_abs_eq_energy {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (CFC.abs M).trace = hM.energy := by
  have hSA : IsSelfAdjoint M := hM
  rw [CFC.abs_eq_cfc_norm M hSA, hM.trace_cfc (fun x : ℝ ↦ ‖x‖)]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, Matrix.IsHermitian.energy_def]

/-- `(M⁺).trace + (M⁻).trace = hM.energy` for any real Hermitian `M`. -/
theorem trace_posPart_add_trace_negPart_eq_energy {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (M⁺).trace + (M⁻).trace = hM.energy := by
  have hSA : IsSelfAdjoint M := hM
  rw [← Matrix.trace_add, CFC.posPart_add_negPart M hSA, trace_abs_eq_energy hM]

/-- For a real Hermitian `M` with `M.trace = 0`, `tr(M⁺) = tr(M⁻) = M.energy / 2`. -/
theorem trace_posPart_and_negPart_of_trace_eq_zero {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (htr : M.trace = 0) :
    (M⁺).trace = hM.energy / 2 ∧ (M⁻).trace = hM.energy / 2 := by
  have hSA : IsSelfAdjoint M := hM
  have hsub : (M⁺).trace - (M⁻).trace = 0 := by
    rw [← Matrix.trace_sub, CFC.posPart_sub_negPart M hSA, htr]
  have hadd := trace_posPart_add_trace_negPart_eq_energy hM
  constructor <;> linarith

/-- `(CFC.abs M) ^ 2 = M ^ 2` for any real Hermitian matrix `M`. -/
theorem abs_sq_eq_sq {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (CFC.abs M) ^ 2 = M ^ 2 := by
  have hstar : star M = M := by
    rw [Matrix.star_eq_conjTranspose, hM.eq]
  rw [sq, sq, CFC.abs_mul_abs M, hstar]

/-- Conjugating a Hermitian matrix `M` by a diagonal `±1` matrix commutes with `cfc f`. -/
theorem conj_diagonal_pm_one_cfc {M : Matrix V V ℝ} (hM : M.IsHermitian) (η : V → ℤˣ)
    (f : ℝ → ℝ) :
    let D := Matrix.diagonal (fun v ↦ (η v : ℝ))
    (D * M * D).IsHermitian ∧ cfc f (D * M * D) = D * cfc f M * D := by
  intro D
  have hD_sq : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun v : V ↦ (η v : ℝ) * (η v : ℝ)) = fun _ ↦ 1 := by
      funext v
      rcases Int.units_eq_one_or (η v) with h | h <;> simp [h]
    rw [h1, Matrix.diagonal_one]
  have hD_herm : D.IsHermitian := Matrix.isHermitian_diagonal _
  have hDMD_herm : (D * M * D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_herm.eq,
      hM.eq, Matrix.mul_assoc]
  refine ⟨hDMD_herm, ?_⟩
  have hcomm : (D * M * D) * D = D * M := by
    rw [Matrix.mul_assoc (D * M) D D, hD_sq, Matrix.mul_one]
  have hcfc := hDMD_herm.cfc_mul_eq_mul_cfc hM hcomm f
  calc cfc f (D * M * D)
    _ = cfc f (D * M * D) * (D * D) := by rw [hD_sq, Matrix.mul_one]
    _ = (cfc f (D * M * D) * D) * D := by rw [← Matrix.mul_assoc]
    _ = (D * cfc f M) * D := by rw [hcfc]
    _ = D * cfc f M * D := rfl

end CFCMatrixParts

section GramAndSignedParts

/-- `(F3)` Every real positive semidefinite matrix admits a Gram representation in
`EuclideanSpace ℝ V`. -/
theorem exists_gram_of_posSemidef [Fintype V] {X : Matrix V V ℝ} (hX : X.PosSemidef) :
    ∃ p : V → EuclideanSpace ℝ V, ∀ u v : V, X u v = ⟪p u, p v⟫_ℝ := by
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hX
  refine ⟨fun v ↦ WithLp.toLp 2 (fun i ↦ R i v), fun u v ↦ ?_⟩
  have huv := congrArg (fun Z : Matrix V V ℝ ↦ Z u v) hR
  rw [huv, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- `(F3)` Converse: any Gram matrix of vectors in a real inner product space is PSD. -/
theorem posSemidef_of_gram [Finite V] {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : V → E) :
    (Matrix.of fun u v : V ↦ ⟪p u, p v⟫_ℝ).PosSemidef := by
  let _ := Fintype.ofFinite V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext u v
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · have hsum : star x ⬝ᵥ (Matrix.of (fun u v : V ↦ ⟪p u, p v⟫_ℝ)) *ᵥ x =
        ‖∑ v : V, x v • p v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rw [hsum]
    exact sq_nonneg _

/-- Positive spectral part `P = A(Γ)₊` of a finite signed simple graph `Γ`. -/
noncomputable def adjPosPart [Finite V] (S : SignedGraph V) : Matrix V V ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact (S.adjMatrix ℝ)⁺

/-- Negative spectral part `Q = A(Γ)₋` of a finite signed simple graph `Γ`. -/
noncomputable def adjNegPart [Finite V] (S : SignedGraph V) : Matrix V V ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact (S.adjMatrix ℝ)⁻

/-- Spectral modulus matrix `B = |A(Γ)| = P + Q` of a finite signed simple graph `Γ`. -/
noncomputable def adjAbs [Finite V] (S : SignedGraph V) : Matrix V V ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact CFC.abs (S.adjMatrix ℝ)

/-- Lemma `lem-parts(1)`: basic identities, PSD properties, and CFC identifications for
`P = A⁺`, `Q = A⁻`, and `B = |A|`. -/
theorem adjMatrix_parts_identities [Fintype V] [DecidableEq V] (S : SignedGraph V) :
    let A := S.adjMatrix ℝ
    let P := A⁺
    let Q := A⁻
    let B := CFC.abs A
    adjPosPart S = P ∧ adjNegPart S = Q ∧ adjAbs S = B ∧
      P.PosSemidef ∧ Q.PosSemidef ∧ B.PosSemidef ∧
      A = P - Q ∧ B = P + Q ∧ P * Q = 0 ∧ Q * P = 0 ∧ B ^ 2 = A ^ 2 ∧ B.trace = signedEnergy S := by
  have hSA : IsSelfAdjoint (S.adjMatrix ℝ) := S.isHermitian_adjMatrix_real
  have hP : adjPosPart S = (S.adjMatrix ℝ)⁺ := by unfold adjPosPart; convert rfl
  have hQ : adjNegPart S = (S.adjMatrix ℝ)⁻ := by unfold adjNegPart; convert rfl
  have hB : adjAbs S = CFC.abs (S.adjMatrix ℝ) := by unfold adjAbs; convert rfl
  refine ⟨hP, hQ, hB,
    Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _),
    Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _),
    Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _),
    (CFC.posPart_sub_negPart (S.adjMatrix ℝ) hSA).symm,
    (CFC.posPart_add_negPart (S.adjMatrix ℝ) hSA).symm,
    CFC.posPart_mul_negPart _,
    CFC.negPart_mul_posPart _,
    abs_sq_eq_sq S.isHermitian_adjMatrix_real,
    (trace_abs_eq_energy S.isHermitian_adjMatrix_real).trans
      (signedEnergy_eq_hermitianEnergy S).symm⟩

theorem adjPosPart_posSemidef [Finite V] (S : SignedGraph V) : (adjPosPart S).PosSemidef := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hP, _, _, hPpsd, _⟩ := adjMatrix_parts_identities S
  exact hP ▸ hPpsd

theorem adjNegPart_posSemidef [Finite V] (S : SignedGraph V) : (adjNegPart S).PosSemidef := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨_, hQ, _, _, hQpsd, _⟩ := adjMatrix_parts_identities S
  exact hQ ▸ hQpsd

theorem adjAbs_posSemidef [Finite V] (S : SignedGraph V) : (adjAbs S).PosSemidef := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨_, _, hB, _, _, hBpsd, _⟩ := adjMatrix_parts_identities S
  exact hB ▸ hBpsd

theorem adjPosPart_symm [Finite V] (S : SignedGraph V) (u v : V) :
    adjPosPart S u v = adjPosPart S v u := by
  simpa using (adjPosPart_posSemidef S).isHermitian.apply v u

theorem adjNegPart_symm [Finite V] (S : SignedGraph V) (u v : V) :
    adjNegPart S u v = adjNegPart S v u := by
  simpa using (adjNegPart_posSemidef S).isHermitian.apply v u

theorem adjAbs_symm [Finite V] (S : SignedGraph V) (u v : V) :
    adjAbs S u v = adjAbs S v u := by
  simpa using (adjAbs_posSemidef S).isHermitian.apply v u

theorem adjMatrix_eq_adjPosPart_sub_adjNegPart [Finite V] (S : SignedGraph V) :
    S.adjMatrix ℝ = adjPosPart S - adjNegPart S := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hP, hQ, _, _, _, _, hA, _⟩ := adjMatrix_parts_identities S
  rw [hP, hQ]
  exact hA

theorem adjAbs_eq_adjPosPart_add_adjNegPart [Finite V] (S : SignedGraph V) :
    adjAbs S = adjPosPart S + adjNegPart S := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hP, hQ, hB, _, _, _, _, hBadd, _⟩ := adjMatrix_parts_identities S
  rw [hP, hQ, hB]
  exact hBadd

theorem adjAbs_trace [Fintype V] (S : SignedGraph V) :
    (adjAbs S).trace = signedEnergy S := by
  classical
  obtain ⟨_, _, hB, _, _, _, _, _, _, _, _, htr⟩ := adjMatrix_parts_identities S
  exact (congrArg Matrix.trace hB).trans htr

/-- Lemma `lem-parts(2)`: `P = (B + A) / 2` entrywise. -/
theorem adjPosPart_eq_half_abs_add [Finite V] (S : SignedGraph V) (u v : V) :
    adjPosPart S u v = (adjAbs S u v + S.adjMatrix ℝ u v) / 2 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hP, _, hB, _⟩ := adjMatrix_parts_identities S
  rw [hP, hB]
  have hSA : IsSelfAdjoint (S.adjMatrix ℝ) := S.isHermitian_adjMatrix_real
  have h : (2 : ℕ) • (S.adjMatrix ℝ)⁺ = CFC.abs (S.adjMatrix ℝ) + S.adjMatrix ℝ :=
    (CFC.abs_add_self (S.adjMatrix ℝ) hSA).symm
  have huv := congrArg (fun Z : Matrix V V ℝ ↦ Z u v) h
  simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.add_apply] at huv
  linarith

/-- Lemma `lem-parts(2)`: `Q = (B - A) / 2` entrywise. -/
theorem adjNegPart_eq_half_abs_sub [Finite V] (S : SignedGraph V) (u v : V) :
    adjNegPart S u v = (adjAbs S u v - S.adjMatrix ℝ u v) / 2 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨_, hQ, hB, _⟩ := adjMatrix_parts_identities S
  rw [hQ, hB]
  have hSA : IsSelfAdjoint (S.adjMatrix ℝ) := S.isHermitian_adjMatrix_real
  have h : (2 : ℕ) • (S.adjMatrix ℝ)⁻ = CFC.abs (S.adjMatrix ℝ) - S.adjMatrix ℝ :=
    (CFC.abs_sub_self (S.adjMatrix ℝ) hSA).symm
  have huv := congrArg (fun Z : Matrix V V ℝ ↦ Z u v) h
  simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.sub_apply] at huv
  linarith

/-- Lemma `lem-parts(2)`: diagonal entries `P_{vv} = Q_{vv} = B_{vv} / 2`. -/
theorem adjParts_diag [Finite V] (S : SignedGraph V) (v : V) :
    adjPosPart S v v = adjAbs S v v / 2 ∧ adjNegPart S v v = adjAbs S v v / 2 := by
  rw [adjPosPart_eq_half_abs_add, adjNegPart_eq_half_abs_sub, S.adjMatrix_apply_self ℝ v]
  simp

/-- Lemma `lem-parts(2)`: non-adjacent entries `P_{uv} = Q_{uv} = B_{uv} / 2`. -/
theorem adjParts_of_not_adj [Finite V] (S : SignedGraph V) {u v : V}
    (huv : ¬ S.ground.Adj u v) :
    adjPosPart S u v = adjAbs S u v / 2 ∧ adjNegPart S u v = adjAbs S u v / 2 := by
  rw [adjPosPart_eq_half_abs_add, adjNegPart_eq_half_abs_sub, S.adjMatrix_apply_of_not_adj ℝ huv]
  simp

/-- Lemma `lem-parts(3)`: `((|A|) ^ 2)_{vv} = d_v`. -/
theorem adjMatrix_abs_sq_diag [Fintype V] [DecidableEq V] (S : SignedGraph V)
    [DecidableRel S.ground.Adj] (v : V) :
    (CFC.abs (S.adjMatrix ℝ) ^ 2) v v = (S.ground.degree v : ℝ) := by
  rw [abs_sq_eq_sq S.isHermitian_adjMatrix_real, sq, Matrix.mul_apply]
  have hsum : ∑ u : V, S.adjMatrix ℝ v u * S.adjMatrix ℝ u v =
      ∑ u ∈ S.ground.neighborFinset v, (1 : ℝ) := by
    have hflt : Finset.univ.filter (fun u ↦ S.ground.Adj v u) = S.ground.neighborFinset v := by
      ext u; simp
    rw [← hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : S.ground.Adj v u
    · simp only [h, ↓reduceIte, S.adjMatrix_apply_of_adj ℝ h, S.adjMatrix_apply_of_adj ℝ h.symm,
        SignedGraph.edgeSign_symm]
      rcases Int.units_eq_one_or (S.edgeSign h) with hs | hs <;> norm_num [hs]
    · simp only [h, ↓reduceIte, S.adjMatrix_apply_of_not_adj ℝ h, zero_mul]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, S.ground.card_neighborFinset_eq_degree v]

/-- Lemma `lem-parts(3)` in entrywise sum form: `∑ u, B_{vu} ^ 2 = d_v`. -/
theorem sum_sq_adjAbs_eq_degree [Fintype V] (S : SignedGraph V) [DecidableRel S.ground.Adj]
    (v : V) :
    ∑ u : V, adjAbs S v u ^ 2 = (S.ground.degree v : ℝ) := by
  classical
  obtain ⟨_, _, hB, _, _, _, _, _, _, _, _, _⟩ := adjMatrix_parts_identities S
  have hdiag := adjMatrix_abs_sq_diag S v
  rw [sq, Matrix.mul_apply] at hdiag
  rw [← hdiag]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← hB, sq, adjAbs_symm S u v]

/-- Lemma `lem-parts(4)`: switching by `η : V → ℤˣ` conjugates `P`, `Q`, and `|A|` by
`D = diag(η)`. -/
theorem adjMatrix_switchBy_parts [Fintype V] [DecidableEq V] (S : SignedGraph V) (η : V → ℤˣ) :
    let D := Matrix.diagonal (fun v ↦ (η v : ℝ))
    ((S.switchBy η).adjMatrix ℝ)⁺ = D * (S.adjMatrix ℝ)⁺ * D ∧
      ((S.switchBy η).adjMatrix ℝ)⁻ = D * (S.adjMatrix ℝ)⁻ * D ∧
      CFC.abs ((S.switchBy η).adjMatrix ℝ) = D * CFC.abs (S.adjMatrix ℝ) * D := by
  intro D
  have hA := S.adjMatrix_switchBy η ℝ
  have hSA : IsSelfAdjoint (S.adjMatrix ℝ) := S.isHermitian_adjMatrix_real
  have hSA' : IsSelfAdjoint ((S.switchBy η).adjMatrix ℝ) :=
    (S.switchBy η).isHermitian_adjMatrix_real
  have h_abs : CFC.abs ((S.switchBy η).adjMatrix ℝ) = D * CFC.abs (S.adjMatrix ℝ) * D := by
    rw [CFC.abs_eq_cfc_norm _ hSA', CFC.abs_eq_cfc_norm _ hSA, hA]
    exact (conj_diagonal_pm_one_cfc S.isHermitian_adjMatrix_real η (fun x : ℝ ↦ ‖x‖)).2
  have hpos_def : (S.adjMatrix ℝ)⁺ = cfc (fun x : ℝ ↦ x⁺) (S.adjMatrix ℝ) := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc]
  have hpos'_def : ((S.switchBy η).adjMatrix ℝ)⁺ =
      cfc (fun x : ℝ ↦ x⁺) ((S.switchBy η).adjMatrix ℝ) := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc]
  have hpos : ((S.switchBy η).adjMatrix ℝ)⁺ = D * (S.adjMatrix ℝ)⁺ * D := by
    rw [hpos_def, hpos'_def, hA]
    exact (conj_diagonal_pm_one_cfc S.isHermitian_adjMatrix_real η (fun x : ℝ ↦ x⁺)).2
  have hneg_def : (S.adjMatrix ℝ)⁻ = cfc (fun x : ℝ ↦ x⁻) (S.adjMatrix ℝ) := by
    rw [CFC.negPart_def, cfcₙ_eq_cfc]
  have hneg'_def : ((S.switchBy η).adjMatrix ℝ)⁻ =
      cfc (fun x : ℝ ↦ x⁻) ((S.switchBy η).adjMatrix ℝ) := by
    rw [CFC.negPart_def, cfcₙ_eq_cfc]
  have hneg : ((S.switchBy η).adjMatrix ℝ)⁻ = D * (S.adjMatrix ℝ)⁻ * D := by
    rw [hneg_def, hneg'_def, hA]
    exact (conj_diagonal_pm_one_cfc S.isHermitian_adjMatrix_real η (fun x : ℝ ↦ x⁻)).2
  exact ⟨hpos, hneg, h_abs⟩

/-- Lemma `lem-parts(4)` on `adjPosPart`, `adjNegPart`, and `adjAbs`. -/
theorem adjSwitchBy_parts [Fintype V] [DecidableEq V] (S : SignedGraph V) (η : V → ℤˣ) :
    let D := Matrix.diagonal (fun v ↦ (η v : ℝ))
    adjPosPart (S.switchBy η) = D * adjPosPart S * D ∧
      adjNegPart (S.switchBy η) = D * adjNegPart S * D ∧
      adjAbs (S.switchBy η) = D * adjAbs S * D := by
  obtain ⟨hP, hQ, hB, _⟩ := adjMatrix_parts_identities S
  obtain ⟨hP', hQ', hB', _⟩ := adjMatrix_parts_identities (S.switchBy η)
  obtain ⟨h1, h2, h3⟩ := adjMatrix_switchBy_parts S η
  refine ⟨?_, ?_, ?_⟩
  · simpa [hP, hP'] using h1
  · simpa [hQ, hQ'] using h2
  · simpa [hB, hB'] using h3

end GramAndSignedParts

end SpectralPartsAndGram

end Papers.arxiv_2610_24146
