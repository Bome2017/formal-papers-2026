module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.DisjointSum
public import Papers.arxiv_2609_09632.MinimalPrimes

import Mathlib.Tactic.Linarith

/-!
# Stabilization Index of `v`-Number for Disconnected Graphs

This module formalizes Section 2 (`lem_index_1`) and Section 4 (`thm_discon`) of Hien–Vu
(`arXiv:2609.09632`, `stablizationVNumber.tex`) unconditionally
under standard Lean axioms:

1. **Graph-isomorphism invariance and vertex-partition splitting**:
   `edgeIdeal_map_rename_iso`, `vNumber_edgeIdeal_pow_of_iso`, `vStabIndex_edgeIdeal_of_iso`,
   `sumLift_map_sumCongr`, `edgeIdeal_map_renameEquiv_eq_sumLift`,
   `vNumber_edgeIdeal_pow_eq_sumLift`, and `vStabIndex_edgeIdeal_eq_sumLift` split `G.edgeIdeal R`
   along any adjacency-closed vertex subset `S : Set V` into `sumLift` of the induced edge ideals.
2. **Component subset induction and `[FM]`-free persistence (`lem_index_1`)**:
   Induction on nonempty finite sets `s : Finset G.ConnectedComponent` of nontrivial components
   via `vNumber_sumLift_pow`, `two_mul_sub_one_le_vNumber_edgeIdeal_pow`,
   `vNumber_edgeIdeal_pow_add_one`, and `lem_index_0` proves both the `2 * t + s.card - 2` lower
   bound and persistence directly, yielding `lem_index_1` and `vStabIndex_noIsolated_eq`.
3. **General disconnected graphs (`thm_discon`)**:
   Splitting `V` into vertices incident to an edge (`S_edge`) and isolated vertices (`S_edgeᶜ`),
   handling `S_edge = ∅` via `vStabIndex_bot` and `S_edge.Nonempty` via
   `vStabIndex_sumLift_bot_right` and component bijection, establishes
   `vStabIndex (G.edgeIdeal k) =
     (∑ᶠ C, vStabIndex (C.toSimpleGraph.edgeIdeal k)) - componentCount G + 1`
   for every finite simple graph `G`.

## Main declarations

- `Papers.arxiv_2609_09632.edgeIdeal_map_rename_iso`,
  `Papers.arxiv_2609_09632.vNumber_edgeIdeal_pow_of_iso`,
  `Papers.arxiv_2609_09632.vStabIndex_edgeIdeal_of_iso`,
  `Papers.arxiv_2609_09632.sumLift_map_sumCongr`,
  `Papers.arxiv_2609_09632.edgeIdeal_map_renameEquiv_eq_sumLift`,
  `Papers.arxiv_2609_09632.edgeIdeal_map_renameEquiv_sumCompl`,
  `Papers.arxiv_2609_09632.vNumber_edgeIdeal_pow_eq_sumLift`,
  `Papers.arxiv_2609_09632.vStabIndex_edgeIdeal_eq_sumLift`
- `Papers.arxiv_2609_09632.two_mul_add_sub_two_le_vNumber_induce_components`,
  `Papers.arxiv_2609_09632.vNumber_induce_components_pow_add_one`,
  `Papers.arxiv_2609_09632.vStabIndex_induce_components_eq_sInf`,
  `Papers.arxiv_2609_09632.vStabIndex_induce_components_eq_sum`,
  `Papers.arxiv_2609_09632.lem_index_1`,
  `Papers.arxiv_2609_09632.vStabIndex_noIsolated_eq`
- `Papers.arxiv_2609_09632.thm_discon`

## Source correspondence

- `stablizationVNumber.tex` (Section 1, Theorem `thm_discon`
  lines 340–345; Section 2, Lemma `lem_index_1` lines 417–428; Section 4, proof of `thm_discon`
  lines 597–620).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial SimpleGraph

/-! ### 1. Graph Isomorphism Invariance and Adjacency-Closed Vertex Splitting -/

section GraphSplit

/-- Mapping `G₁.edgeIdeal R` along a graph isomorphism `φ : G₁ ≃g G₂` yields `G₂.edgeIdeal R`. -/
theorem edgeIdeal_map_rename_iso {V₁ V₂ R : Type*} [CommSemiring R]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    (G₁.edgeIdeal R).map (rename φ.toEquiv).toRingHom = G₂.edgeIdeal R := by
  rw [SimpleGraph.edgeIdeal_def, SimpleGraph.edgeIdeal_def, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩
    refine ⟨φ u, φ v, φ.map_rel_iff.mpr hadj, ?_⟩
    simp only [map_mul, rename_X, RelIso.coe_fn_toEquiv]
  · rintro ⟨u', v', hadj', rfl⟩
    refine ⟨X (φ.symm u') * X (φ.symm v'),
      ⟨φ.symm u', φ.symm v', φ.symm.map_rel_iff.mpr hadj', rfl⟩, ?_⟩
    simp only [map_mul, rename_X, RelIso.coe_fn_toEquiv, φ.apply_symm_apply]

/-- Powers of edge ideals of isomorphic graphs have equal `v`-numbers. -/
theorem vNumber_edgeIdeal_pow_of_iso {V₁ V₂ R : Type*} [CommSemiring R]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (t : ℕ) :
    vNumber ((G₁.edgeIdeal R) ^ t) = vNumber ((G₂.edgeIdeal R) ^ t) := by
  rw [← vNumber_renameEquiv φ.toEquiv, Ideal.map_pow, edgeIdeal_map_rename_iso φ]

/-- Edge ideals of isomorphic graphs have equal `v`-stabilization indices. -/
theorem vStabIndex_edgeIdeal_of_iso {V₁ V₂ R : Type*} [CommSemiring R]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    vStabIndex (G₁.edgeIdeal R) = vStabIndex (G₂.edgeIdeal R) := by
  rw [← vStabIndex_renameEquiv φ.toEquiv, edgeIdeal_map_rename_iso φ]

/-- Mapping `sumLift J K` along `Equiv.sumCongr e₁ e₂` equals `sumLift` of the mapped ideals. -/
theorem sumLift_map_sumCongr {V₁ V₂ W₁ W₂ R : Type*} [CommSemiring R]
    (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂)
    (J : Ideal (MvPolynomial V₁ R)) (K : Ideal (MvPolynomial V₂ R)) :
    (sumLift J K).map (rename (Equiv.sumCongr e₁ e₂)).toRingHom =
      sumLift (J.map (rename e₁).toRingHom) (K.map (rename e₂).toRingHom) := by
  rw [sumLift_def, sumLift_def, Ideal.map_sup, Ideal.map_map, Ideal.map_map,
    Ideal.map_map, Ideal.map_map]
  have h1 : (rename (R := R) (Equiv.sumCongr e₁ e₂)).toRingHom.comp
      (rename (R := R) Sum.inl).toRingHom =
      (rename (R := R) (Sum.inl : W₁ → W₁ ⊕ W₂)).toRingHom.comp
        (rename (R := R) e₁).toRingHom := by
    ext r <;> simp
  have h2 : (rename (R := R) (Equiv.sumCongr e₁ e₂)).toRingHom.comp
      (rename (R := R) Sum.inr).toRingHom =
      (rename (R := R) (Sum.inr : W₂ → W₁ ⊕ W₂)).toRingHom.comp
        (rename (R := R) e₂).toRingHom := by
    ext r <;> simp
  rw [h1, h2]

/-- If `S : Set V` is closed under adjacency in `G` and `e : V ≃ S ⊕ (Sᶜ : Set V)` splits `V`
along `S`, then `renameEquiv R e` maps `G.edgeIdeal R` onto
`sumLift ((G.induce S).edgeIdeal R) ((G.induce Sᶜ).edgeIdeal R)`. -/
theorem edgeIdeal_map_renameEquiv_eq_sumLift {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S))
    (e : V ≃ S ⊕ (Sᶜ : Set V))
    (he : ∀ z : S ⊕ (Sᶜ : Set V), e.symm z = Sum.elim Subtype.val Subtype.val z) :
    (G.edgeIdeal R).map (renameEquiv R e).toRingHom =
      sumLift ((G.induce S).edgeIdeal R) ((G.induce Sᶜ).edgeIdeal R) := by
  have hL : ∀ u : S, e u.1 = Sum.inl u := fun u ↦
    e.eq_symm_apply.mp (he (Sum.inl u)).symm
  have hR : ∀ u : (Sᶜ : Set V), e u.1 = Sum.inr u := fun u ↦
    e.eq_symm_apply.mp (he (Sum.inr u)).symm
  have hhom : (renameEquiv R e).toRingHom = (rename e).toRingHom := (rfl)
  rw [hhom, sumLift_def, SimpleGraph.edgeIdeal_def, SimpleGraph.edgeIdeal_def,
    SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩
    rw [map_mul, rename_X, rename_X]
    by_cases hu : u ∈ S
    · have hv : v ∈ S := (hclosed u v hadj).mp hu
      exact Or.inl ⟨_, ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj, rfl⟩,
        by rw [map_mul, rename_X, rename_X, hL ⟨u, hu⟩, hL ⟨v, hv⟩]⟩
    · have hv : v ∉ S := fun hvS ↦ hu ((hclosed u v hadj).mpr hvS)
      exact Or.inr ⟨_, ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj, rfl⟩,
        by rw [map_mul, rename_X, rename_X, hR ⟨u, hu⟩, hR ⟨v, hv⟩]⟩
  · rintro (⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩ | ⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨u.1, v.1, hadj, rfl⟩,
        by rw [map_mul, map_mul, rename_X, rename_X, rename_X, rename_X, hL u, hL v]⟩
    · exact ⟨_, ⟨u.1, v.1, hadj, rfl⟩,
        by rw [map_mul, map_mul, rename_X, rename_X, rename_X, rename_X, hR u, hR v]⟩

/-- Specialization of `edgeIdeal_map_renameEquiv_eq_sumLift` to `(Equiv.Set.sumCompl S).symm`. -/
theorem edgeIdeal_map_renameEquiv_sumCompl {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {S : Set V} [DecidablePred (· ∈ S)]
    (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    (G.edgeIdeal R).map (renameEquiv R (Equiv.Set.sumCompl S).symm).toRingHom =
      sumLift ((G.induce S).edgeIdeal R) ((G.induce Sᶜ).edgeIdeal R) :=
  edgeIdeal_map_renameEquiv_eq_sumLift hclosed (Equiv.Set.sumCompl S).symm fun z ↦ by
    rcases z with x | y <;> rfl

/-- Splitting `vNumber ((G.edgeIdeal R) ^ t)` along an adjacency-closed vertex subset `S`. -/
theorem vNumber_edgeIdeal_pow_eq_sumLift {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) (t : ℕ) :
    vNumber ((G.edgeIdeal R) ^ t) =
      vNumber ((sumLift ((G.induce S).edgeIdeal R) ((G.induce Sᶜ).edgeIdeal R)) ^ t) := by
  classical
  let e : V ≃ S ⊕ (Sᶜ : Set V) := (Equiv.Set.sumCompl S).symm
  have hmap : (G.edgeIdeal R).map (rename e).toRingHom =
      sumLift ((G.induce S).edgeIdeal R) ((G.induce Sᶜ).edgeIdeal R) :=
    edgeIdeal_map_renameEquiv_sumCompl hclosed
  rw [← vNumber_renameEquiv e, Ideal.map_pow, hmap]

/-- Splitting `vStabIndex (G.edgeIdeal R)` along an adjacency-closed vertex subset `S`. -/
theorem vStabIndex_edgeIdeal_eq_sumLift {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    vStabIndex (G.edgeIdeal R) =
      vStabIndex (sumLift ((G.induce S).edgeIdeal R) ((G.induce Sᶜ).edgeIdeal R)) := by
  classical
  let e : V ≃ S ⊕ (Sᶜ : Set V) := (Equiv.Set.sumCompl S).symm
  have hmap : (G.edgeIdeal R).map (rename e).toRingHom =
      sumLift ((G.induce S).edgeIdeal R) ((G.induce Sᶜ).edgeIdeal R) :=
    edgeIdeal_map_renameEquiv_sumCompl hclosed
  rw [← vStabIndex_renameEquiv e, hmap]

end GraphSplit

/-! ### 2. Component Subset Induction, Persistence, and `lem_index_1` -/

section ComponentInduction

private lemma connected_ne_bot_of_nontrivial {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] : G ≠ ⊥ := by
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ => exact SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨u, w, hadj⟩

private lemma nontrivial_component_of_noIsolated {V : Type*} {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) (C : G.ConnectedComponent) : Nontrivial ↥C := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  obtain ⟨w, hvw⟩ := hnoiso v
  have hmk : G.connectedComponentMk w = C :=
    (ConnectedComponent.sound hvw.reachable).symm.trans ((C.mem_supp_iff v).mp hv)
  have hw : w ∈ C.supp := (C.mem_supp_iff w).mpr hmk
  exact ⟨⟨⟨v, hv⟩, ⟨w, hw⟩, fun heq ↦ G.ne_of_adj hvw (congrArg Subtype.val heq)⟩⟩

private def induceSingletonIsoComponent {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    G.induce {v : V | G.connectedComponentMk v ∈ ({C} : Finset G.ConnectedComponent)} ≃g
      C.toSimpleGraph where
  toFun x := ⟨x.1, (C.mem_supp_iff x.1).mpr (Finset.mem_singleton.mp x.2)⟩
  invFun x := ⟨x.1, Finset.mem_singleton.mpr ((C.mem_supp_iff x.1).mp x.2)⟩
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  map_rel_iff' := (Iff.rfl)

private def induceConsLeftIso {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (s' : Finset G.ConnectedComponent)
    (hC : C ∉ s') :
    (G.induce {v : V | G.connectedComponentMk v ∈ Finset.cons C s' hC}).induce
        {w : {v : V | G.connectedComponentMk v ∈ Finset.cons C s' hC} |
          G.connectedComponentMk w.1 ∈ s'} ≃g
      G.induce {v : V | G.connectedComponentMk v ∈ s'} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, Finset.mem_cons_of_mem x.2⟩, x.2⟩
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  map_rel_iff' := (Iff.rfl)

private def induceConsRightIso {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (s' : Finset G.ConnectedComponent)
    (hC : C ∉ s') :
    (G.induce {v : V | G.connectedComponentMk v ∈ Finset.cons C s' hC}).induce
        ({w : {v : V | G.connectedComponentMk v ∈ Finset.cons C s' hC} |
          G.connectedComponentMk w.1 ∈ s'}ᶜ) ≃g
      C.toSimpleGraph where
  toFun x := ⟨x.1.1, (C.mem_supp_iff x.1.1).mpr (by
    rcases Finset.mem_cons.mp x.1.2 with heq | hmem
    · exact heq
    · exact (x.2 hmem).elim)⟩
  invFun x := ⟨⟨x.1, Finset.mem_cons.mpr (Or.inl ((C.mem_supp_iff x.1).mp x.2))⟩,
    fun hmem ↦ hC (by rwa [← (C.mem_supp_iff x.1).mp x.2])⟩
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  map_rel_iff' := (Iff.rfl)

private def induceUnivIso {V : Type*} (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    G.induce {v : V | G.connectedComponentMk v ∈ (Finset.univ : Finset G.ConnectedComponent)} ≃g
      G where
  toFun x := x.1
  invFun v := ⟨v, Finset.mem_univ _⟩
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  map_rel_iff' := (Iff.rfl)

private lemma vNumber_induce_cons_pow_eq {V k : Type*} [Field k]
    {G : SimpleGraph V} (C : G.ConnectedComponent) (s' : Finset G.ConnectedComponent)
    (hC : C ∉ s') (t : ℕ) :
    vNumber
        ((G.induce {v : V | G.connectedComponentMk v ∈ Finset.cons C s' hC}).edgeIdeal k ^ t) =
      vNumber
        ((sumLift ((G.induce {v : V | G.connectedComponentMk v ∈ s'}).edgeIdeal k)
          (C.toSimpleGraph.edgeIdeal k)) ^ t) := by
  let S_sub : Set V := {v : V | G.connectedComponentMk v ∈ Finset.cons C s' hC}
  let G_sub := G.induce S_sub
  let S₁ : Set ↥S_sub := {w : ↥S_sub | G.connectedComponentMk w.1 ∈ s'}
  have hclosed : ∀ u v : ↥S_sub, G_sub.Adj u v → (u ∈ S₁ ↔ v ∈ S₁) := by
    intro u v hadj
    have heq : G.connectedComponentMk u.1 = G.connectedComponentMk v.1 :=
      ConnectedComponent.sound (Adj.reachable hadj)
    simp only [S₁, Set.mem_ofPred_eq, heq]
  rw [vNumber_edgeIdeal_pow_eq_sumLift hclosed t]
  let φ₁ := induceConsLeftIso G C s' hC
  let φ₂ := induceConsRightIso G C s' hC
  let e : (↥S₁ ⊕ ↥S₁ᶜ) ≃ ↥{v : V | G.connectedComponentMk v ∈ s'} ⊕ ↥C :=
    Equiv.sumCongr φ₁.toEquiv φ₂.toEquiv
  rw [← vNumber_renameEquiv e, Ideal.map_pow, sumLift_map_sumCongr,
    edgeIdeal_map_rename_iso φ₁, edgeIdeal_map_rename_iso φ₂]

private lemma component_vStabIndex_spec {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (C : G.ConnectedComponent) (hnt : Nontrivial ↥C) :
    1 ≤ vStabIndex (C.toSimpleGraph.edgeIdeal k) ∧
      vNumber ((C.toSimpleGraph.edgeIdeal k) ^ vStabIndex (C.toSimpleGraph.edgeIdeal k)) =
        2 * vStabIndex (C.toSimpleGraph.edgeIdeal k) - 1 := by
  have hlem := lem_index_0 (k := k) C.connected_toSimpleGraph
  let S : Set ℕ :=
    {t : ℕ | 1 ≤ t ∧ vNumber ((C.toSimpleGraph.edgeIdeal k) ^ t) = 2 * t - 1}
  have hne : S.Nonempty := ⟨kappaInvariant C.toSimpleGraph,
    (kappaInvariant_spec C.connected_toSimpleGraph).1,
    vNumber_le_two_mul_kappa_sub_one C.connected_toSimpleGraph⟩
  rw [hlem]
  exact Nat.sInf_mem hne

private lemma induce_components_ne_bot {V : Type*} {G : SimpleGraph V}
    {s : Finset G.ConnectedComponent} (hs : s.Nonempty) (hnt : ∀ C ∈ s, Nontrivial ↥C) :
    G.induce {v : V | G.connectedComponentMk v ∈ s} ≠ ⊥ := by
  obtain ⟨C, hCs⟩ := hs
  have : Nontrivial ↥C := hnt C hCs
  have hCne : C.toSimpleGraph ≠ ⊥ :=
    connected_ne_bot_of_nontrivial C.connected_toSimpleGraph
  obtain ⟨u, v, hadj⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hCne
  have hu : G.connectedComponentMk u.1 ∈ s := by rw [(C.mem_supp_iff u.1).mp u.2]; exact hCs
  have hv : G.connectedComponentMk v.1 ∈ s := by rw [(C.mem_supp_iff v.1).mp v.2]; exact hCs
  exact SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, hadj⟩

private lemma card_le_sum_vStabIndex {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {s : Finset G.ConnectedComponent} (hnt : ∀ C ∈ s, Nontrivial ↥C) :
    s.card ≤ ∑ C ∈ s, vStabIndex (C.toSimpleGraph.edgeIdeal k) := by
  calc s.card = ∑ _C ∈ s, 1 := by simp
    _ ≤ ∑ C ∈ s, vStabIndex (C.toSimpleGraph.edgeIdeal k) :=
      Finset.sum_le_sum fun C hCs ↦ (component_vStabIndex_spec C (hnt C hCs)).1

private lemma components_induction_core {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (s : Finset G.ConnectedComponent) (hs : s.Nonempty)
    (hnt : ∀ C ∈ s, Nontrivial ↥C) :
    let J_s := (G.induce {v : V | G.connectedComponentMk v ∈ s}).edgeIdeal k
    let T_s := (∑ C ∈ s, vStabIndex (C.toSimpleGraph.edgeIdeal k)) - s.card + 1
    (∀ t : ℕ, 1 ≤ t → 2 * t + s.card - 2 ≤ vNumber (J_s ^ t)) ∧
    (∀ t : ℕ, 1 ≤ t → vNumber (J_s ^ t) = 2 * t + s.card - 2 →
      vNumber (J_s ^ (t + 1)) = 2 * (t + 1) + s.card - 2) ∧
    (1 ≤ T_s ∧ vNumber (J_s ^ T_s) = 2 * T_s + s.card - 2) ∧
    (∀ t : ℕ, 1 ≤ t → vNumber (J_s ^ t) = 2 * t + s.card - 2 → T_s ≤ t) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton C =>
    intro J_s T_s
    have hntC : Nontrivial ↥C := hnt C (Finset.mem_singleton_self C)
    have hCne : C.toSimpleGraph ≠ ⊥ :=
      connected_ne_bot_of_nontrivial C.connected_toSimpleGraph
    have hiso : G.induce {v : V | G.connectedComponentMk v ∈ ({C} : Finset _)} ≃g
        C.toSimpleGraph :=
      induceSingletonIsoComponent G C
    have hv_eq (t : ℕ) : vNumber (J_s ^ t) = vNumber ((C.toSimpleGraph.edgeIdeal k) ^ t) :=
      vNumber_edgeIdeal_pow_of_iso hiso t
    obtain ⟨hC_ge, hC_eq⟩ := component_vStabIndex_spec (k := k) C hntC
    have hTs_eq : T_s = vStabIndex (C.toSimpleGraph.edgeIdeal k) := by
      simp only [T_s, Finset.sum_singleton, Finset.card_singleton]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [hv_eq t, Finset.card_singleton]
      have hlb := two_mul_sub_one_le_vNumber_edgeIdeal_pow (k := k) hCne ht
      omega
    · intro t ht hvt
      rw [hv_eq t, Finset.card_singleton] at hvt
      rw [hv_eq (t + 1), Finset.card_singleton]
      have hadd := vNumber_edgeIdeal_pow_add_one (k := k) C.connected_toSimpleGraph ht (by omega)
      omega
    · refine ⟨by omega, ?_⟩
      rw [hv_eq T_s, hTs_eq, Finset.card_singleton]
      omega
    · intro t ht hvt
      rw [hv_eq t, Finset.card_singleton] at hvt
      rw [hTs_eq, lem_index_0 (k := k) C.connected_toSimpleGraph]
      exact Nat.sInf_le ⟨ht, by omega⟩
  | cons C s' hC hs' ih =>
    intro J_s T_s
    have hnt_s' : ∀ C' ∈ s', Nontrivial ↥C' := fun C' hmem ↦
      hnt C' (Finset.mem_cons_of_mem hmem)
    have hntC : Nontrivial ↥C := hnt C (Finset.mem_cons_self C s')
    obtain ⟨ih_lb, -, ⟨ih_T_ge, ih_T_eq⟩, ih_min⟩ := ih hnt_s'
    let J' := (G.induce {v : V | G.connectedComponentMk v ∈ s'}).edgeIdeal k
    let K := C.toSimpleGraph.edgeIdeal k
    let T' := (∑ C' ∈ s', vStabIndex (C'.toSimpleGraph.edgeIdeal k)) - s'.card + 1
    let t_C := vStabIndex K
    have hJ' : IsMonomialIdeal J' := isMonomialIdeal_edgeIdeal _
    have hJ'ne : J' ≠ ⊤ := SimpleGraph.edgeIdeal_ne_top _ _
    have hJ'bot : J' ≠ ⊥ := by
      rw [ne_eq, SimpleGraph.edgeIdeal_eq_bot_iff]
      exact induce_components_ne_bot hs' hnt_s'
    have hK : IsMonomialIdeal K := isMonomialIdeal_edgeIdeal _
    have hKne : K ≠ ⊤ := SimpleGraph.edgeIdeal_ne_top _ _
    have hCne : C.toSimpleGraph ≠ ⊥ :=
      connected_ne_bot_of_nontrivial C.connected_toSimpleGraph
    have hKbot : K ≠ ⊥ := by
      rw [ne_eq, SimpleGraph.edgeIdeal_eq_bot_iff]
      exact hCne
    have hv_split (t : ℕ) : vNumber (J_s ^ t) = vNumber ((sumLift J' K) ^ t) :=
      vNumber_induce_cons_pow_eq C s' hC t
    obtain ⟨htC_ge, htC_eq⟩ := component_vStabIndex_spec (k := k) C hntC
    have htC_ge' : 1 ≤ t_C := htC_ge
    have htC_eq' : vNumber (K ^ t_C) = 2 * t_C - 1 := htC_eq
    have hcard_s : (Finset.cons C s' hC).card = s'.card + 1 := Finset.card_cons hC
    have hs'_card_ge : 1 ≤ s'.card := Finset.Nonempty.card_pos hs'
    have hsum_ge : s'.card ≤ ∑ C' ∈ s', vStabIndex (C'.toSimpleGraph.edgeIdeal k) :=
      card_le_sum_vStabIndex hnt_s'
    have hTs_eq : T_s = T' + t_C - 1 := by
      dsimp only [T_s, T', t_C, K]
      rw [Finset.sum_cons, hcard_s]
      omega
    have hlb : ∀ t : ℕ, 1 ≤ t → 2 * t + (Finset.cons C s' hC).card - 2 ≤ vNumber (J_s ^ t) := by
      intro t ht
      rw [hv_split t, vNumber_sumLift_pow hJ' hJ'ne hJ'bot hK hKne hKbot ht]
      refine le_csInf ⟨_, 1, le_rfl, ht, rfl⟩ ?_
      rintro _ ⟨k₀, hk₀, hkt, rfl⟩
      have h1 : 2 * k₀ + s'.card - 2 ≤ vNumber (J' ^ k₀) := ih_lb k₀ hk₀
      have h2 : 2 * (t + 1 - k₀) - 1 ≤ vNumber (K ^ (t + 1 - k₀)) :=
        two_mul_sub_one_le_vNumber_edgeIdeal_pow (k := k) hCne (by omega)
      rw [hcard_s]
      omega
    refine ⟨hlb, ?_, ?_, ?_⟩
    · intro t ht hvt
      rw [hv_split t, vNumber_sumLift_pow hJ' hJ'ne hJ'bot hK hKne hKbot ht] at hvt
      let S_t : Set ℕ :=
        {d : ℕ | ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧ d = vNumber (J' ^ k₀) + vNumber (K ^ (t + 1 - k₀))}
      obtain ⟨k₀, hk₀, hkt, hk₀_sum⟩ := Nat.sInf_mem (s := S_t) ⟨_, 1, le_rfl, ht, rfl⟩
      dsimp only [S_t] at hk₀_sum
      rw [hvt] at hk₀_sum
      have h1 : 2 * k₀ + s'.card - 2 ≤ vNumber (J' ^ k₀) := ih_lb k₀ hk₀
      have h2 : 2 * (t + 1 - k₀) - 1 ≤ vNumber (K ^ (t + 1 - k₀)) :=
        two_mul_sub_one_le_vNumber_edgeIdeal_pow (k := k) hCne (by omega)
      have hk₀_eq : vNumber (J' ^ k₀) = 2 * k₀ + s'.card - 2 := by rw [hcard_s] at hk₀_sum; omega
      have hK_eq : vNumber (K ^ (t + 1 - k₀)) = 2 * (t + 1 - k₀) - 1 := by
        rw [hcard_s] at hk₀_sum; omega
      have hK_succ : vNumber (K ^ ((t + 1 - k₀) + 1)) = 2 * ((t + 1 - k₀) + 1) - 1 :=
        vNumber_edgeIdeal_pow_add_one (k := k) C.connected_toSimpleGraph (by omega) hK_eq
      have hub : vNumber (J_s ^ (t + 1)) ≤ 2 * (t + 1) + (Finset.cons C s' hC).card - 2 := by
        rw [hv_split (t + 1), vNumber_sumLift_pow hJ' hJ'ne hJ'bot hK hKne hKbot (by omega)]
        have hle_inf := Nat.sInf_le (s := {d : ℕ | ∃ k₁, 1 ≤ k₁ ∧ k₁ ≤ t + 1 ∧
          d = vNumber (J' ^ k₁) + vNumber (K ^ (t + 1 + 1 - k₁))})
          ⟨k₀, hk₀, by omega, rfl⟩
        rw [show t + 1 + 1 - k₀ = (t + 1 - k₀) + 1 by omega] at hle_inf
        exact le_trans hle_inf (by rw [hcard_s, hk₀_eq, hK_succ]; omega)
      exact le_antisymm hub (hlb (t + 1) (by omega))
    · refine ⟨by rw [hTs_eq]; omega, ?_⟩
      have hTs_ge : 1 ≤ T_s := by rw [hTs_eq]; omega
      have hub : vNumber (J_s ^ T_s) ≤ 2 * T_s + (Finset.cons C s' hC).card - 2 := by
        rw [hv_split T_s, vNumber_sumLift_pow hJ' hJ'ne hJ'bot hK hKne hKbot hTs_ge]
        have hle_inf := Nat.sInf_le (s := {d : ℕ | ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ T_s ∧
          d = vNumber (J' ^ k₀) + vNumber (K ^ (T_s + 1 - k₀))})
          ⟨T', ih_T_ge, by rw [hTs_eq]; omega, rfl⟩
        rw [show T_s + 1 - T' = t_C by rw [hTs_eq]; omega] at hle_inf
        have hJ'T : vNumber (J' ^ T') = 2 * T' + s'.card - 2 := ih_T_eq
        exact le_trans hle_inf (by rw [hJ'T, htC_eq', hcard_s, hTs_eq]; omega)
      exact le_antisymm hub (hlb T_s hTs_ge)
    · intro t ht hvt
      rw [hv_split t, vNumber_sumLift_pow hJ' hJ'ne hJ'bot hK hKne hKbot ht] at hvt
      let S_t : Set ℕ :=
        {d : ℕ | ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧ d = vNumber (J' ^ k₀) + vNumber (K ^ (t + 1 - k₀))}
      obtain ⟨k₀, hk₀, hkt, hk₀_sum⟩ := Nat.sInf_mem (s := S_t) ⟨_, 1, le_rfl, ht, rfl⟩
      dsimp only [S_t] at hk₀_sum
      rw [hvt] at hk₀_sum
      have h1 : 2 * k₀ + s'.card - 2 ≤ vNumber (J' ^ k₀) := ih_lb k₀ hk₀
      have h2 : 2 * (t + 1 - k₀) - 1 ≤ vNumber (K ^ (t + 1 - k₀)) :=
        two_mul_sub_one_le_vNumber_edgeIdeal_pow (k := k) hCne (by omega)
      have hk₀_eq : vNumber (J' ^ k₀) = 2 * k₀ + s'.card - 2 := by rw [hcard_s] at hk₀_sum; omega
      have hK_eq : vNumber (K ^ (t + 1 - k₀)) = 2 * (t + 1 - k₀) - 1 := by
        rw [hcard_s] at hk₀_sum; omega
      have hT'_le : T' ≤ k₀ := ih_min k₀ hk₀ hk₀_eq
      have htC_le : t_C ≤ t + 1 - k₀ := by
        change vStabIndex K ≤ t + 1 - k₀
        rw [lem_index_0 (k := k) C.connected_toSimpleGraph]
        exact Nat.sInf_le ⟨by omega, hK_eq⟩
      rw [hTs_eq]
      omega

private lemma vStabIndex_eq_sInf_of_persistence {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} {c : ℕ} (hc : 1 ≤ c)
    (hex : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ vNumber (I ^ t₀) = 2 * t₀ + c - 2)
    (hpersist : ∀ t : ℕ, 1 ≤ t → vNumber (I ^ t) = 2 * t + c - 2 →
      vNumber (I ^ (t + 1)) = 2 * (t + 1) + c - 2) :
    vStabIndex I = sInf {t : ℕ | 1 ≤ t ∧ vNumber (I ^ t) = 2 * t + c - 2} := by
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ vNumber (I ^ t) = 2 * t + c - 2}
  set t₀ := sInf S
  obtain ⟨ht₀_ge, ht₀_eq⟩ := Nat.sInf_mem (s := S) hex
  have hpow_ge : ∀ t : ℕ, t₀ ≤ t → vNumber (I ^ t) = 2 * t + c - 2 := by
    intro t hle
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction m with
    | zero => simpa using ht₀_eq
    | succ m ih =>
      rw [← Nat.add_assoc]
      exact hpersist (t₀ + m) (by omega) (ih (by omega))
  have hlin : ∀ t : ℕ, t₀ ≤ t → (vNumber (I ^ t) : ℤ) = 2 * t + ((c : ℤ) - 2) := by
    intro t ht
    have hvt := hpow_ge t ht
    have h1 : 1 ≤ t := ht₀_ge.trans ht
    omega
  have hle : vStabIndex I ≤ t₀ := vStabIndex_le_of_linear ht₀_ge hlin
  set t₁ := vStabIndex I
  obtain ⟨ht₁_ge, a, b, hstab⟩ := vStabIndex_spec ⟨t₀, ht₀_ge, 2, (c : ℤ) - 2, hlin⟩
  let tstar := max t₀ t₁
  have h1 := hlin tstar (le_max_left _ _)
  have h2 := hlin (tstar + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hs1 := hstab tstar (le_max_right _ _)
  have hs2 := hstab (tstar + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
  have ha : a = 2 := by
    have htcast : ((tstar + 1 : ℕ) : ℤ) = (tstar : ℤ) + 1 := by push_cast; rfl
    rw [htcast] at h2 hs2
    have hdiff : a - 2 = 0 := by
      calc a - 2 = (a * ((tstar : ℤ) + 1) + b) - (a * (tstar : ℤ) + b) -
          ((2 * ((tstar : ℤ) + 1) + ((c : ℤ) - 2)) -
            (2 * (tstar : ℤ) + ((c : ℤ) - 2))) := by ring
        _ = 0 := by rw [← hs2, ← hs1, ← h2, ← h1]; ring
    linarith
  have hb : b = (c : ℤ) - 2 := by
    rw [ha] at hs1
    linarith [h1, hs1]
  have hvt₁ : vNumber (I ^ t₁) = 2 * t₁ + c - 2 := by
    have h := hstab t₁ le_rfl
    rw [ha, hb] at h
    omega
  exact le_antisymm hle (Nat.sInf_le (s := S) ⟨ht₁_ge, hvt₁⟩)

/-- Uniform lower bound `2 * t + s.card - 2 ≤ vNumber (J_s ^ t)` for the edge ideal of the
subgraph induced on any nonempty finite set `s` of nontrivial connected components. -/
theorem two_mul_add_sub_two_le_vNumber_induce_components {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {s : Finset G.ConnectedComponent} (hs : s.Nonempty)
    (hnt : ∀ C ∈ s, Nontrivial ↥C) {t : ℕ} (ht : 1 ≤ t) :
    2 * t + s.card - 2 ≤
      vNumber ((G.induce {v : V | G.connectedComponentMk v ∈ s}).edgeIdeal k ^ t) :=
  (components_induction_core s hs hnt).1 t ht

/-- Persistence of `vNumber (J_s ^ t) = 2 * t + s.card - 2` for any nonempty finite set `s` of
nontrivial connected components. -/
theorem vNumber_induce_components_pow_add_one {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {s : Finset G.ConnectedComponent} (hs : s.Nonempty)
    (hnt : ∀ C ∈ s, Nontrivial ↥C) {t : ℕ} (ht : 1 ≤ t)
    (hv : vNumber ((G.induce {v : V | G.connectedComponentMk v ∈ s}).edgeIdeal k ^ t) =
      2 * t + s.card - 2) :
    vNumber ((G.induce {v : V | G.connectedComponentMk v ∈ s}).edgeIdeal k ^ (t + 1)) =
      2 * (t + 1) + s.card - 2 :=
  (components_induction_core s hs hnt).2.1 t ht hv

/-- Minimum-occurrence characterization of `vStabIndex` for the edge ideal of the subgraph
induced on a nonempty finite set `s` of nontrivial connected components. -/
theorem vStabIndex_induce_components_eq_sInf {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {s : Finset G.ConnectedComponent} (hs : s.Nonempty)
    (hnt : ∀ C ∈ s, Nontrivial ↥C) :
    vStabIndex ((G.induce {v : V | G.connectedComponentMk v ∈ s}).edgeIdeal k) =
      sInf {t : ℕ | 1 ≤ t ∧
        vNumber ((G.induce {v : V | G.connectedComponentMk v ∈ s}).edgeIdeal k ^ t) =
          2 * t + s.card - 2} := by
  obtain ⟨-, hpers, ⟨hT_ge, hT_eq⟩, -⟩ := components_induction_core (k := k) s hs hnt
  exact vStabIndex_eq_sInf_of_persistence (Finset.Nonempty.card_pos hs) ⟨_, hT_ge, hT_eq⟩ hpers

/-- Component-sum formula for `vStabIndex` on the subgraph induced by any nonempty finite set `s`
of nontrivial connected components. -/
theorem vStabIndex_induce_components_eq_sum {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {s : Finset G.ConnectedComponent} (hs : s.Nonempty)
    (hnt : ∀ C ∈ s, Nontrivial ↥C) :
    vStabIndex ((G.induce {v : V | G.connectedComponentMk v ∈ s}).edgeIdeal k) =
      (∑ C ∈ s, vStabIndex (C.toSimpleGraph.edgeIdeal k)) - s.card + 1 := by
  rw [vStabIndex_induce_components_eq_sInf hs hnt]
  obtain ⟨-, -, ⟨hT_ge, hT_eq⟩, hmin⟩ := components_induction_core (k := k) s hs hnt
  exact le_antisymm (Nat.sInf_le ⟨hT_ge, hT_eq⟩)
    (le_csInf ⟨_, hT_ge, hT_eq⟩ fun t ⟨ht, hvt⟩ ↦ hmin t ht hvt)

/-- **Stabilization index detection (`lem_index_1`)**: for any finite nonempty simple graph `G`
without isolated vertices and `c = componentCount G`, `vStabIndex (G.edgeIdeal k)` equals the
smallest `t ≥ 1` where `vNumber ((G.edgeIdeal k) ^ t) = 2 * t + c - 2`. -/
theorem lem_index_1 {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V} [Nonempty V]
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    vStabIndex (G.edgeIdeal k) =
      sInf {t : ℕ | 1 ≤ t ∧ vNumber ((G.edgeIdeal k) ^ t) = 2 * t + componentCount G - 2} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hs : (Finset.univ : Finset G.ConnectedComponent).Nonempty :=
    ⟨G.connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩
  have hnt : ∀ C ∈ (Finset.univ : Finset G.ConnectedComponent), Nontrivial ↥C :=
    fun C _ ↦ nontrivial_component_of_noIsolated hnoiso C
  have hiso := induceUnivIso G
  have hcard : (Finset.univ : Finset G.ConnectedComponent).card = componentCount G := by
    rw [componentCount_def, Nat.card_eq_fintype_card, Finset.card_univ]
  have hstab := vStabIndex_induce_components_eq_sInf (k := k) hs hnt
  rw [vStabIndex_edgeIdeal_of_iso hiso, hcard] at hstab
  simp_rw [vNumber_edgeIdeal_pow_of_iso hiso] at hstab
  exact hstab

/-- Component-sum formula for `vStabIndex (G.edgeIdeal k)` on finite nonempty graphs without
isolated vertices. -/
theorem vStabIndex_noIsolated_eq {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    [Nonempty V] (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    vStabIndex (G.edgeIdeal k) =
      (∑ᶠ C : G.ConnectedComponent, vStabIndex (C.toSimpleGraph.edgeIdeal k)) -
        componentCount G + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hs : (Finset.univ : Finset G.ConnectedComponent).Nonempty :=
    ⟨G.connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩
  have hnt : ∀ C ∈ (Finset.univ : Finset G.ConnectedComponent), Nontrivial ↥C :=
    fun C _ ↦ nontrivial_component_of_noIsolated hnoiso C
  have hiso := induceUnivIso G
  have hcard : (Finset.univ : Finset G.ConnectedComponent).card = componentCount G := by
    rw [componentCount_def, Nat.card_eq_fintype_card, Finset.card_univ]
  have hsum := vStabIndex_induce_components_eq_sum (k := k) hs hnt
  rw [vStabIndex_edgeIdeal_of_iso hiso, hcard] at hsum
  rwa [finsum_eq_sum_of_fintype]

end ComponentInduction

/-! ### 3. General Disconnected Graph Formula (`thm_discon`) -/

section GeneralTheorem

private lemma forall_mem_iff_of_reachable_of_closed {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S))
    {u v : V} (hreach : G.Reachable u v) : u ∈ S ↔ v ∈ S := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (hclosed _ _ hadj).trans ih

private lemma reachable_induce_of_reachable {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hreach : G.Reachable u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Reachable.refl _
  | @cons u w v hadj _ ih =>
    have hw : w ∈ S := (hclosed u w hadj).mp hu
    exact (Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨w, hw⟩ from hadj)).trans (ih hw hv)

private lemma reachable_of_reachable_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : S} (hreach : (G.induce S).Reachable x y) : G.Reachable x.1 y.1 := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (Adj.reachable (show G.Adj _ _ from hadj)).trans ih

private def edgeComponentIso {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) (x₀ : S) :
    ((G.induce S).connectedComponentMk x₀).toSimpleGraph ≃g
      (G.connectedComponentMk x₀.1).toSimpleGraph where
  toFun p := ⟨p.1.1, by
    have hp := (((G.induce S).connectedComponentMk x₀).mem_supp_iff p.1).mp p.2
    exact ((G.connectedComponentMk x₀.1).mem_supp_iff p.1.1).mpr
      (ConnectedComponent.sound (reachable_of_reachable_induce (ConnectedComponent.eq.mp hp)))⟩
  invFun q := ⟨⟨q.1, by
    have hreach : G.Reachable x₀.1 q.1 := ConnectedComponent.eq.mp
      (((G.connectedComponentMk x₀.1).mem_supp_iff q.1).mp q.2).symm
    exact (forall_mem_iff_of_reachable_of_closed hclosed hreach).mp x₀.2⟩, by
    have hq := ((G.connectedComponentMk x₀.1).mem_supp_iff q.1).mp q.2
    have hreach : G.Reachable q.1 x₀.1 := ConnectedComponent.eq.mp hq
    exact (((G.induce S).connectedComponentMk x₀).mem_supp_iff _).mpr
      (ConnectedComponent.sound (reachable_induce_of_reachable hclosed _ x₀.2 hreach))⟩
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  map_rel_iff' := (Iff.rfl)

/-- **Disconnected graph stabilization index (`thm_discon`)**: for any finite simple graph `G`
over a field `k`, `vStabIndex (G.edgeIdeal k)` equals
`(∑ᶠ C, vStabIndex (C.toSimpleGraph.edgeIdeal k)) - componentCount G + 1`. -/
theorem thm_discon {V k : Type*} [Finite V] [Field k] (G : SimpleGraph V) :
    vStabIndex (G.edgeIdeal k) =
      (∑ᶠ C : G.ConnectedComponent, vStabIndex (C.toSimpleGraph.edgeIdeal k)) -
        componentCount G + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let S_edge : Set V := {v : V | ∃ w : V, G.Adj v w}
  by_cases hne : S_edge.Nonempty
  · have hclosed : ∀ u v : V, G.Adj u v → (u ∈ S_edge ↔ v ∈ S_edge) :=
      fun u v hadj ↦ ⟨fun _ ↦ ⟨u, hadj.symm⟩, fun _ ↦ ⟨v, hadj⟩⟩
    let G_edge := G.induce S_edge
    have : Nonempty S_edge := hne.to_subtype
    have hnoiso : ∀ u : S_edge, ∃ w : S_edge, G_edge.Adj u w := by
      rintro ⟨u, hu⟩
      obtain ⟨w, huw⟩ := hu
      exact ⟨⟨w, ⟨u, huw.symm⟩⟩, huw⟩
    have hiso_bot : G.induce S_edgeᶜ = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.bot_adj,
        iff_false]
      intro hadj
      exact hu ⟨v, hadj⟩
    have hstab_split : vStabIndex (G.edgeIdeal k) = vStabIndex (G_edge.edgeIdeal k) := by
      rw [vStabIndex_edgeIdeal_eq_sumLift hclosed, hiso_bot, SimpleGraph.edgeIdeal_bot]
      exact vStabIndex_sumLift_bot_right (isMonomialIdeal_edgeIdeal G_edge)
        (SimpleGraph.edgeIdeal_ne_top k G_edge)
    rw [hstab_split, vStabIndex_noIsolated_eq hnoiso]
    let s_edge : Finset G.ConnectedComponent :=
      Finset.univ.filter fun C ↦ ∃ v ∈ C.supp, v ∈ S_edge
    let s_iso : Finset G.ConnectedComponent :=
      Finset.univ.filter fun C ↦ ¬ ∃ v ∈ C.supp, v ∈ S_edge
    let toComp : G_edge.ConnectedComponent → G.ConnectedComponent :=
      ConnectedComponent.lift (fun x : S_edge ↦ G.connectedComponentMk x.1) fun x y p _ ↦
        ConnectedComponent.sound (reachable_of_reachable_induce p.reachable)
    have htoComp_mem : ∀ C' : G_edge.ConnectedComponent, toComp C' ∈ s_edge := by
      intro C'
      induction C' using ConnectedComponent.ind with
      | _ x₀ =>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀.1,
          ((G.connectedComponentMk x₀.1).mem_supp_iff x₀.1).mpr rfl, x₀.2⟩
    have htoComp_inj : ∀ C₁' ∈ (Finset.univ : Finset G_edge.ConnectedComponent),
        ∀ C₂' ∈ (Finset.univ : Finset G_edge.ConnectedComponent),
        toComp C₁' = toComp C₂' → C₁' = C₂' := by
      intro C₁' _ C₂' _ heq
      induction C₁' using ConnectedComponent.ind with
      | _ x₁ =>
        induction C₂' using ConnectedComponent.ind with
        | _ x₂ =>
          exact ConnectedComponent.sound
            (reachable_induce_of_reachable hclosed x₁.2 x₂.2 (ConnectedComponent.eq.mp heq))
    have htoComp_surj : ∀ C ∈ s_edge,
        ∃ C', ∃ (_ : C' ∈ (Finset.univ : Finset G_edge.ConnectedComponent)),
          toComp C' = C := by
      intro C hC
      obtain ⟨-, v, hvC, hvS⟩ := Finset.mem_filter.mp hC
      exact ⟨G_edge.connectedComponentMk ⟨v, hvS⟩, Finset.mem_univ _,
        (C.mem_supp_iff v).mp hvC⟩
    have hcomp_sum : (∑ᶠ C' : G_edge.ConnectedComponent,
          vStabIndex (C'.toSimpleGraph.edgeIdeal k)) =
        ∑ C ∈ s_edge, vStabIndex (C.toSimpleGraph.edgeIdeal k) := by
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_bij (fun C' _ ↦ toComp C') (fun C' _ ↦ htoComp_mem C')
        htoComp_inj htoComp_surj fun C' _ ↦ ?_
      induction C' using ConnectedComponent.ind with
      | _ x₀ =>
        exact vStabIndex_edgeIdeal_of_iso (edgeComponentIso hclosed x₀)
    have hcomp_card : componentCount G_edge = s_edge.card := by
      rw [componentCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Finset.card_bij (fun C' _ ↦ toComp C') (fun C' _ ↦ htoComp_mem C')
        htoComp_inj htoComp_surj
    have hdisj : Disjoint s_edge s_iso := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have huniv : s_edge ∪ s_iso = Finset.univ := by
      ext C
      simp only [s_edge, s_iso, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        em]
    have hiso_sum : ∑ C ∈ s_iso, vStabIndex (C.toSimpleGraph.edgeIdeal k) = s_iso.card := by
      calc ∑ C ∈ s_iso, vStabIndex (C.toSimpleGraph.edgeIdeal k)
          = ∑ _C ∈ s_iso, 1 := Finset.sum_congr rfl fun C hC ↦ by
            have hno : ¬ ∃ v ∈ C.supp, v ∈ S_edge := (Finset.mem_filter.mp hC).2
            have hCbot : C.toSimpleGraph = ⊥ := by
              ext ⟨u, hu⟩ ⟨v, hv⟩
              simp only [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.bot_adj,
                iff_false]
              intro hadj
              exact hno ⟨u, hu, v, hadj⟩
            rw [hCbot, SimpleGraph.edgeIdeal_bot, vStabIndex_bot]
        _ = s_iso.card := by simp
    have hG_card : componentCount G = s_edge.card + s_iso.card := by
      rw [componentCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ, ← huniv,
        Finset.card_union_of_disjoint hdisj]
    have hG_sum : (∑ᶠ C : G.ConnectedComponent, vStabIndex (C.toSimpleGraph.edgeIdeal k)) =
        (∑ C ∈ s_edge, vStabIndex (C.toSimpleGraph.edgeIdeal k)) + s_iso.card := by
      rw [finsum_eq_sum_of_fintype, ← huniv, Finset.sum_union hdisj, hiso_sum]
    rw [hcomp_sum, hcomp_card, hG_sum, hG_card, Nat.add_sub_add_right]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hGbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hu : u ∈ S_edge := ⟨v, hadj⟩
      rw [hne] at hu
      exact hu
    have hLHS : vStabIndex (G.edgeIdeal k) = 1 := by
      rw [hGbot, SimpleGraph.edgeIdeal_bot, vStabIndex_bot]
    have hsum : (∑ᶠ C : G.ConnectedComponent, vStabIndex (C.toSimpleGraph.edgeIdeal k)) =
        componentCount G := by
      rw [finsum_eq_sum_of_fintype, componentCount_def, Nat.card_eq_fintype_card,
        ← Finset.card_univ]
      calc ∑ C : G.ConnectedComponent, vStabIndex (C.toSimpleGraph.edgeIdeal k)
          = ∑ _C : G.ConnectedComponent, 1 := Finset.sum_congr rfl fun C _ ↦ by
            have hCbot : C.toSimpleGraph = ⊥ := by
              ext ⟨u, _⟩ ⟨v, _⟩
              simp only [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.bot_adj,
                iff_false]
              intro hadj
              exact (SimpleGraph.bot_adj u v).mp (hGbot ▸ hadj)
            rw [hCbot, SimpleGraph.edgeIdeal_bot, vStabIndex_bot]
        _ = (Finset.univ : Finset G.ConnectedComponent).card := by simp
    rw [hLHS, hsum, Nat.sub_self, zero_add]

end GeneralTheorem

end Papers.arxiv_2609_09632
