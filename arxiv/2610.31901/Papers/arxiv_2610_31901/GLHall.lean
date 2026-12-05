module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.CapacityHall
public import Papers.arxiv_2610_31901.EarInvariants
public import Papers.arxiv_2610_31901.IntegralGap

import Mathlib.Data.Finset.Card

/-!
# Isomorphism Transport for Maximal-Ideal Indices and Strict Hall for `G_L` (`arXiv:2610.31901`)

This module provides graph-isomorphism invariance for `ordinaryMaximalIndex` and
`integralMaximalIndex`, maximal-ideal colon helpers, and the strict Hall condition
(`lem_GLhall`) for the two-triangle-path family `graphGL L` from Section 3
of Chau–Hà–Vu (*Associated primes and v-numbers of integral closures of powers of edge ideals*,
`arXiv:2610.31901`).

## Main declarations

- `ordinaryMaximalIndex_eq_of_iso`, `integralMaximalIndex_eq_of_iso`: isomorphism invariance of
  maximal-ideal appearance indices.
- `monomial_notMem_of_colon_eq_gl`, `mul_X_mem_of_colon_eq_gl`,
  `colon_monomial_eq_idealOfVars_gl`, `mem_associatedPrimes_of_colon_eq_gl`: maximal-ideal colon
  witness helpers.
- `lem_GLhall`: strict Hall condition `|N_{G_L}(U)| > |U|` for every
  `L ≥ 1` and nonempty independent set `U`, plus `|N_{G_L}(U)| ≥ |U| + 2` whenever `v_0 ∈ U`.

## Source correspondence

Formalizes Section 3 (`VnumberIntegralClosures.tex:465-487`) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):
- `\label{lem:GLhall}` (`465-487`): `lem_GLhall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Isomorphism Transport and Maximal-Ideal Colon Helpers -/

section IndexTransport

private lemma map_symm_map_ideal_gl {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (I : Ideal R₁) : (I.map φ.toRingHom).map φ.symm.toRingHom = I := by
  rw [Ideal.map_map, show φ.symm.toRingHom.comp φ.toRingHom = RingHom.id R₁ from
    RingHom.ext fun p ↦ by simp, Ideal.map_id]

private lemma associatedPrimes_map_equiv_mp_gl {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] (φ : R₁ ≃+* R₂) {I P : Ideal R₁}
    (hP : P ∈ associatedPrimes R₁ (R₁ ⧸ I)) :
    P.map φ.toRingHom ∈ associatedPrimes R₂ (R₂ ⧸ I.map φ.toRingHom) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff] at hP ⊢
  obtain ⟨hPp, f, hf⟩ := hP
  have hI : I.map φ.toRingHom = I.comap φ.symm.toRingHom := (Ideal.comap_symm φ).symm
  have hPm : P.map φ.toRingHom = P.comap φ.symm.toRingHom := (Ideal.comap_symm φ).symm
  refine ⟨hPm ▸ hPp.comap φ.symm.toRingHom, φ f, ?_⟩
  ext r
  rw [hI, hPm, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_comap, Ideal.mem_comap,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_mul, φ.symm_apply_apply,
    hf, Submodule.mem_colon_singleton, smul_eq_mul]

private lemma associatedPrimes_map_equiv_gl {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] (φ : R₁ ≃+* R₂) (I P : Ideal R₁) :
    P ∈ associatedPrimes R₁ (R₁ ⧸ I) ↔
      P.map φ.toRingHom ∈ associatedPrimes R₂ (R₂ ⧸ I.map φ.toRingHom) := by
  refine ⟨associatedPrimes_map_equiv_mp_gl φ, fun h ↦ ?_⟩
  have hb := associatedPrimes_map_equiv_mp_gl φ.symm h
  rwa [map_symm_map_ideal_gl, map_symm_map_ideal_gl] at hb

private lemma map_renameEquiv_idealOfVars_gl {V W k : Type*} [CommRing k] (e : V ≃ W) :
    (idealOfVars V k).map (renameEquiv k e).toRingEquiv.toRingHom = idealOfVars W k := by
  rw [← coordVarIdeal_univ, ← coordVarIdeal_univ, coordVarIdeal_def, coordVarIdeal_def,
    Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_univ, true_and, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, renameEquiv_apply]
  exact ⟨by rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨e v, (rename_X e v).symm⟩,
    by rintro ⟨w, rfl⟩; exact ⟨X (e.symm w), ⟨e.symm w, rfl⟩, by simp⟩⟩

private lemma map_renameEquiv_edgeIdeal_gl {V W k : Type*} [CommRing k]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G.edgeIdeal k).map (renameEquiv k e.toEquiv).toRingEquiv.toRingHom = H.edgeIdeal k := by
  rw [edgeIdeal_def, edgeIdeal_def, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, renameEquiv_apply]
  exact ⟨by rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
            exact ⟨e u, e v, e.map_rel_iff.mpr huv, by simp [map_mul, rename_X]⟩,
    by rintro ⟨u, v, huv, rfl⟩
       exact ⟨X (e.symm u) * X (e.symm v),
         ⟨e.symm u, e.symm v, e.symm.map_rel_iff.mpr huv, rfl⟩,
         by simp [map_mul, rename_X]⟩⟩

/-- Graph isomorphism preserves `ordinaryMaximalIndex`. -/
theorem ordinaryMaximalIndex_eq_of_iso {V W k : Type*} [Field k] [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ordinaryMaximalIndex (k := k) G = ordinaryMaximalIndex (k := k) H := by
  rw [ordinaryMaximalIndex_def, ordinaryMaximalIndex_def]; congr 1; ext t
  refine and_congr_right fun _ ↦ ?_
  have h := associatedPrimes_map_equiv_gl (renameEquiv k e.toEquiv).toRingEquiv
    (G.edgeIdeal k ^ t) (idealOfVars V k)
  rwa [map_renameEquiv_idealOfVars_gl e.toEquiv, Ideal.map_pow,
    map_renameEquiv_edgeIdeal_gl e] at h

/-- Graph isomorphism preserves `integralMaximalIndex`. -/
theorem integralMaximalIndex_eq_of_iso {V W k : Type*} [Field k] [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    integralMaximalIndex (k := k) G = integralMaximalIndex (k := k) H := by
  rw [integralMaximalIndex_def, integralMaximalIndex_def]; congr 1; ext t
  refine and_congr_right fun _ ↦ ?_
  let φ := (renameEquiv k e.toEquiv).toRingEquiv
  have h := associatedPrimes_map_equiv_gl φ
    (G.edgeIdeal k ^ t).integralClosureIdeal (idealOfVars V k)
  have hId : (idealOfVars V k).map φ.toRingHom = idealOfVars W k :=
    map_renameEquiv_idealOfVars_gl e.toEquiv
  have hJ : (G.edgeIdeal k ^ t).integralClosureIdeal.map φ.toRingHom =
      (H.edgeIdeal k ^ t).integralClosureIdeal :=
    (Ideal.integralClosureIdeal_map φ (G.edgeIdeal k ^ t)).symm.trans
      (congrArg Ideal.integralClosureIdeal
        ((Ideal.map_pow _ _ t).trans (congrArg (· ^ t) (map_renameEquiv_edgeIdeal_gl e))))
  rwa [hId, hJ] at h

/-- If `I.colon {monomial a 1} = idealOfVars V k`, then `monomial a 1 ∉ I`. -/
theorem monomial_notMem_of_colon_eq_gl {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    monomial a (1 : k) ∉ I := by
  intro hmem
  apply (isPrime_idealOfVars V k).ne_top
  rw [← hcol, eq_top_iff]
  intro r _
  exact Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul]; exact I.mul_mem_left r hmem)

/-- If `I.colon {monomial a 1} = idealOfVars V k`, then `monomial (a + single w 1) 1 ∈ I`. -/
theorem mul_X_mem_of_colon_eq_gl {V k : Type*} [CommRing k]
    {I : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) (w : V) :
    monomial (a + Finsupp.single w 1) (1 : k) ∈ I := by
  have hw : (X w : MvPolynomial V k) ∈ idealOfVars V k := by
    rw [← coordVarIdeal_univ, coordVarIdeal_def]; exact Ideal.subset_span ⟨w, Set.mem_univ w, rfl⟩
  rwa [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
    add_comm] at hw

/-- Characterization of `I.colon {monomial a 1} = idealOfVars V k` for a monomial ideal `I`. -/
theorem colon_monomial_eq_idealOfVars_gl {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (hnot : monomial a (1 : k) ∉ I)
    (hmul : ∀ w : V, monomial (a + Finsupp.single w 1) (1 : k) ∈ I) :
    I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [← coordVarIdeal_univ, mem_coordVarIdeal_iff]
    intro m hm
    have hm_mem := (hI.isMonomialIdeal_colon_singleton_monomial a).mem_iff.mp hp m hm
    by_contra! hm0
    have hmz : m = 0 := Finsupp.ext fun i ↦ hm0 i (Set.mem_univ i)
    rw [hmz, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, zero_add,
      one_mul] at hm_mem
    exact hnot hm_mem
  · rw [← coordVarIdeal_univ, coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨w, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul, add_comm]
    exact hmul w

/-- If `I.colon {monomial a 1} = idealOfVars V k`, then `idealOfVars V k ∈ Ass(S ⧸ I)`. -/
theorem mem_associatedPrimes_of_colon_eq_gl {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff]
  exact ⟨isPrime_idealOfVars V k, monomial a 1, hcol.symm⟩

end IndexTransport

/-! ### 2. Strict Hall Condition for `G_L` -/

section GLHall

private def glEquivLocal (L : ℕ) : GLVert L ≃ Fin (L + 1) ⊕ Fin 2 ⊕ Fin 2 where
  toFun
    | .path i => .inl i
    | .leftOuter j => .inr (.inl j)
    | .rightOuter j => .inr (.inr j)
  invFun
    | .inl i => .path i
    | .inr (.inl j) => .leftOuter j
    | .inr (.inr j) => .rightOuter j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | j | j <;> rfl

private lemma card_glVert_finset {L : ℕ} (X : Finset (GLVert L)) :
    X.card = (Finset.univ.filter fun i : Fin (L + 1) ↦ GLVert.path i ∈ X).card +
      (Finset.univ.filter fun j : Fin 2 ↦ GLVert.leftOuter j ∈ X).card +
      (Finset.univ.filter fun j : Fin 2 ↦ GLVert.rightOuter j ∈ X).card := by
  classical
  have hsum : X.card = ∑ x : GLVert L, if x ∈ X then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext; simp
  rw [hsum, Fintype.sum_equiv (glEquivLocal L)
    (fun x ↦ if x ∈ X then 1 else 0)
    (fun y ↦ if (glEquivLocal L).symm y ∈ X then 1 else 0) (fun _ ↦ by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  congr 1
  · congr 1
    · rw [Finset.card_filter]; rfl
    · rw [Finset.card_filter]; rfl
  · rw [Finset.card_filter]; rfl

private lemma path_neighbor_bound {L : ℕ} {A : Finset (Fin (L + 1))} (hAne : A.Nonempty)
    (_hAind : ∀ i ∈ A, ∀ j ∈ A, ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) :
    (if (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ∈ A then A.card - 1 else A.card) +
        (if (0 : Fin (L + 1)) ∉ A then 1 else 0) ≤
      (Finset.univ.filter fun j : Fin (L + 1) ↦
        ∃ i ∈ A, i.1 + 1 = j.1 ∨ j.1 + 1 = i.1).card := by
  classical
  let N := Finset.univ.filter fun j : Fin (L + 1) ↦ ∃ i ∈ A, i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  let A_lt := A.filter fun i : Fin (L + 1) ↦ i.1 < L
  let stepR : Fin (L + 1) → Fin (L + 1) := fun i ↦ ⟨(i.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩
  let R := A_lt.image stepR
  have hR_sub : R ⊆ N := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hiA := (Finset.mem_filter.mp hi).1
    have hilt := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiA, Or.inl ?_⟩
    exact (Nat.mod_eq_of_lt (by omega : i.1 + 1 < L + 1)).symm
  have hR_inj : Set.InjOn stepR A_lt := fun i₁ h₁ i₂ h₂ heq ↦ by
    have hlt1 := (Finset.mem_filter.mp h₁).2
    have hlt2 := (Finset.mem_filter.mp h₂).2
    have hv := congrArg Fin.val heq
    dsimp only [stepR] at hv
    rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 1 < L + 1),
      Nat.mod_eq_of_lt (by omega : i₂.1 + 1 < L + 1)] at hv
    exact Fin.ext (by omega)
  have hR_card : R.card = A_lt.card := Finset.card_image_of_injOn hR_inj
  have hAlt_card : A_lt.card =
      if (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ∈ A then A.card - 1 else A.card := by
    have hfilt : A_lt = A.erase ⟨L, Nat.lt_succ_self L⟩ := by
      ext i
      simp only [A_lt, Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff]
      exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨by omega, hi⟩, fun ⟨hne, hi⟩ ↦ ⟨hi, by omega⟩⟩
    rw [hfilt]
    by_cases hLmem : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ∈ A
    · rw [ite_eq_left hLmem, Finset.card_erase_of_mem hLmem]
    · rw [ite_eq_right hLmem, Finset.erase_eq_of_notMem hLmem]
  by_cases h0 : (0 : Fin (L + 1)) ∈ A
  · rw [ite_eq_right (not_not.mpr h0), add_zero, ← hAlt_card, ← hR_card]
    exact Finset.card_le_card hR_sub
  · rw [ite_eq_left h0, ← hAlt_card]
    let m := A.min' hAne
    have hm_mem : m ∈ A := Finset.min'_mem A hAne
    have hm_pos : 0 < m.1 := by
      by_contra! hm0
      exact h0 ((Fin.ext (by simp only [Fin.val_zero]; omega) : m = 0) ▸ hm_mem)
    let mp : Fin (L + 1) := ⟨m.1 - 1, by omega⟩
    have hmp_N : mp ∈ N :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm_mem, Or.inr (by dsimp [mp]; omega)⟩
    have hmp_notR : mp ∉ R := fun hmem ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
      have hiA := (Finset.mem_filter.mp hi).1
      have hilt := (Finset.mem_filter.mp hi).2
      have hv := congrArg Fin.val heq
      dsimp only [stepR, mp] at hv
      rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < L + 1)] at hv
      have hle : m ≤ i := Finset.min'_le A i hiA
      have : i.1 < m.1 := by omega
      exact absurd hle (not_le.mpr this)
    have hsub : insert mp R ⊆ N := Finset.insert_subset_iff.mpr ⟨hmp_N, hR_sub⟩
    calc A_lt.card + 1 = R.card + 1 := by rw [hR_card]
      _ = (insert mp R).card := (Finset.card_insert_of_notMem hmp_notR).symm
      _ ≤ N.card := Finset.card_le_card hsub
      _ = _ := rfl

/-- **Strict Hall criterion for `G_L`**:
for every `L ≥ 1` and every nonempty independent set `U ⊆ V(G_L)`,
`U.ncard < ((graphGL L).setNeighborSet U).ncard`, and if `path 0 ∈ U` then
`U.ncard + 2 ≤ ((graphGL L).setNeighborSet U).ncard`. -/
theorem lem_GLhall {L : ℕ} (hL : 1 ≤ L) {U : Set (GLVert L)}
    (hUne : U.Nonempty) (hUind : (graphGL L).IsIndepSet U) :
    U.ncard < ((graphGL L).setNeighborSet U).ncard ∧
      (GLVert.path 0 ∈ U → U.ncard + 2 ≤ ((graphGL L).setNeighborSet U).ncard) := by
  classical
  let Uf : Finset (GLVert L) := U.toFinite.toFinset
  let Nf : Finset (GLVert L) := (graphGL L).finsetNeighborFinset Uf
  have hU_eq : U.ncard = Uf.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [Uf]
  have hN_eq : ((graphGL L).setNeighborSet U).ncard = Nf.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [Nf, Uf]
  let A : Finset (Fin (L + 1)) := Finset.univ.filter fun i ↦ GLVert.path i ∈ Uf
  let O₀ : Finset (Fin 2) := Finset.univ.filter fun j ↦ GLVert.leftOuter j ∈ Uf
  let O_L : Finset (Fin 2) := Finset.univ.filter fun j ↦ GLVert.rightOuter j ∈ Uf
  let NA : Finset (Fin (L + 1)) := Finset.univ.filter fun i ↦ GLVert.path i ∈ Nf
  let NO₀ : Finset (Fin 2) := Finset.univ.filter fun j ↦ GLVert.leftOuter j ∈ Nf
  let NO_L : Finset (Fin 2) := Finset.univ.filter fun j ↦ GLVert.rightOuter j ∈ Nf
  have hUcard : Uf.card = A.card + O₀.card + O_L.card := card_glVert_finset Uf
  have hNcard : Nf.card = NA.card + NO₀.card + NO_L.card := card_glVert_finset Nf
  have hO₀_le : O₀.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h₁ j₂ h₂ ↦ by
    by_contra hne
    exact hUind (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp h₁).2)
      (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp h₂).2)
      (by simp [hne]) (by simp [hne])
  have hOL_le : O_L.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h₁ j₂ h₂ ↦ by
    by_contra hne
    exact hUind (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp h₁).2)
      (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp h₂).2)
      (by simp [hne]) (by simp [hne])
  have hNO₀_ge : (0 : Fin (L + 1)) ∈ A → O₀.card = 0 ∧ NO₀.card = 2 := by
    intro h0
    have h0U : GLVert.path 0 ∈ U := U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp h0).2
    have hO₀0 : O₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hUind h0U (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp hj).2)
        (by simp) (by simp)
    have hNO₀2 : NO₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, ((graphGL L).mem_finsetNeighborFinset _ _).mpr
        ⟨GLVert.path 0, (Finset.mem_filter.mp h0).2, by simp⟩⟩
    simp [hO₀0, hNO₀2]
  have hNO₀_ge' : O₀.card ≤ NO₀.card := by
    by_cases hne : O₀.Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hj' : 1 - j ∈ NO₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((graphGL L).mem_finsetNeighborFinset _ _).mpr ⟨.leftOuter j, (Finset.mem_filter.mp hj).2,
          by fin_cases j <;> simp⟩⟩
      exact hO₀_le.trans (Finset.card_pos.mpr ⟨1 - j, hj'⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  let vL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have hNOL_ge : vL ∈ A → O_L.card = 0 ∧ NO_L.card = 2 := by
    intro hLv
    have hLU : GLVert.path vL ∈ U := U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp hLv).2
    have hOL0 : O_L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hUind hLU (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp hj).2)
        (by simp) (by simp [vL])
    have hNOL2 : NO_L = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, ((graphGL L).mem_finsetNeighborFinset _ _).mpr
        ⟨GLVert.path vL, (Finset.mem_filter.mp hLv).2, by simp [vL]⟩⟩
    simp [hOL0, hNOL2]
  have hNOL_ge' : O_L.card ≤ NO_L.card := by
    by_cases hne : O_L.Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hj' : 1 - j ∈ NO_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((graphGL L).mem_finsetNeighborFinset _ _).mpr ⟨.rightOuter j, (Finset.mem_filter.mp hj).2,
          by fin_cases j <;> simp⟩⟩
      exact hOL_le.trans (Finset.card_pos.mpr ⟨1 - j, hj'⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  rw [hU_eq, hN_eq, hUcard, hNcard]
  by_cases hAne : A.Nonempty
  · have hAind : ∀ i ∈ A, ∀ j ∈ A, ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := fun i hi j hj had ↦ by
      have hne : GLVert.path i ≠ GLVert.path j := by
        intro heq; have hv := congrArg Fin.val (GLVert.path.inj heq); omega
      exact hUind (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp hi).2)
        (U.toFinite.mem_toFinset.mp (Finset.mem_filter.mp hj).2) hne
        ((graphGL_adj_path_path L i j).mpr had)
    have hNA_sub : Finset.univ.filter (fun j : Fin (L + 1) ↦
        ∃ i ∈ A, i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ⊆ NA := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ((graphGL L).mem_finsetNeighborFinset _ _).mpr
        ⟨.path i, (Finset.mem_filter.mp hi).2, (graphGL_adj_path_path L i j).mpr hij⟩⟩
    have hpath : (if vL ∈ A then A.card - 1 else A.card) +
        (if (0 : Fin (L + 1)) ∉ A then 1 else 0) ≤ NA.card :=
      (path_neighbor_bound hAne hAind).trans (Finset.card_le_card hNA_sub)
    refine ⟨?_, fun h0U ↦ ?_⟩
    · by_cases h0 : (0 : Fin (L + 1)) ∈ A <;> by_cases hLv : vL ∈ A
      · obtain ⟨hO0, hNO0⟩ := hNO₀_ge h0
        obtain ⟨hOL, hNOL⟩ := hNOL_ge hLv
        simp only [h0, hLv, ↓reduceIte, not_true_eq_false, add_zero] at hpath
        omega
      · obtain ⟨hO0, hNO0⟩ := hNO₀_ge h0
        simp only [h0, hLv, ↓reduceIte, not_true_eq_false, add_zero] at hpath
        omega
      · obtain ⟨hOL, hNOL⟩ := hNOL_ge hLv
        simp only [h0, hLv, ↓reduceIte, not_false_eq_true] at hpath
        omega
      · simp only [h0, hLv, ↓reduceIte, not_false_eq_true] at hpath
        omega
    · have h0 : (0 : Fin (L + 1)) ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, U.toFinite.mem_toFinset.mpr h0U⟩
      obtain ⟨hO0, hNO0⟩ := hNO₀_ge h0
      by_cases hLv : vL ∈ A
      · obtain ⟨hOL, hNOL⟩ := hNOL_ge hLv
        simp only [h0, hLv, ↓reduceIte, not_true_eq_false, add_zero] at hpath
        omega
      · simp only [h0, hLv, ↓reduceIte, not_true_eq_false, add_zero] at hpath
        omega
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hne_0 : (0 : Fin (L + 1)) ≠ vL := fun h ↦ by
      have hv := congrArg Fin.val h; simp [vL] at hv; omega
    have hNA_ge : O₀.card + O_L.card ≤ NA.card := by
      have h0_sub : (if O₀.Nonempty then {(0 : Fin (L + 1))} else ∅) ⊆ NA := by
        split_ifs with hne
        · obtain ⟨j, hj⟩ := hne
          rw [Finset.singleton_subset_iff]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((graphGL L).mem_finsetNeighborFinset _ _).mpr
              ⟨.leftOuter j, (Finset.mem_filter.mp hj).2, by simp⟩⟩
        · exact Finset.empty_subset _
      have hL_sub : (if O_L.Nonempty then {vL} else ∅) ⊆ NA := by
        split_ifs with hne
        · obtain ⟨j, hj⟩ := hne
          rw [Finset.singleton_subset_iff]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((graphGL L).mem_finsetNeighborFinset _ _).mpr
              ⟨.rightOuter j, (Finset.mem_filter.mp hj).2, by simp [vL]⟩⟩
        · exact Finset.empty_subset _
      have hdisj : Disjoint (if O₀.Nonempty then ({(0 : Fin (L + 1))} : Finset _) else ∅)
          (if O_L.Nonempty then {vL} else ∅) := by
        split_ifs <;> simp [hne_0]
      have hcup := Finset.card_le_card (Finset.union_subset h0_sub hL_sub)
      rw [Finset.card_union_of_disjoint hdisj] at hcup
      have hc1 : O₀.card ≤ if O₀.Nonempty then 1 else 0 := by
        split_ifs with hne
        · exact hO₀_le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      have hc2 : O_L.card ≤ if O_L.Nonempty then 1 else 0 := by
        split_ifs with hne
        · exact hOL_le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      have hcup' : (if O₀.Nonempty then 1 else 0) + (if O_L.Nonempty then 1 else 0) ≤ NA.card := by
        by_cases h1 : O₀.Nonempty <;> by_cases h2 : O_L.Nonempty <;>
          simp only [h1, h2, ↓reduceIte, Finset.card_singleton, Finset.card_empty] at hcup ⊢ <;>
          exact hcup
      omega
    have hpos : 1 ≤ Uf.card := Finset.card_pos.mpr
      ⟨hUne.some, U.toFinite.mem_toFinset.mpr hUne.some_mem⟩
    rw [hA0, Finset.card_empty] at hUcard ⊢
    refine ⟨by omega, fun h0U ↦ ?_⟩
    exfalso
    have : (0 : Fin (L + 1)) ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, U.toFinite.mem_toFinset.mpr h0U⟩
    rw [hA0] at this; exact Finset.notMem_empty _ this

end GLHall

end Papers.arxiv_2610_31901
