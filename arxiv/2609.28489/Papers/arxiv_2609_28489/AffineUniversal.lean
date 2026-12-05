module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Projective blowups: a formal
   and multicentered proof", arXiv:2609.28489, https://arxiv.org/abs/2609.28489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28489.AffineBlowup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Universal Property and Open Base Change of the Affine Multicentered Blowup

Formalization of affine uniqueness (`projBlowup_unicity_affine`, §4.2 `prop:aff-uniq`), affine
existence (`projBlowup_existence_affine`, §4.3 `prop:aff-exist`), the universal property of `BlMu`
and its packaging as `ConceptualBlowup` (`projBlowup_univProp_affine`, `blMuConceptualBlowup`,
§4.4 `thm:aff-main`), and base change of `BlMu` along affine open immersions
(`baseChange_blMu_open`, `baseChangeBlMuOpenIso`, `baseChange_blMu_open_over`, §4.5 `prop:bc`),
proved under standard Lean axioms.

## Main declarations

* `projBlowup_unicity_affine`, `blMu_hom_ext_of_comp`: uniqueness of morphisms to `BlMu L` over
  `Spec A` from schemes on which `L` becomes Cartier (§4.2 `prop:aff-uniq`).
* `projBlowup_existence_affine`: existence of morphisms to `BlMu L` over `Spec A` from schemes on
  which `L` becomes Cartier (§4.3 `prop:aff-exist`).
* `projBlowup_univProp_affine`, `existsUnique_blMu_hom_of_comp`, `blMuLift`, `blMuLift_over`,
  `blMuLift_isOver`, `blMuLift_unique`: unique existence and universal lift to `BlMu L`.
* `ConceptualBlowup`, `blMuConceptualBlowup`: terminal-object package for blowups along centres and
  its affine realization on `BlMu L` (§4.4 `thm:aff-main`).
* `baseChangeBlMuOpenIso`, `baseChange_blMu_open`, `baseChange_blMu_open_over`: canonical unique
  base-change isomorphism of `BlMu L` along open immersions `Spec B ⟶ Spec A` (§4.5 `prop:bc`).

## Source correspondence

* `blowups.tex` (`arXiv:2609.28489`):
  `ssec:aff-uniq` (`prop:aff-uniq`), `ssec:aff-exist` (`prop:aff-exist`),
  `thm:aff-main`, `ssec:bc` (`prop:bc`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28489

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GradedRing HomogeneousSubmonoid
  Ideal multiReesAlgebra

universe u v w

/-! ### 1. Affine uniqueness (§4.2 `prop:aff-uniq`) -/

private theorem nzd_and_span_of_mu_algHom {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type v} {L : ι → Ideal A} (P : Mu.{u, v, w} L)
    (c : ι → B) (hc_nzd : ∀ i, c i ∈ nonZeroDivisors B)
    (hc_span : ∀ i, Ideal.map (algebraMap A B) (L i) = Ideal.span {c i})
    (χ : A[P.multicenter] →ₐ[A] B) (j : P.multicenter.index) :
    algebraMap A B (P.multicenter.elem j) ∈ nonZeroDivisors B ∧
      Ideal.span {algebraMap A B (P.multicenter.elem j)} =
        Ideal.map (algebraMap A B) (P.multicenter.largeIdeal j) := by
  have hspan : Ideal.span {algebraMap A B (P.multicenter.elem j)} =
      Ideal.map (algebraMap A B) (P.multicenter.largeIdeal j) := by
    have h0 := congrArg (Ideal.map χ.toRingHom) (P.multicenter.span_elem_eq_map_largeIdeal j)
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_map,
      show χ.toRingHom.comp (algebraMap A A[P.multicenter]) = algebraMap A B from
        RingHom.ext χ.commutes] at h0
    change Ideal.span {χ (algebraMap A A[P.multicenter] (P.multicenter.elem j))} = _ at h0
    rwa [χ.commutes] at h0
  refine ⟨?_, hspan⟩
  have heq : Ideal.span {c (P.psi j)} = Ideal.span {algebraMap A B (P.multicenter.elem j)} := by
    rw [← hc_span (P.psi j), ← P.cond j, hspan]
  exact mem_nonZeroDivisors_of_span_eq heq (hc_nzd (P.psi j))

/-- Proposition `prop:aff-uniq`: on any `Spec A`-scheme `T` on which `L` becomes Cartier, any two
morphisms `T ⟶ BlMu L` over `Spec A` are equal. -/
theorem projBlowup_unicity_affine {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L)))
    (φ φ' : T ⟶ BlMu L) (hφ : φ.IsOver (Spec A)) (hφ' : φ'.IsOver (Spec A)) :
    φ = φ' := by
  obtain ⟨𝓤, z, hz_nzd, hz_span⟩ := exists_cover_nzd_of_isCars_pullback_locToClos L hT
  refine Scheme.hom_ext_of_forall φ φ' fun x ↦ ?_
  let γ := 𝓤.idx x
  let S := (BlMu.affineCover L).idx (φ x)
  let S' := (BlMu.affineCover L).idx (φ' x)
  let P_S : Mu.{u, v, 0} L := BlMu.affineCoverIndex L S
  let Q_S' : Mu.{u, v, 0} L := BlMu.affineCoverIndex L S'
  let U_x : T.Opens :=
    (𝓤.f γ).opensRange ⊓
      (φ ⁻¹ᵁ (BlMu.chart L P_S).opensRange ⊓ φ' ⁻¹ᵁ (BlMu.chart L Q_S').opensRange)
  have hxU : x ∈ U_x :=
    ⟨𝓤.covers x, (BlMu.affineCover L).covers (φ x), (BlMu.affineCover L).covers (φ' x)⟩
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hxU
  refine ⟨W, hxW, ?_⟩
  rw [← hW.isoSpec_hom_fromSpec, Category.assoc, Category.assoc]
  congr 1
  let B : CommRingCat.{u} := Γ(T, W)
  let j : Spec B ⟶ T := hW.fromSpec
  have hj_range : Set.range j = (W : Set T) := hW.range_fromSpec
  have hj_γ : Set.range j ⊆ Set.range (𝓤.f γ) := by rw [hj_range]; exact fun _ hy ↦ (hWU hy).1
  have hj_φ : Set.range (j ≫ φ) ⊆ Set.range (BlMu.chart L P_S) := by
    rintro _ ⟨w, rfl⟩; exact (hWU (show j w ∈ (W : Set T) from hj_range ▸ ⟨w, rfl⟩)).2.1
  have hj_φ' : Set.range (j ≫ φ') ⊆ Set.range (BlMu.chart L Q_S') := by
    rintro _ ⟨w, rfl⟩; exact (hWU (show j w ∈ (W : Set T) from hj_range ▸ ⟨w, rfl⟩)).2.2
  let u_lift : Spec B ⟶ Spec (𝓤.X γ) := IsOpenImmersion.lift (𝓤.f γ) j hj_γ
  have hu_fac : u_lift ≫ 𝓤.f γ = j := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (u_lift ≫ 𝓤.f γ) := by rw [hu_fac]; exact hW.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion u_lift := IsOpenImmersion.of_comp u_lift (𝓤.f γ)
  let f_lift : Spec B ⟶ Spec (.of (BlMu.chartRing L P_S)) :=
    IsOpenImmersion.lift (BlMu.chart L P_S) (j ≫ φ) hj_φ
  have hf_fac : f_lift ≫ BlMu.chart L P_S = j ≫ φ := IsOpenImmersion.lift_fac _ _ _
  let f'_lift : Spec B ⟶ Spec (.of (BlMu.chartRing L Q_S')) :=
    IsOpenImmersion.lift (BlMu.chart L Q_S') (j ≫ φ') hj_φ'
  have hf'_fac : f'_lift ≫ BlMu.chart L Q_S' = j ≫ φ' := IsOpenImmersion.lift_fac _ _ _
  let h_ring : 𝓤.X γ ⟶ B := Spec.preimage u_lift
  have hh_flat : h_ring.hom.Flat := Flat.SpecMap_iff.mp (by rw [Spec.map_preimage]; infer_instance)
  let g : CommRingCat.of (BlMu.chartRing L P_S) ⟶ B := Spec.preimage f_lift
  let g' : CommRingCat.of (BlMu.chartRing L Q_S') ⟶ B := Spec.preimage f'_lift
  let p_B : A ⟶ B := Spec.preimage (j ≫ T ↘ Spec A)
  have hp_ring : Spec.preimage (𝓤.f γ ≫ T ↘ Spec A) ≫ h_ring = p_B :=
    Spec.map_injective <| by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_preimage,
        ← Category.assoc, hu_fac]
  have hg_comm : CommRingCat.ofHom (algebraMap A (BlMu.chartRing L P_S)) ≫ g = p_B :=
    Spec.map_injective <| by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Spec.algebraMap,
        ← BlMu.chart_over L P_S, ← Category.assoc, hf_fac, Category.assoc, hφ.comp_over]
  have hg'_comm : CommRingCat.ofHom (algebraMap A (BlMu.chartRing L Q_S')) ≫ g' = p_B :=
    Spec.map_injective <| by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Spec.algebraMap,
        ← BlMu.chart_over L Q_S', ← Category.assoc, hf'_fac, Category.assoc, hφ'.comp_over]
  let _ : Algebra A B := p_B.hom.toAlgebra
  have halg_eq : algebraMap A B = p_B.hom := rfl
  let gₐ : BlMu.chartRing L P_S →ₐ[A] B :=
    { toRingHom := g.hom
      commutes' := fun a ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg_comm) a }
  let g'ₐ : BlMu.chartRing L Q_S' →ₐ[A] B :=
    { toRingHom := g'.hom
      commutes' := fun a ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg'_comm) a }
  let c : ι → B := fun i ↦ h_ring.hom (z i γ)
  have hc_nzd : ∀ i : ι, c i ∈ nonZeroDivisors B := fun i ↦
    mem_nonZeroDivisors_of_flat h_ring.hom hh_flat (hz_nzd i γ)
  have hc_span : ∀ i : ι, Ideal.map (algebraMap A B) (L i) = Ideal.span {c i} := fun i ↦ by
    rw [halg_eq, ← hp_ring, CommRingCat.hom_comp, ← Ideal.map_map, hz_span i γ, Ideal.map_span,
      Set.image_singleton]
  let PQ : Mu.{u, v, 0} L := P_S.union Q_S'
  let P0 := BlMu.toBase L P_S
  let Q0 := BlMu.toBase L Q_S'
  let PQ0 := BlMu.toBase L PQ
  let g₀ : A[P0.multicenter] →ₐ[A] B := gₐ
  let g'₀ : A[Q0.multicenter] →ₐ[A] B := g'ₐ
  have hP0 : ∀ j₀ : P0.multicenter.index,
      algebraMap A B (P0.multicenter.elem j₀) ∈ nonZeroDivisors B ∧
        Ideal.span {algebraMap A B (P0.multicenter.elem j₀)} =
          Ideal.map (algebraMap A B) (P0.multicenter.largeIdeal j₀) := fun j₀ ↦
    nzd_and_span_of_mu_algHom P0 (fun i' ↦ c (BlMu.indexEquiv ι i'))
      (fun i' ↦ hc_nzd _) (fun i' ↦ hc_span _) g₀ j₀
  have hQ0 : ∀ k₀ : Q0.multicenter.index,
      algebraMap A B (Q0.multicenter.elem k₀) ∈ nonZeroDivisors B ∧
        Ideal.span {algebraMap A B (Q0.multicenter.elem k₀)} =
          Ideal.map (algebraMap A B) (Q0.multicenter.largeIdeal k₀) := fun k₀ ↦
    nzd_and_span_of_mu_algHom Q0 (fun i' ↦ c (BlMu.indexEquiv ι i'))
      (fun i' ↦ hc_nzd _) (fun i' ↦ hc_span _) g'₀ k₀
  have hPQ : ∀ k : PQ.multicenter.index,
      algebraMap A B (PQ.multicenter.elem k) ∈ nonZeroDivisors B ∧
        Ideal.span {algebraMap A B (PQ.multicenter.elem k)} =
          Ideal.map (algebraMap A B) (PQ.multicenter.largeIdeal k) := by
    rintro (j₀ | k₀)
    · exact nzd_and_span_of_mu_algHom P_S c hc_nzd hc_span
        (g₀.comp (BlMu.chartRingEquiv L P_S).symm.toAlgHom) j₀
    · exact nzd_and_span_of_mu_algHom Q_S' c hc_nzd hc_span
        (g'₀.comp (BlMu.chartRingEquiv L Q_S').symm.toAlgHom) k₀
  let g'' : A[PQ.multicenter] →ₐ[A] B :=
    PQ.multicenter.desc (fun k ↦ (hPQ k).1) (fun k ↦ (hPQ k).2)
  let g''_chart : BlMu.chartRing L PQ →ₐ[A] B :=
    g''.comp (BlMu.chartRingEquiv L PQ).toAlgHom
  have hg_eq : gₐ = g''_chart.comp (BlMu.chartRingToUnionLeft L P_S Q_S') := by
    let ψL := g''_chart.comp (BlMu.chartRingToUnionLeft L P_S Q_S')
    exact (P0.multicenter.desc_unique (fun j₀ ↦ (hP0 j₀).1) (fun j₀ ↦ (hP0 j₀).2) gₐ).trans
      (P0.multicenter.desc_unique (fun j₀ ↦ (hP0 j₀).1) (fun j₀ ↦ (hP0 j₀).2) ψL).symm
  have hg'_eq : g'ₐ = g''_chart.comp (BlMu.chartRingToUnionRight L P_S Q_S') := by
    let ψR := g''_chart.comp (BlMu.chartRingToUnionRight L P_S Q_S')
    exact (Q0.multicenter.desc_unique (fun k₀ ↦ (hQ0 k₀).1) (fun k₀ ↦ (hQ0 k₀).2) g'ₐ).trans
      (Q0.multicenter.desc_unique (fun k₀ ↦ (hQ0 k₀).1) (fun k₀ ↦ (hQ0 k₀).2) ψR).symm
  have hf_map : f_lift = Spec.map (CommRingCat.ofHom g''_chart.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (BlMu.chartRingToUnionLeft L P_S Q_S').toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (Spec.map_preimage f_lift).symm.trans
      (congrArg (fun χ : BlMu.chartRing L P_S →ₐ[A] B ↦
        Spec.map (CommRingCat.ofHom χ.toRingHom)) hg_eq)
  have hf'_map : f'_lift = Spec.map (CommRingCat.ofHom g''_chart.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (BlMu.chartRingToUnionRight L P_S Q_S').toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (Spec.map_preimage f'_lift).symm.trans
      (congrArg (fun χ : BlMu.chartRing L Q_S' →ₐ[A] B ↦
        Spec.map (CommRingCat.ofHom χ.toRingHom)) hg'_eq)
  rw [← hf_fac, hf_map, Category.assoc, BlMu.chart_comp_toUnion_left,
    ← BlMu.chart_comp_toUnion_right, ← Category.assoc, ← hf'_map, hf'_fac]

/-- Explicit-projection form of `projBlowup_unicity_affine`: any two morphisms `T ⟶ BlMu L` with
the same composite to `Spec A` are equal whenever `locToClos A L` pulls back to a Cartier centre
along that composite. -/
theorem blMu_hom_ext_of_comp {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} (p : T ⟶ Spec A)
    (hT : IsCars (pullbackClos p (locToClos A L)))
    {φ φ' : T ⟶ BlMu L} (hφ : φ ≫ BlMu L ↘ Spec A = p) (hφ' : φ' ≫ BlMu L ↘ Spec A = p) : φ = φ' :=
  by let _ : T.Over (Spec A) := ⟨p⟩; exact projBlowup_unicity_affine L hT φ φ' ⟨hφ⟩ ⟨hφ'⟩

/-! ### 2. Affine existence (§4.3 `prop:aff-exist`) -/

private theorem exists_finset_sum_of_mem_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (I : Ideal R) {x : S} (hx : x ∈ I.map φ) :
    ∃ (t : Finset R) (_ : ∀ a ∈ t, a ∈ I) (lam : R → S), x = ∑ a ∈ t, lam a * φ a := by
  classical
  change x ∈ Ideal.span (φ '' (I : Set R)) at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨{a}, fun _ hb ↦ (Finset.mem_singleton.mp hb) ▸ ha, fun _ ↦ 1, by simp⟩
  | zero => exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ ↦ 0, by simp⟩
  | add _ _ _ _ ihy ihz =>
    obtain ⟨t₁, ht₁, lam₁, rfl⟩ := ihy
    obtain ⟨t₂, ht₂, lam₂, rfl⟩ := ihz
    refine ⟨t₁ ∪ t₂, fun a ha ↦ (Finset.mem_union.mp ha).elim (ht₁ a) (ht₂ a),
      fun a ↦ (if a ∈ t₁ then lam₁ a else 0) + (if a ∈ t₂ then lam₂ a else 0), ?_⟩
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ ha ↦ by simp [ha])]
      exact Finset.sum_congr rfl fun _ ha ↦ by simp [ha]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ ha ↦ by simp [ha])]
      exact Finset.sum_congr rfl fun _ ha ↦ by simp [ha]
  | smul s _ _ ihy =>
    obtain ⟨t, ht, lam, rfl⟩ := ihy
    refine ⟨t, ht, fun a ↦ s * lam a, ?_⟩
    rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem prod_monomialDegOne_mem_intGrading {R : Type u} [CommRing R] {κ : Type w}
    [Fintype κ] (J : κ → Ideal R) (a : κ → R) (ha : ∀ i, a i ∈ J i) :
    (∏ i : κ, monomialDegOne J i (ha i)) ∈
      intGrading J (∑ i : κ, natToIntHom (Finsupp.single i 1)) := by
  classical
  suffices ∀ s : Finset κ, (∏ i ∈ s, monomialDegOne J i (ha i)) ∈
      intGrading J (∑ i ∈ s, natToIntHom (Finsupp.single i 1)) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [SetLike.one_mem_graded]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact SetLike.mul_mem_graded (monomialDegOne_mem_intGrading J i (ha i)) ih

private theorem cloMu_ofElem_saturation_eq {R : Type u} [CommRing R] {κ : Type w}
    [Fintype κ] (J : κ → Ideal R) (a : κ → R) (ha : ∀ i, a i ∈ J i) :
    (cloMu J (Mu.ofElem J a ha)).saturation =
      (powers ⟨_, prod_monomialDegOne_mem_intGrading J a ha⟩).saturation := by
  classical
  refine le_antisymm (le_saturation_iff_saturation_le.mp (closure_le.mpr ?_))
    (saturation_mono (powers_le.mpr (prod_mem fun i _ ↦ subset_closure ⟨i, rfl⟩)))
  rintro _ ⟨i, rfl⟩
  let i₀ : κ := i
  have h1 : monomialDegOne J ((Mu.ofElem J a ha).psi i) ((Mu.ofElem J a ha).elem_mem i) =
      monomialDegOne J i₀ (ha i₀) := rfl
  refine ⟨⟨_, monomialDegOne_mem_intGrading J i₀ (ha i₀)⟩,
    ∏ k ∈ Finset.univ.erase i₀, monomialDegOne J k (ha k), ?_⟩
  dsimp only
  rw [h1, Finset.mul_prod_erase Finset.univ (fun k ↦ monomialDegOne J k (ha k))
    (Finset.mem_univ i₀)]
  exact self_mem_powers ⟨_, prod_monomialDegOne_mem_intGrading J a ha⟩

private theorem isRelevant_powers_prod_monomialDegOne {R : Type u} [CommRing R] {κ : Type w}
    [Fintype κ] (J : κ → Ideal R) (a : κ → R) (ha : ∀ i, a i ∈ J i) :
    (powers ⟨_, prod_monomialDegOne_mem_intGrading J a ha⟩).IsRelevant :=
  (isRelevant_cloMu J (Mu.ofElem J a ha)).of_saturation_eq (cloMu_ofElem_saturation_eq J a ha)

private theorem prodMonomial_map_mul_lam {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) (φ_ring : A ⟶ B)
    (pVal : BlMu.index.{u, v} ι → A) (hpVal : ∀ i, pVal i ∈ BlMu.ideal₀ L i)
    (lam : BlMu.index.{u, v} ι → B) :
    mapRingHom (BlMu.ideal₀ L) φ_ring.hom (BlMu.prodMonomial L pVal hpVal) *
        algebraMap B (multiReesAlgebra fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom)
          (∏ i : BlMu.index.{u, v} ι, lam i) =
      ∏ i : BlMu.index.{u, v} ι,
        monomialDegOne (fun j ↦ (BlMu.ideal₀ L j).map φ_ring.hom) i
          (((BlMu.ideal₀ L i).map φ_ring.hom).mul_mem_left (lam i)
            (Ideal.mem_map_of_mem φ_ring.hom (hpVal i))) := by
  have hprod : BlMu.prodMonomial L pVal hpVal =
      ∏ i : BlMu.index.{u, v} ι, monomialDegOne (BlMu.ideal₀ L) i (hpVal i) := rfl
  ext1
  rw [hprod, Subalgebra.coe_mul, coe_mapRingHom_apply, Subalgebra.coe_algebraMap,
    MvPolynomial.algebraMap_eq, map_prod, SubmonoidClass.coe_finsetProd,
    SubmonoidClass.coe_finsetProd, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coe_monomialDegOne, coe_monomialDegOne, MvPolynomial.map_monomial, mul_comm,
    MvPolynomial.C_mul_monomial]

private theorem potion_chart_map_over_aux {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) (φ_ring : A ⟶ B)
    (pVal : BlMu.index.{u, v} ι → A) (hpVal : ∀ i, pVal i ∈ BlMu.ideal₀ L i)
    (S_p : GoodPotionIngredient (intGrading fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom)) (b_lam : B)
    (hdiv : mapGradedRingHom (BlMu.ideal₀ L) φ_ring.hom (BlMu.prodMonomial L pVal hpVal) *
        algebraMap B _ b_lam ∈ S_p.toHomogeneousSubmonoid) :
    ∃ h_p : Spec (.of S_p.Potion) ⟶ BlMu L,
      h_p ≫ BlMu L ↘ Spec A = Spec.map (φ_ring ≫ CommRingCat.ofHom
        (potionRingHom (fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom)
          S_p.toHomogeneousSubmonoid)) := by
  let L₀ := BlMu.ideal₀ L
  let L_B : BlMu.index.{u, v} ι → Ideal B := fun i ↦ (L₀ i).map φ_ring.hom
  have hgTilde := BlMu.prodMonomial_mem_intGrading L pVal hpVal
  have hgTildeRel := BlMu.isRelevant_powers_prodMonomial L pVal hpVal
  let S_A := MultigradedProj.powersGoodPotionIngredient hgTilde hgTildeRel
  let Φ : intGrading L₀ →+*ᵍ intGrading L_B := mapGradedRingHom L₀ φ_ring.hom
  have hsub : S_A.toSubmonoid ≤ S_p.toHomogeneousSubmonoid.saturation.toSubmonoid.comap Φ :=
    Submonoid.powers_le.mpr
      ⟨⟨_, mapRingHom_mem_intGrading L₀ φ_ring.hom hgTilde⟩, algebraMap B _ b_lam, hdiv⟩
  let ψ_p : S_A.Potion →+* S_p.Potion :=
    (equivSaturation S_p.toHomogeneousSubmonoid).symm.toRingHom.comp (Potion.map Φ hsub)
  have hring : CommRingCat.ofHom (algebraMap A S_A.Potion) ≫ CommRingCat.ofHom ψ_p =
      φ_ring ≫ CommRingCat.ofHom (potionRingHom L_B S_p.toHomogeneousSubmonoid) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
    let xA : HomogeneousLocalization.NumDenSameDeg (intGrading L₀) S_A.toSubmonoid :=
      ⟨0, (intGradingZeroEquiv L₀).symm a, 1, one_mem _⟩
    let xB : HomogeneousLocalization.NumDenSameDeg (intGrading L_B) S_p.toSubmonoid :=
      ⟨0, (intGradingZeroEquiv L_B).symm (φ_ring.hom a), 1, one_mem _⟩
    have hmap_alg : Potion.map Φ hsub (HomogeneousLocalization.mk xA) =
        Potion.inclusion (le_saturation S_p.toHomogeneousSubmonoid)
          (HomogeneousLocalization.mk xB) := by
      rw [Potion.map_mk, Potion.inclusion_mk]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, xA, xB]
      change 1 * mapRingHom L₀ φ_ring.hom (algebraMap A (multiReesAlgebra L₀) a) =
        mapRingHom L₀ φ_ring.hom 1 * algebraMap B (multiReesAlgebra L_B) (φ_ring.hom a)
      rw [map_one, one_mul, one_mul, mapRingHom_algebraMap]
    change (equivSaturation S_p.toHomogeneousSubmonoid).symm
        (Potion.map Φ hsub (HomogeneousLocalization.mk xA)) = HomogeneousLocalization.mk xB
    rw [hmap_alg, equivSaturation_symm_inclusion]
  refine ⟨Spec.map (CommRingCat.ofHom ψ_p) ≫ BlMu.powersProdChart L pVal hpVal hgTildeRel, ?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (Spec.map (CommRingCat.ofHom ψ_p) ≫ ·)
      (BlMu.powersProdChart_over L pVal hpVal hgTildeRel)).trans
      ((Spec.map_comp (CommRingCat.ofHom (algebraMap A S_A.Potion))
        (CommRingCat.ofHom ψ_p)).symm.trans (congrArg Spec.map hring)))

private theorem exists_spec_to_powers_potion {B : CommRingCat.{u}} {κ : Type u} [Fintype κ]
    [DecidableEq κ] (J : κ → Ideal B) (c : κ → B) (hc_nzd : ∀ i, c i ∈ nonZeroDivisors B)
    (hc_span : ∀ i, J i = Ideal.span {c i}) (hc_mem : ∀ i, c i ∈ J i) :
    let hcProd := prod_monomialDegOne_mem_intGrading J c hc_mem
    let hcRel := isRelevant_powers_prod_monomialDegOne J c hc_mem
    let S_c := MultigradedProj.powersGoodPotionIngredient hcProd hcRel
    ∃ iso_B : Spec B ⟶ Spec (.of S_c.Potion),
      iso_B ≫ Spec.map (CommRingCat.ofHom (MultigradedProj.fromZeroLiftedRingHom
          (𝒜 := intGrading J) S_c.toHomogeneousSubmonoid)) ≫
        Spec.map (CommRingCat.ofHom ((@ULift.ringEquiv (intGrading J 0) _).symm.toRingHom.comp
          (intGradingZeroEquiv J).symm.toAlgHom.toRingHom)) =
      𝟙 (Spec B) := by
  intro hcProd hcRel S_c
  let F_B : Mu.{u, u, u} J := Mu.ofElem J c hc_mem
  have h_sat : (cloMu J F_B).saturation = S_c.toHomogeneousSubmonoid.saturation :=
    cloMu_ofElem_saturation_eq J c hc_mem
  have hnzd_FB : ∀ i : F_B.multicenter.index, F_B.multicenter.elem i ∈ nonZeroDivisors B := hc_nzd
  have hgen_FB : ∀ i : F_B.multicenter.index,
      Ideal.span {F_B.multicenter.elem i} = F_B.multicenter.largeIdeal i := fun i ↦ by
    let i₀ : κ := i; rw [F_B.cond i]; exact (hc_span i₀).symm
  let e₁₂ : B ≃ₐ[B] (cloMu J F_B).Potion :=
    (F_B.multicenter.trivialEquiv hnzd_FB hgen_FB).symm.trans (muMorIso J F_B)
  let e₃ : (cloMu J F_B).Potion ≃ₐ[intGrading J 0] S_c.Potion :=
    ((equivSaturation (cloMu J F_B)).trans (Potion.equivOfEqₐ h_sat)).trans
      (equivSaturation S_c.toHomogeneousSubmonoid).symm
  let e_B : B ≃+* S_c.Potion := e₁₂.toRingEquiv.trans e₃.toRingEquiv
  have he_B_alg (b : B) : e_B b = HomogeneousLocalization.fromZeroRingHom (intGrading J)
      S_c.toSubmonoid ((intGradingZeroEquiv J).symm b) := by
    change e₃ (e₁₂ b) = _
    have h12 : e₁₂ b = algebraMap (intGrading J 0) (cloMu J F_B).Potion
        ((intGradingZeroEquiv J).symm b) := e₁₂.commutes b
    rw [h12, e₃.commutes]; rfl
  have hring_B : CommRingCat.ofHom ((@ULift.ringEquiv (intGrading J 0) _).symm.toRingHom.comp
        (intGradingZeroEquiv J).symm.toAlgHom.toRingHom) ≫
      CommRingCat.ofHom (MultigradedProj.fromZeroLiftedRingHom
        (𝒜 := intGrading J) S_c.toHomogeneousSubmonoid) ≫
      CommRingCat.ofHom e_B.symm.toRingHom = 𝟙 (CommRingCat.of B) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    refine CommRingCat.hom_ext (RingHom.ext fun b ↦ ?_)
    change e_B.symm (HomogeneousLocalization.fromZeroRingHom (intGrading J) S_c.toSubmonoid
      ((intGradingZeroEquiv J).symm b)) = b
    rw [← he_B_alg b, e_B.symm_apply_apply]
  refine ⟨Spec.map (CommRingCat.ofHom e_B.symm.toRingHom), ?_⟩
  have h := congrArg Spec.map hring_B
  rw [Spec.map_comp, Spec.map_comp, Spec.map_id, Category.assoc] at h; exact h

private theorem exists_blMu_hom_from_multigradedProj {A B : CommRingCat.{u}} {ι : Type v}
    [Finite ι] (L : ι → Ideal A) (φ_ring : A ⟶ B) (z : ι → B)
    (hz_nzd : ∀ i, z i ∈ nonZeroDivisors B)
    (hz_span : ∀ i, (L i).map φ_ring.hom = Ideal.span {z i}) {κ : Type w} [Small.{u} κ]
    (ℱ_U : κ → GoodPotionIngredient (intGrading fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom))
    (h_p : ∀ p : κ, Spec (.of (ℱ_U p).Potion) ⟶ BlMu L)
    (hh_p : ∀ p : κ, h_p p ≫ BlMu L ↘ Spec A = Spec.map (φ_ring ≫ CommRingCat.ofHom
      (potionRingHom (fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom)
        (ℱ_U p).toHomogeneousSubmonoid))) :
    ∃ h_U : MultigradedProj ℱ_U ⟶ BlMu L,
      h_U ≫ BlMu L ↘ Spec A = MultigradedProj.toSpecZero ℱ_U ≫
        Spec.map (CommRingCat.ofHom ((@ULift.ringEquiv (intGrading
          (fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom) 0) _).symm.toRingHom.comp
          (intGradingZeroEquiv
            (fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom)).symm.toAlgHom.toRingHom)) ≫
        Spec.map φ_ring := by
  let L_B : BlMu.index.{u, v} ι → Ideal B := fun i ↦ (BlMu.ideal₀ L i).map φ_ring.hom
  let zeroHom_B : CommRingCat.of B ⟶ CommRingCat.of (ULift.{u, u} (intGrading L_B 0)) :=
    CommRingCat.ofHom ((@ULift.ringEquiv (intGrading L_B 0) _).symm.toRingHom.comp
      (intGradingZeroEquiv L_B).symm.toAlgHom.toRingHom)
  let toSpecA_U : MultigradedProj ℱ_U ⟶ Spec A :=
    MultigradedProj.toSpecZero ℱ_U ≫ Spec.map zeroHom_B ≫ Spec.map φ_ring
  have hι_toSpecA_U (p : κ) : MultigradedProj.ι ℱ_U p ≫ toSpecA_U =
      Spec.map (φ_ring ≫ CommRingCat.ofHom (potionRingHom L_B (ℱ_U p).toHomogeneousSubmonoid)) := by
    have h1 : zeroHom_B ≫ CommRingCat.ofHom
          (MultigradedProj.fromZeroLiftedRingHom (𝒜 := intGrading L_B)
            (ℱ_U p).toHomogeneousSubmonoid) =
        CommRingCat.ofHom (potionRingHom L_B (ℱ_U p).toHomogeneousSubmonoid) :=
      CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
    have h2 : Spec.map (CommRingCat.ofHom
          (MultigradedProj.fromZeroLiftedRingHom (𝒜 := intGrading L_B)
            (ℱ_U p).toHomogeneousSubmonoid)) ≫
        (Spec.map zeroHom_B ≫ Spec.map φ_ring) =
        Spec.map (φ_ring ≫
          CommRingCat.ofHom (potionRingHom L_B (ℱ_U p).toHomogeneousSubmonoid)) := by
      rw [← Category.assoc, ← Spec.map_comp zeroHom_B, h1, ← Spec.map_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (Spec.map zeroHom_B ≫ Spec.map φ_ring))
        (MultigradedProj.ι_toSpecZero ℱ_U p)).trans h2)
  have hh_p_over (p : κ) : h_p p ≫ BlMu L ↘ Spec A = MultigradedProj.ι ℱ_U p ≫ toSpecA_U :=
    (hh_p p).trans (hι_toSpecA_U p).symm
  have h_compat (p q : κ) :
      pullback.fst (MultigradedProj.ι ℱ_U p) (MultigradedProj.ι ℱ_U q) ≫ h_p p =
        pullback.snd (MultigradedProj.ι ℱ_U p) (MultigradedProj.ι ℱ_U q) ≫ h_p q := by
    rw [← cancel_epi (MultigradedProj.pullbackιIso ℱ_U p q).inv]
    let S_pq : HomogeneousSubmonoid (intGrading L_B) := (ℱ_U p ⊔ ℱ_U q).toHomogeneousSubmonoid
    have hle : (ℱ_U p).toHomogeneousSubmonoid ≤ S_pq := le_sup_left
    let φ_pq : A ⟶ .of S_pq.Potion := φ_ring ≫ CommRingCat.ofHom (potionRingHom L_B S_pq)
    have hproj_pq : (MultigradedProj.pullbackιIso ℱ_U p q).inv ≫
        pullback.fst (MultigradedProj.ι ℱ_U p) (MultigradedProj.ι ℱ_U q) ≫
        MultigradedProj.ι ℱ_U p ≫ toSpecA_U = Spec.map φ_pq := by
      have h1 : CommRingCat.ofHom (potionRingHom L_B (ℱ_U p).toHomogeneousSubmonoid) ≫
          CommRingCat.ofHom (Potion.inclusion hle) = CommRingCat.ofHom (potionRingHom L_B S_pq) :=
        CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
      have hring_pq :
          (φ_ring ≫ CommRingCat.ofHom (potionRingHom L_B (ℱ_U p).toHomogeneousSubmonoid)) ≫
            CommRingCat.ofHom (Potion.inclusion hle) = φ_pq :=
        (Category.assoc _ _ _).trans (congrArg (φ_ring ≫ ·) h1)
      exact (Category.assoc _ _ _).symm.trans
        (((congrArg (· ≫ (MultigradedProj.ι ℱ_U p ≫ toSpecA_U))
          (MultigradedProj.pullbackιIso_inv_fst ℱ_U p q)).trans
            (congrArg _ (hι_toSpecA_U p))).trans
          ((Spec.map_comp _ _).symm.trans (congrArg Spec.map hring_pq)))
    have hCars_pq : IsCars (pullbackClos (Spec.map φ_pq) (locToClos A L)) := by
      let _ : (Spec (.of S_pq.Potion)).Over (Spec A) := ⟨Spec.map φ_pq⟩
      exact isCars_pullback_locToClos_of_nzd L (affineTrivialOpenCover (.of S_pq.Potion))
        (fun _ ↦ φ_pq) (fun _ ↦ (Category.id_comp _).symm)
        (fun i _ ↦ potionRingHom L_B S_pq (z i))
        (fun i _ ↦ by
          rw [potionRingHom_eq_algebraMap]
          exact algebraMap_homogeneousLocalization_mem_nonZeroDivisors L_B S_pq.toSubmonoid
            (hz_nzd i))
        (fun i _ ↦ by
          change (L i).map ((potionRingHom L_B S_pq).comp φ_ring.hom) = _
          rw [← Ideal.map_map, hz_span i, Ideal.map_span, Set.image_singleton]; rfl)
    refine blMu_hom_ext_of_comp L (Spec.map φ_pq) hCars_pq ?_ ?_
    · rw [Category.assoc, Category.assoc, hh_p_over p, hproj_pq]
    · rw [Category.assoc, Category.assoc, hh_p_over q, ← pullback.condition_assoc, hproj_pq]
  refine ⟨(MultigradedProj.openCover ℱ_U).glueMorphisms h_p h_compat,
    (MultigradedProj.openCover ℱ_U).hom_ext _ _ fun p ↦ ?_⟩
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ BlMu L ↘ Spec A)
      ((MultigradedProj.openCover ℱ_U).ι_glueMorphisms h_p h_compat p))).trans (hh_p_over p)

private theorem exists_blMu_hom_of_affine_nzd {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) (φ_ring : A ⟶ B) (z : ι → B) (hz_nzd : ∀ i, z i ∈ nonZeroDivisors B)
    (hz_span : ∀ i, (L i).map φ_ring.hom = Ideal.span {z i}) :
    ∃ ψ : Spec B ⟶ BlMu L, ψ ≫ BlMu L ↘ Spec A = Spec.map φ_ring := by
  let ι₀ := BlMu.index.{u, v} ι
  let L₀ : ι₀ → Ideal A := BlMu.ideal₀ L
  let d : ι₀ →₀ ℤ := BlMu.prodDeg.{u, v} ι
  let c : ι₀ → B := fun i ↦ z (BlMu.indexEquiv.{u, v} ι i)
  let L_B : ι₀ → Ideal B := fun i ↦ (L₀ i).map φ_ring.hom
  have hc_nzd : ∀ i : ι₀, c i ∈ nonZeroDivisors B := fun i ↦ hz_nzd _
  have hc_span : ∀ i : ι₀, L_B i = Ideal.span {c i} := fun i ↦ hz_span _
  have hc_mem : ∀ i : ι₀, c i ∈ L_B i := fun i ↦ hc_span i ▸ Ideal.mem_span_singleton_self (c i)
  have hcProd := prod_monomialDegOne_mem_intGrading L_B c hc_mem
  have hcRel := isRelevant_powers_prod_monomialDegOne L_B c hc_mem
  obtain ⟨iso_B, hiso_B⟩ := exists_spec_to_powers_potion L_B c hc_nzd hc_span hc_mem
  have hexp (i : ι₀) := exists_finset_sum_of_mem_map φ_ring.hom (L₀ i) (hc_mem i)
  let t (i : ι₀) : Finset A := (hexp i).choose
  have ht (i : ι₀) : ∀ a ∈ t i, a ∈ L₀ i := (hexp i).choose_spec.choose
  let lam (i : ι₀) : A → B := (hexp i).choose_spec.choose_spec.choose
  have hlam (i : ι₀) : c i = ∑ a ∈ t i, lam i a * φ_ring.hom a :=
    (hexp i).choose_spec.choose_spec.choose_spec
  let κ : Type u := ∀ i : ι₀, { a : A // a ∈ t i }
  let pVal (p : κ) (i : ι₀) : A := (p i).1
  have hpVal (p : κ) (i : ι₀) : pVal p i ∈ L₀ i := ht i (p i).1 (p i).2
  have hCoeff (p : κ) (i : ι₀) : lam i (pVal p i) * φ_ring.hom (pVal p i) ∈ L_B i :=
    (L_B i).mul_mem_left (lam i (pVal p i)) (Ideal.mem_map_of_mem φ_ring.hom (hpVal p i))
  let f (p : κ) : multiReesAlgebra L_B := ∏ i : ι₀, monomialDegOne L_B i (hCoeff p i)
  have hf (p : κ) : f p ∈ intGrading L_B d := prod_monomialDegOne_mem_intGrading L_B _ (hCoeff p)
  have hfRel (p : κ) : (powers ⟨d, hf p⟩).IsRelevant :=
    isRelevant_powers_prod_monomialDegOne L_B _ (hCoeff p)
  have hsum : (∏ i : ι₀, monomialDegOne L_B i (hc_mem i)) = ∑ p : κ, f p := by
    have hfactor (i : ι₀) : monomialDegOne L_B i (hc_mem i) =
        ∑ a : { a : A // a ∈ t i }, monomialDegOne L_B i ((L_B i).mul_mem_left (lam i a.1)
          (Ideal.mem_map_of_mem φ_ring.hom (ht i a.1 a.2))) := by
      ext1; rw [coe_monomialDegOne, AddSubmonoidClass.coe_finsetSum]
      simp_rw [coe_monomialDegOne, ← map_sum]; congr 1
      rw [hlam i, ← Finset.sum_attach (t i) (fun a ↦ lam i a * φ_ring.hom a),
        Finset.univ_eq_attach]
    simp_rw [hfactor]; exact Fintype.prod_sum _
  let ℱ_U : κ → GoodPotionIngredient (intGrading L_B) :=
    fun p ↦ MultigradedProj.powersGoodPotionIngredient (hf p) (hfRel p)
  let uHom := MultigradedProj.sumOpenCoverHom hcProd hcRel f hf hfRel hsum
  have hchart (p : κ) :=
    potion_chart_map_over_aux L φ_ring (pVal p) (hpVal p) (ℱ_U p) (∏ i : ι₀, lam i (pVal p i))
      (by
        change mapRingHom L₀ φ_ring.hom _ * _ ∈ powers ⟨d, hf p⟩
        rw [prodMonomial_map_mul_lam]; exact self_mem_powers ⟨d, hf p⟩)
  obtain ⟨h_U, hh_U⟩ := exists_blMu_hom_from_multigradedProj L φ_ring z hz_nzd hz_span ℱ_U
    (fun p ↦ (hchart p).choose) (fun p ↦ (hchart p).choose_spec)
  refine ⟨iso_B ≫ uHom ≫ h_U, ?_⟩
  let zHom := Spec.map (CommRingCat.ofHom
    ((@ULift.ringEquiv (intGrading L_B 0) _).symm.toRingHom.comp
      (intGradingZeroEquiv L_B).symm.toAlgHom.toRingHom))
  have hu : uHom ≫ (MultigradedProj.toSpecZero ℱ_U ≫ zHom ≫ Spec.map φ_ring) =
      Spec.map (CommRingCat.ofHom (MultigradedProj.fromZeroLiftedRingHom (𝒜 := intGrading L_B)
        (MultigradedProj.powersGoodPotionIngredient hcProd hcRel).toHomogeneousSubmonoid)) ≫
        zHom ≫ Spec.map φ_ring :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (zHom ≫ Spec.map φ_ring))
        (MultigradedProj.sumOpenCoverHom_toSpecZero hcProd hcRel f hf hfRel hsum))
  have hiso' : iso_B ≫
      (Spec.map (CommRingCat.ofHom (MultigradedProj.fromZeroLiftedRingHom (𝒜 := intGrading L_B)
        (MultigradedProj.powersGoodPotionIngredient hcProd hcRel).toHomogeneousSubmonoid)) ≫
        zHom ≫ Spec.map φ_ring) = Spec.map φ_ring := by
    rw [← Category.assoc _ zHom (Spec.map φ_ring), ← Category.assoc iso_B, hiso_B,
      Category.id_comp]
  exact (Category.assoc _ _ _).trans
    ((congrArg (iso_B ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (uHom ≫ ·) hh_U).trans hu))).trans hiso')

/-- Proposition `prop:aff-exist`: every `Spec A`-scheme `T` on which `L` becomes Cartier admits a
morphism `T ⟶ BlMu L` over `Spec A`. -/
theorem projBlowup_existence_affine {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L))) :
    ∃ φ : T ⟶ BlMu L, φ.IsOver (Spec A) := by
  obtain ⟨𝓤, z, hz_nzd, hz_span⟩ := exists_cover_nzd_of_isCars_pullback_locToClos L hT
  have hchart (γ : 𝓤.I₀) := exists_blMu_hom_of_affine_nzd L
    (Spec.preimage (𝓤.f γ ≫ T ↘ Spec A)) (fun i ↦ z i γ) (fun i ↦ hz_nzd i γ) (fun i ↦ hz_span i γ)
  let φ_γ (γ : 𝓤.I₀) : Spec (𝓤.X γ) ⟶ BlMu L := (hchart γ).choose
  have hφ_γ' (γ : 𝓤.I₀) : φ_γ γ ≫ BlMu L ↘ Spec A = 𝓤.f γ ≫ T ↘ Spec A :=
    (hchart γ).choose_spec.trans (Spec.map_preimage _)
  have h_compat (γ δ : 𝓤.I₀) :
      pullback.fst (𝓤.f γ) (𝓤.f δ) ≫ φ_γ γ = pullback.snd (𝓤.f γ) (𝓤.f δ) ≫ φ_γ δ := by
    let j_W : pullback (𝓤.f γ) (𝓤.f δ) ⟶ T := pullback.fst (𝓤.f γ) (𝓤.f δ) ≫ 𝓤.f γ
    have hCars_W : IsCars (pullbackClos (j_W ≫ T ↘ Spec A) (locToClos A L)) := by
      rw [pullbackClos_comp]; exact hT.pullback j_W
    refine blMu_hom_ext_of_comp L (j_W ≫ T ↘ Spec A) hCars_W ?_ ?_
    · rw [Category.assoc, hφ_γ' γ]; rfl
    · rw [Category.assoc, hφ_γ' δ, ← pullback.condition_assoc]; rfl
  refine ⟨𝓤.openCover.glueMorphisms φ_γ h_compat, ⟨𝓤.openCover.hom_ext _ _ fun γ ↦ ?_⟩⟩
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ BlMu L ↘ Spec A) (𝓤.openCover.ι_glueMorphisms φ_γ h_compat γ))).trans (hφ_γ' γ)

/-! ### 3. Affine universal property and `ConceptualBlowup` (§4.4 `thm:aff-main`) -/

/-- Theorem `thm:aff-main` (existence and uniqueness): for any `Spec A`-scheme `T` on which `L`
becomes Cartier, there is a unique morphism `T ⟶ BlMu L` over `Spec A`. -/
theorem projBlowup_univProp_affine {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L))) :
    ∃! φ : T ⟶ BlMu L, φ.IsOver (Spec A) := by
  obtain ⟨φ, hφ⟩ := projBlowup_existence_affine L hT
  exact ⟨φ, hφ, fun φ' hφ' ↦ projBlowup_unicity_affine L hT φ' φ hφ' hφ⟩

/-- Explicit-projection form of `projBlowup_univProp_affine`: for `p : T ⟶ Spec A` along which
`locToClos A L` pulls back to a Cartier centre, there is a unique morphism `φ : T ⟶ BlMu L`
satisfying `φ ≫ BlMu L ↘ Spec A = p`. -/
theorem existsUnique_blMu_hom_of_comp {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} (p : T ⟶ Spec A)
    (hT : IsCars (pullbackClos p (locToClos A L))) :
    ∃! φ : T ⟶ BlMu L, φ ≫ BlMu L ↘ Spec A = p := by
  let _ : T.Over (Spec A) := ⟨p⟩
  obtain ⟨φ, hφ, huniq⟩ := projBlowup_univProp_affine L hT
  exact ⟨φ, hφ.1, fun φ' hφ' ↦ huniq φ' ⟨hφ'⟩⟩

/-- Canonical universal morphism `T ⟶ BlMu L` over `Spec A` for any `Spec A`-scheme `T` on which
`locToClos A L` pulls back to a Cartier centre. -/
noncomputable def blMuLift {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L))) : T ⟶ BlMu L :=
  (projBlowup_univProp_affine L hT).choose

/-- `blMuLift L hT` commutes with the structure morphisms to `Spec A`. -/
@[reassoc]
theorem blMuLift_over {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L))) :
    blMuLift L hT ≫ BlMu L ↘ Spec A = T ↘ Spec A :=
  (projBlowup_univProp_affine L hT).choose_spec.1.1

/-- `blMuLift L hT` is a morphism over `Spec A`. -/
theorem blMuLift_isOver {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L))) :
    (blMuLift L hT).IsOver (Spec A) :=
  (projBlowup_univProp_affine L hT).choose_spec.1

/-- Register `blMuLift_isOver` for `Over` typeclass synthesis. -/
instance instIsOverBlMuLift {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L))) :
    (blMuLift L hT).IsOver (Spec A) :=
  blMuLift_isOver L hT

/-- Uniqueness of `blMuLift L hT`: any `Spec A`-morphism `φ' : T ⟶ BlMu L` equals `blMuLift L hT`.
-/
theorem blMuLift_unique {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (hT : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L)))
    (φ' : T ⟶ BlMu L) (hφ' : φ'.IsOver (Spec A)) :
    φ' = blMuLift L hT :=
  (projBlowup_univProp_affine L hT).choose_spec.2 φ' hφ'

/-- Universal-property package (`conceptual_blowup`, §4.4) for the blowup of a scheme `X` along a
centre `Z : Clos X`: an `X`-scheme on which `Z` pulls back to a Cartier centre and which is
terminal among all `X`-schemes with that property. -/
structure ConceptualBlowup {X : Scheme.{u}} (Z : Clos.{u, w} X) where
  /-- Underlying blowup scheme. -/
  scheme : Scheme.{u}
  /-- Canonical `X`-scheme structure on `scheme`. -/
  [over : scheme.Over X]
  /-- The centre `Z` pulled back to `scheme` is Cartier. -/
  isCars : IsCars (pullbackClos (scheme ↘ X) Z)
  /-- Universal morphism from any `X`-scheme `T` on which `Z` becomes Cartier. -/
  hom (T : Scheme.{u}) [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) : T ⟶ scheme
  /-- Compatibility of `hom T hT` with the structure morphisms to `X`. -/
  hom_isOver (T : Scheme.{u}) [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    (hom T hT).IsOver X
  /-- Uniqueness of `X`-morphisms `T ⟶ scheme`. -/
  hom_uniq (T : Scheme.{u}) [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    ∀ φ' : T ⟶ scheme, φ'.IsOver X → φ' = hom T hT

/-- Expose the `X`-scheme structure on `B.scheme` for `B : ConceptualBlowup Z`. -/
instance instOverConceptualBlowup {X : Scheme.{u}} {Z : Clos.{u, w} X}
    (B : ConceptualBlowup Z) : B.scheme.Over X :=
  B.over

namespace ConceptualBlowup

/-- Register `(B.hom T hT).IsOver X` as an instance. -/
instance instIsOverHom {X : Scheme.{u}} {Z : Clos.{u, w} X} (B : ConceptualBlowup Z)
    (T : Scheme.{u}) [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    (B.hom T hT).IsOver X :=
  B.hom_isOver T hT

/-- `B.hom T hT` commutes with the structure morphisms to `X`. -/
@[reassoc]
theorem hom_over {X : Scheme.{u}} {Z : Clos.{u, w} X} (B : ConceptualBlowup Z)
    (T : Scheme.{u}) [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    B.hom T hT ≫ B.scheme ↘ X = T ↘ X :=
  (B.hom_isOver T hT).1

end ConceptualBlowup

/-- Theorem `thm:aff-main`: the affine blowup `BlMu L` packaged as a `ConceptualBlowup` of
`locToClos A L` over `Spec A`. -/
noncomputable def blMuConceptualBlowup {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) : ConceptualBlowup (locToClos A L) where
  scheme := BlMu L
  isCars := isCars_pullback_blMu L
  hom _ _ hT := blMuLift L hT
  hom_isOver _ _ hT := blMuLift_isOver L hT
  hom_uniq _ _ hT φ' hφ' := blMuLift_unique L hT φ' hφ'

/-! ### 4. Base change along open immersions (§4.5 `prop:bc`) -/

private theorem isCars_pullback_snd_blMu_open {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (φ : A ⟶ B) [IsOpenImmersion (Spec.map φ)] (L : ι → Ideal A) :
    IsCars (pullbackClos (pullback.snd (BlMu L ↘ Spec A) (Spec.map φ))
      (locToClos B (fun i : ι ↦ (L i).map φ.hom))) := by
  have h1 : IsCars (pullbackClos
      (pullback.fst (BlMu L ↘ Spec A) (Spec.map φ) ≫ BlMu L ↘ Spec A) (locToClos A L)) :=
    isCars_pullback_flat_blMu L (pullback.fst (BlMu L ↘ Spec A) (Spec.map φ))
  rwa [pullbackClos_congr pullback.condition, pullbackClos_comp, locToClos_baseChange] at h1

private theorem isCars_blMu_map_comp_open {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (φ : A ⟶ B) (L : ι → Ideal A) :
    IsCars (pullbackClos (BlMu (fun i : ι ↦ (L i).map φ.hom) ↘ Spec B ≫ Spec.map φ)
      (locToClos A L)) := by
  rw [pullbackClos_comp, locToClos_baseChange]
  exact isCars_pullback_blMu (fun i : ι ↦ (L i).map φ.hom)

/-- Canonical isomorphism `BlMu L ×_{Spec A} Spec B ≅ BlMu (fun i ↦ (L i).map φ.hom)` over
`Spec B` when `Spec.map φ : Spec B ⟶ Spec A` is an open immersion (§4.5 `prop:bc`). -/
noncomputable def baseChangeBlMuOpenIso {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (φ : A ⟶ B) [IsOpenImmersion (Spec.map φ)] (L : ι → Ideal A) :
    pullback (BlMu L ↘ Spec A) (Spec.map φ) ≅ BlMu (fun i : ι ↦ (L i).map φ.hom) where
  hom := (existsUnique_blMu_hom_of_comp (fun i : ι ↦ (L i).map φ.hom)
    (pullback.snd (BlMu L ↘ Spec A) (Spec.map φ)) (isCars_pullback_snd_blMu_open φ L)).choose
  inv := pullback.lift
    ((existsUnique_blMu_hom_of_comp L
      (BlMu (fun i : ι ↦ (L i).map φ.hom) ↘ Spec B ≫ Spec.map φ)
      (isCars_blMu_map_comp_open φ L)).choose)
    (BlMu (fun i : ι ↦ (L i).map φ.hom) ↘ Spec B)
    (existsUnique_blMu_hom_of_comp L
      (BlMu (fun i : ι ↦ (L i).map φ.hom) ↘ Spec B ≫ Spec.map φ)
      (isCars_blMu_map_comp_open φ L)).choose_spec.1
  hom_inv_id := by
    let L' : ι → Ideal B := fun i ↦ (L i).map φ.hom
    let pr₁ := pullback.fst (BlMu L ↘ Spec A) (Spec.map φ)
    let pr₂ := pullback.snd (BlMu L ↘ Spec A) (Spec.map φ)
    have hf :=
      (existsUnique_blMu_hom_of_comp L' pr₂ (isCars_pullback_snd_blMu_open φ L)).choose_spec.1
    have hψ := (existsUnique_blMu_hom_of_comp L (BlMu L' ↘ Spec B ≫ Spec.map φ)
      (isCars_blMu_map_comp_open φ L)).choose_spec.1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine blMu_hom_ext_of_comp L (pr₁ ≫ BlMu L ↘ Spec A)
        (isCars_pullback_flat_blMu L pr₁) ?_ rfl
      rw [Category.assoc, hψ, ← Category.assoc, hf, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, hf, Category.id_comp]
  inv_hom_id := by
    let L' : ι → Ideal B := fun i ↦ (L i).map φ.hom
    let pr₂ := pullback.snd (BlMu L ↘ Spec A) (Spec.map φ)
    have hf :=
      (existsUnique_blMu_hom_of_comp L' pr₂ (isCars_pullback_snd_blMu_open φ L)).choose_spec.1
    refine blMu_hom_ext_of_comp L' (BlMu L' ↘ Spec B) (isCars_pullback_blMu L') ?_
      (Category.id_comp _)
    rw [Category.assoc, hf, pullback.lift_snd]

/-- The forward direction of `baseChangeBlMuOpenIso φ L` commutes with the structure morphisms to
`Spec B`. -/
@[simp, reassoc]
theorem baseChangeBlMuOpenIso_hom_over {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (φ : A ⟶ B) [IsOpenImmersion (Spec.map φ)] (L : ι → Ideal A) :
    (baseChangeBlMuOpenIso φ L).hom ≫ BlMu (fun i : ι ↦ (L i).map φ.hom) ↘ Spec B =
      pullback.snd (BlMu L ↘ Spec A) (Spec.map φ) :=
  (existsUnique_blMu_hom_of_comp (fun i : ι ↦ (L i).map φ.hom)
    (pullback.snd (BlMu L ↘ Spec A) (Spec.map φ))
    (isCars_pullback_snd_blMu_open φ L)).choose_spec.1

/-- `(baseChangeBlMuOpenIso φ L).hom` is a morphism over `Spec B`. -/
theorem baseChangeBlMuOpenIso_hom_isOver {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (φ : A ⟶ B) [IsOpenImmersion (Spec.map φ)] (L : ι → Ideal A) :
    (baseChangeBlMuOpenIso φ L).hom.IsOver (Spec B) :=
  ⟨baseChangeBlMuOpenIso_hom_over φ L⟩

/-- The inverse of `baseChangeBlMuOpenIso φ L` followed by `pullback.snd` is the structure morphism
of `BlMu (fun i ↦ (L i).map φ.hom)` to `Spec B`. -/
@[simp, reassoc]
theorem baseChangeBlMuOpenIso_inv_snd {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (φ : A ⟶ B) [IsOpenImmersion (Spec.map φ)] (L : ι → Ideal A) :
    (baseChangeBlMuOpenIso φ L).inv ≫ pullback.snd (BlMu L ↘ Spec A) (Spec.map φ) =
      BlMu (fun i : ι ↦ (L i).map φ.hom) ↘ Spec B := by
  rw [Iso.inv_comp_eq, baseChangeBlMuOpenIso_hom_over]

/-- Proposition `prop:bc`: for a ring morphism `φ : A ⟶ B` such that `Spec.map φ` is an open
immersion, there is a unique isomorphism
`BlMu L ×_{Spec A} Spec B ≅ BlMu (fun i ↦ (L i).map φ.hom)` over `Spec B`. -/
theorem baseChange_blMu_open {A B : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (φ : A ⟶ B) [IsOpenImmersion (Spec.map φ)] (L : ι → Ideal A) :
    ∃! e : pullback (BlMu L ↘ Spec A) (Spec.map φ) ≅ BlMu (fun i : ι ↦ (L i).map φ.hom),
      e.hom.IsOver (Spec B) := by
  refine ⟨baseChangeBlMuOpenIso φ L, baseChangeBlMuOpenIso_hom_isOver φ L, fun e he ↦ Iso.ext ?_⟩
  exact blMu_hom_ext_of_comp (fun i : ι ↦ (L i).map φ.hom)
    (pullback.snd (BlMu L ↘ Spec A) (Spec.map φ))
    (isCars_pullback_snd_blMu_open φ L) he.1 (baseChangeBlMuOpenIso_hom_over φ L)

/-- `[Algebra A B]` `Over`-form of Proposition `prop:bc`: when `Spec B ↘ Spec A` is an open
immersion, there is a unique isomorphism
`BlMu L ×_{Spec A} Spec B ≅ BlMu (fun i ↦ Ideal.map (algebraMap A B) (L i))` over `Spec B`. -/
theorem baseChange_blMu_open_over (A B : CommRingCat.{u}) [Algebra A B] {ι : Type v} [Finite ι]
    [IsOpenImmersion (Spec B ↘ Spec A)] (L : ι → Ideal A) :
    ∃! e : pullback (BlMu L ↘ Spec A) (Spec B ↘ Spec A) ≅
        BlMu (fun i : ι ↦ Ideal.map (algebraMap A B) (L i)),
      e.hom.IsOver (Spec B) := by
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A B)
  have h_over : Spec B ↘ Spec A = Spec.map φ := AlgebraicGeometry.specOverSpec_over
  have _ : IsOpenImmersion (Spec.map φ) := h_over ▸ inferInstance
  let cIso : pullback (BlMu L ↘ Spec A) (Spec B ↘ Spec A) ≅
      pullback (BlMu L ↘ Spec A) (Spec.map φ) :=
    pullback.congrHom rfl h_over
  obtain ⟨e₀, he₀, huniq₀⟩ := baseChange_blMu_open φ L
  have he₀_c : (cIso ≪≫ e₀).hom.IsOver (Spec B) := ⟨by
    change cIso.hom ≫ e₀.hom ≫ BlMu _ ↘ Spec B = pullback.snd _ _
    rw [he₀.1]; simp [cIso]⟩
  refine ⟨cIso ≪≫ e₀, he₀_c, fun e he ↦ Iso.ext ?_⟩
  have he' : (cIso.symm ≪≫ e).hom.IsOver (Spec B) := ⟨by
    change cIso.inv ≫ e.hom ≫ BlMu _ ↘ Spec B = pullback.snd _ _
    rw [he.1]; simp [cIso]⟩
  have h1 := congrArg (cIso.hom ≫ ·) (congrArg Iso.hom (huniq₀ (cIso.symm ≪≫ e) he'))
  dsimp only [Iso.trans_hom, Iso.symm_hom] at h1 ⊢
  rwa [Iso.hom_inv_id_assoc] at h1

end Papers.arxiv_2609_28489
