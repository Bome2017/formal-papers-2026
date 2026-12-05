module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Tract
public import PaperLib.Combinatorics.MatroidHodge.LorentzianTruncation
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2608_17130.GeneratingFunctions
public import Papers.arxiv_2608_17130.RetractionSections
public import Papers.arxiv_2608_17130.TractFoundations

/-!
# Representations of Embedded Minors and Caged Retractions

Formalizes Theorem 7.3, Corollary 7.4, Theorem 7.5, Corollary 7.6, and the concluding
functoriality/section-independence remark from Section 7 of Ari Pomeranz,
*Caged Retractions of Polymatroids* (`arXiv:2608.17130`).

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{theorem:embedded_minors_preserve_representations}` (Theorem 7.3):
  `isStrongGPGenFun_gfDelete`, `isStrongGPGenFun_gfContract`, `isStrongGPGenFun_gfTranslate`,
  `foundationDeleteHom`, `foundationContractHom`, `foundationTranslateHom`,
  `repToFoundationHom_gfDelete`, `repToFoundationHom_gfContract`,
  `repToFoundationHom_gfTranslate`, `embedded_minors_preserve_representations`.
- `\label{corollary:section_retraction_representation}` (Corollary 7.4):
  `isStrongGPGenFun_gfRetract`, `foundationRetractHom`, `repToFoundationHom_gfRetract`.
- `\label{theorem:representations_projective_equivalence}`, and concluding remark
  (Theorem 7.5 & Corollary 7.6): `representations_projective_equivalence`,
  `projEquiv_of_representation_sections`, `all_representation_sections_projectively_equiv`,
  `exists_units_smul_of_representation_sections`, `foundationRetractHom_eq_of_section`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130
public section
open Set Function
open scoped BigOperators

/-! ### 1. Representation Foundation Homomorphisms and Functoriality -/

section FoundationFunctoriality

private def setCastEquiv {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma pi_le_apply {n : ℕ} {a b : Fin n → ℕ} (h : a ≤ b) (r : Fin n) : a r ≤ b r := h r

private lemma prod_mapDomain_zpow {α β M : Type*} [CommGroup M] (f : α → β) (v : α →₀ ℤ)
    (u : β → M) :
    ∏ b ∈ (v.mapDomain f).support, (u b) ^ ((v.mapDomain f) b) =
      ∏ a ∈ v.support, (u (f a)) ^ (v a) := by
  change (v.mapDomain f).prod (fun b c ↦ (u b) ^ c) = v.prod (fun a c ↦ (u (f a)) ^ c)
  exact Finsupp.prod_mapDomain_index (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)

/-- Canonical `TractEquiv` identifying polymatroid foundations of equal M-convex sets. -/
noncomputable def foundationCongr {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)} (hEq : J₁ = J₂)
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) :
    Hyperstructure.TractEquiv (PolymatroidFoundation J₁ hJ₁) (PolymatroidFoundation J₂ hJ₂) := by
  subst hEq; exact Hyperstructure.TractEquiv.refl _

@[simp] theorem foundationCongr_rfl {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    foundationCongr rfl hJ hJ = Hyperstructure.TractEquiv.refl _ := by
  unfold foundationCongr; rfl

private lemma foundationCongr_foundationOfGroup {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)} (hEq : J₁ = J₂)
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂)
    (g : Multiplicative (CrossRatioAddGroup J₁)) :
    (foundationCongr hEq hJ₁ hJ₂).toTractHom
      (PolymatroidFoundation.foundationOfGroup J₁ hJ₁ g) =
      PolymatroidFoundation.foundationOfGroup J₂ hJ₂
        (Multiplicative.ofAdd
          ⟨(Multiplicative.toAdd g).1.mapDomain (setCastEquiv hEq),
            mem_crossRatioAddGroup_iff.mpr
              ⟨by simpa [Finsupp.sum_mapDomain_index] using
                    (mem_crossRatioAddGroup_iff.mp (Multiplicative.toAdd g).2).1,
               fun i ↦ by
                 rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
                 exact (mem_crossRatioAddGroup_iff.mp (Multiplicative.toAdd g).2).2 i⟩⟩) := by
  rcases hEq with rfl
  have hh : hJ₁ = hJ₂ := Subsingleton.elim _ _; subst hh
  rw [foundationCongr_rfl, Hyperstructure.TractEquiv.toTractHom_apply,
    Hyperstructure.TractEquiv.refl_apply]
  congr 2; apply Multiplicative.toAdd.injective; apply Subtype.ext
  change (Multiplicative.toAdd g).1 = (Multiplicative.toAdd g).1.mapDomain (setCastEquiv rfl)
  have hid : (setCastEquiv (rfl : J₁ = J₁) : J₁ → J₁) = id := rfl
  rw [hid, Finsupp.mapDomain_id]

private lemma crossRatioUnit_congr {n : ℕ} {J : Set (Fin n → ℕ)}
    {γ₁ η₁ γ₀ η₀ γ₁' η₁' γ₀' η₀' : Fin n → ℕ}
    {hγ₁ : γ₁ ∈ J} {hη₁ : η₁ ∈ J} {hγ₀ : γ₀ ∈ J} {hη₀ : η₀ ∈ J} {heq : γ₁ + η₁ = γ₀ + η₀}
    (h1 : γ₁ = γ₁') (h2 : η₁ = η₁') (h3 : γ₀ = γ₀') (h4 : η₀ = η₀')
    (hγ₁' : γ₁' ∈ J) (hη₁' : η₁' ∈ J) (hγ₀' : γ₀' ∈ J) (hη₀' : η₀' ∈ J)
    (heq' : γ₁' + η₁' = γ₀' + η₀') :
    crossRatioUnit γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq =
      crossRatioUnit γ₁' η₁' γ₀' η₀' hγ₁' hη₁' hγ₀' hη₀' heq' := by
  subst h1; subst h2; subst h3; subst h4; rfl

private noncomputable def repUnit {n : ℕ} {F : Type*} [GroupWithZero F] (f : ExpGenFun n F)
    (α : f.supp) : Fˣ :=
  Units.mk0 (f.coeff α.1) (ExpGenFun.coeff_ne_zero_of_mem_supp α.2)

/-- Group homomorphism $G_{\mathrm{supp}(f)} \to F^\times$ induced by the coefficients of $f$. -/
noncomputable def repCrossRatioHom {n : ℕ} {F : Type*} [CommGroupWithZero F] (f : ExpGenFun n F) :
    Multiplicative (CrossRatioAddGroup f.supp) →* Fˣ where
  toFun g :=
    ∏ α ∈ (Multiplicative.toAdd g).1.support, (repUnit f α) ^ ((Multiplicative.toAdd g).1 α)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    classical
    let a := (Multiplicative.toAdd g₁).1; let b := (Multiplicative.toAdd g₂).1
    let S := a.support ∪ b.support
    have heq_ab : ∏ α ∈ (a + b).support, (repUnit f α) ^ ((a + b) α) =
        ∏ α ∈ S, (repUnit f α) ^ ((a + b) α) :=
      Finset.prod_subset Finsupp.support_add fun α _ hα ↦ by
        rw [Finsupp.notMem_support_iff.mp hα, zpow_zero]
    have heq_a : ∏ α ∈ a.support, (repUnit f α) ^ (a α) = ∏ α ∈ S, (repUnit f α) ^ (a α) :=
      Finset.prod_subset Finset.subset_union_left fun α _ hα ↦ by
        rw [Finsupp.notMem_support_iff.mp hα, zpow_zero]
    have heq_b : ∏ α ∈ b.support, (repUnit f α) ^ (b α) = ∏ α ∈ S, (repUnit f α) ^ (b α) :=
      Finset.prod_subset Finset.subset_union_right fun α _ hα ↦ by
        rw [Finsupp.notMem_support_iff.mp hα, zpow_zero]
    change ∏ α ∈ (a + b).support, (repUnit f α) ^ ((a + b) α) =
      (∏ α ∈ a.support, (repUnit f α) ^ (a α)) * (∏ α ∈ b.support, (repUnit f α) ^ (b α))
    rw [heq_ab, heq_a, heq_b, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ by rw [Finsupp.add_apply, zpow_add]

lemma repCrossRatioHom_crossRatioUnit {n : ℕ} {F : Type*} [CommGroupWithZero F]
    (f : ExpGenFun n F) (γ₁ η₁ γ₀ η₀ : Fin n → ℕ)
    (hγ₁ : γ₁ ∈ f.supp) (hη₁ : η₁ ∈ f.supp) (hγ₀ : γ₀ ∈ f.supp) (hη₀ : η₀ ∈ f.supp)
    (heq : γ₁ + η₁ = γ₀ + η₀) :
    (repCrossRatioHom f (crossRatioUnit γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq) : F) =
      f.coeff γ₁ * f.coeff η₁ * (f.coeff γ₀)⁻¹ * (f.coeff η₀)⁻¹ := by
  classical
  let p₁ : f.supp := ⟨γ₁, hγ₁⟩; let p₂ : f.supp := ⟨η₁, hη₁⟩
  let q₁ : f.supp := ⟨γ₀, hγ₀⟩; let q₂ : f.supp := ⟨η₀, hη₀⟩
  let S : Finset f.supp := {p₁, p₂, q₁, q₂}
  let w : f.supp →₀ ℤ :=
    Finsupp.single p₁ 1 + Finsupp.single p₂ 1 + (-Finsupp.single q₁ 1) + (-Finsupp.single q₂ 1)
  have hsub : w.support ⊆ S := by
    intro x hx
    simp only [w, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.neg_apply,
      Finsupp.single_apply] at hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] at hx
  have hprod_S : ∏ α ∈ w.support, (repUnit f α) ^ (w α) = ∏ α ∈ S, (repUnit f α) ^ (w α) :=
    Finset.prod_subset hsub fun α _ hα ↦ by rw [Finsupp.notMem_support_iff.mp hα, zpow_zero]
  have hsingle : ∀ (p : f.supp) (c : ℤ), p ∈ S →
      ∏ α ∈ S, (repUnit f α) ^ ((Finsupp.single p c) α) = (repUnit f p) ^ c := fun p c hp ↦
    (Finset.prod_eq_single p (fun α _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd hp hnot)).trans (by simp)
  have hval : repCrossRatioHom f (crossRatioUnit γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq) =
      repUnit f p₁ * repUnit f p₂ * (repUnit f q₁)⁻¹ * (repUnit f q₂)⁻¹ := by
    unfold repCrossRatioHom; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [crossRatioUnit_toAdd, crossRatioVec_val]
    change ∏ α ∈ w.support, (repUnit f α) ^ (w α) = _; rw [hprod_S]
    have hsplit : ∏ α ∈ S, (repUnit f α) ^ (w α) =
        (∏ α ∈ S, (repUnit f α) ^ ((Finsupp.single p₁ (1 : ℤ)) α)) *
          (∏ α ∈ S, (repUnit f α) ^ ((Finsupp.single p₂ (1 : ℤ)) α)) *
          (∏ α ∈ S, (repUnit f α) ^ ((Finsupp.single q₁ (-1 : ℤ)) α)) *
          (∏ α ∈ S, (repUnit f α) ^ ((Finsupp.single q₂ (-1 : ℤ)) α)) := by
      simp only [w, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [← zpow_add, ← zpow_add, ← zpow_add]; congr 1
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [hsplit, hsingle p₁ 1 (by simp [S]), hsingle p₂ 1 (by simp [S]),
      hsingle q₁ (-1) (by simp [S]), hsingle q₂ (-1) (by simp [S]),
      zpow_one, zpow_one, zpow_neg_one, zpow_neg_one]
  rw [hval]; simp [repUnit, p₁, p₂, q₁, q₂]

private lemma repCrossRatioHom_maps_ideal {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f)
    (x : MonoidAlgebra ℕ (Multiplicative (CrossRatioAddGroup f.supp)))
    (hx : x ∈ foundationIdeal f.supp) :
    MonoidAlgebra.mapDomainRingHom ℕ (repCrossRatioHom f) x ∈ Hyperstructure.Tract.nullIdeal := by
  classical
  have hle : foundationIdeal f.supp ≤
      Ideal.comap (MonoidAlgebra.mapDomainRingHom ℕ (repCrossRatioHom f))
        Hyperstructure.Tract.nullIdeal := by
    rw [foundationIdeal_le_iff]; refine ⟨?_, fun s α i j k₀ hval hγ₀ hη₀ ↦ ?_⟩
    · rw [Ideal.mem_comap]; change MonoidAlgebra.mapDomainRingHom ℕ (repCrossRatioHom f) (1 + 1) ∈ _
      rw [map_add, map_one]
      have h11 := Hyperstructure.Tract.add_neg_mem_nullIdeal (1 : F)
      rwa [← hf.isNearIdempotent.one_eq_neg_one, Hyperstructure.toFormalSum_one] at h11
    · rw [Ideal.mem_comap]
      let U : F := f.coeff (gpLeftVec α i k₀) * f.coeff (gpRightVec α i j k₀)
      have hU : U ≠ 0 := mul_ne_zero (ExpGenFun.coeff_ne_zero_of_mem_supp hγ₀)
        (ExpGenFun.coeff_ne_zero_of_mem_supp hη₀)
      rw [← Hyperstructure.mul_mem_nullIdeal_iff_of_ne_zero hU]
      have hsum : Hyperstructure.toFormalSum U *
          MonoidAlgebra.mapDomainRingHom ℕ (repCrossRatioHom f)
            (normalizedGPRel f.supp s α i j k₀ hγ₀ hη₀) =
          ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
            (f.coeff (gpLeftVec α i k) * f.coeff (gpRightVec α i j k)) := by
        rw [normalizedGPRel_eq_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
            ← Hyperstructure.toFormalSum_coe_units, ← Hyperstructure.toFormalSum_mul,
            repCrossRatioHom_crossRatioUnit]
          congr 1; dsimp only [U]
          have hc0 : f.coeff (gpLeftVec α i k₀) ≠ 0 := ExpGenFun.coeff_ne_zero_of_mem_supp hγ₀
          have hd0 : f.coeff (gpRightVec α i j k₀) ≠ 0 := ExpGenFun.coeff_ne_zero_of_mem_supp hη₀
          calc f.coeff (gpLeftVec α i k₀) * f.coeff (gpRightVec α i j k₀) *
                (f.coeff (gpLeftVec α i k) * f.coeff (gpRightVec α i j k) *
                  (f.coeff (gpLeftVec α i k₀))⁻¹ * (f.coeff (gpRightVec α i j k₀))⁻¹)
              = f.coeff (gpLeftVec α i k) * f.coeff (gpRightVec α i j k) *
                  ((f.coeff (gpLeftVec α i k₀) * (f.coeff (gpLeftVec α i k₀))⁻¹) *
                    (f.coeff (gpRightVec α i j k₀) * (f.coeff (gpRightVec α i j k₀))⁻¹)) := by
                  ac_rfl
            _ = f.coeff (gpLeftVec α i k) * f.coeff (gpRightVec α i j k) := by
                  rw [mul_inv_cancel₀ hc0, mul_inv_cancel₀ hd0, mul_one, mul_one]
        · rw [map_zero, mul_zero]; symm
          by_cases hγ : gpLeftVec α i k ∈ f.supp
          · have hη : gpRightVec α i j k ∉ f.supp := fun hη ↦ hk ⟨hγ, hη⟩
            rw [ExpGenFun.coeff_eq_zero_of_notMem_supp hη, mul_zero,
              Hyperstructure.toFormalSum_zero]
          · rw [ExpGenFun.coeff_eq_zero_of_notMem_supp hγ, zero_mul,
              Hyperstructure.toFormalSum_zero]
      rw [hsum]
      obtain ⟨hs2, hsr, hα, hmin, hmax⟩ := (isValidGPParams_def _ _ _ _ _).mp hval
      exact ((isStrongGPRelation_def _ _).mp hf.isStrongGPRelation) s hs2 hsr α hα i j hmin hmax
  exact hle hx

/-- Canonical `TractHom` $F_{\mathrm{supp}(f)} \to F$ induced by a strong GP representation $f$. -/
noncomputable def repToFoundationHom {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) :
    Hyperstructure.TractHom (PolymatroidFoundation f.supp hf.isMConvexGenFun.isMConvexSet) F :=
  PolymatroidFoundation.liftHom hf.isMConvexGenFun.isMConvexSet
    hf.isNearIdempotent.one_eq_neg_one (repCrossRatioHom f) (repCrossRatioHom_maps_ideal hf)

@[simp] theorem repToFoundationHom_foundationOfGroup {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f)
    (g : Multiplicative (CrossRatioAddGroup f.supp)) :
    repToFoundationHom hf (PolymatroidFoundation.foundationOfGroup f.supp
      hf.isMConvexGenFun.isMConvexSet g) = (repCrossRatioHom f g : F) :=
  PolymatroidFoundation.liftHom_foundationOfGroup _ _ _ _ g

/-- Unit rescaling `u • f` induces the same foundation homomorphism as `f`. -/
theorem repToFoundationHom_units_smul {n : ℕ} {F : Type*} [Hyperstructure.Tract F] (u : Fˣ)
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) :
    repToFoundationHom (hf.units_smul u) =
      (repToFoundationHom hf).comp
        (foundationCongr (ExpGenFun.supp_units_smul u f)
          (hf.units_smul u).isMConvexGenFun.isMConvexSet
          hf.isMConvexGenFun.isMConvexSet).toTractHom := by
  classical
  apply PolymatroidFoundation.tractHom_ext; intro g
  rw [repToFoundationHom_foundationOfGroup, Hyperstructure.TractHom.comp_apply,
    foundationCongr_foundationOfGroup, repToFoundationHom_foundationOfGroup]
  congr 1
  let m := Multiplicative.toAdd g; let e := setCastEquiv (ExpGenFun.supp_units_smul u f)
  have hunit : ∀ α : (u • f).supp, repUnit (u • f) α = u * repUnit f (e α) := fun α ↦ by
    ext; simp [repUnit, ExpGenFun.coeff_units_smul, e, setCastEquiv]
  change ∏ α ∈ m.1.support, (repUnit (u • f) α) ^ (m.1 α) =
    ∏ β ∈ (m.1.mapDomain e).support, (repUnit f β) ^ ((m.1.mapDomain e) β)
  rw [prod_mapDomain_zpow]
  have hprod : ∏ α ∈ m.1.support, (repUnit (u • f) α) ^ (m.1 α) =
      (∏ α ∈ m.1.support, u ^ (m.1 α)) * ∏ α ∈ m.1.support, (repUnit f (e α)) ^ (m.1 α) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ by rw [hunit α, mul_zpow]
  have zpow_sum_eq : ∀ s : Finset (u • f).supp, ∏ α ∈ s, u ^ (m.1 α) = u ^ (∑ α ∈ s, m.1 α) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hu1 : ∏ α ∈ m.1.support, u ^ (m.1 α) = 1 := by
    rw [zpow_sum_eq]
    have hsum : ∑ α ∈ m.1.support, m.1 α = 0 := (mem_crossRatioAddGroup_iff.mp m.2).1
    rw [hsum, zpow_zero]
  rw [hprod, hu1, one_mul]

/-- Pushforward of a strong GP representation along a `TractHom`. -/
theorem IsStrongGPGenFun.mapCoeff {n : ℕ} {F₁ F₂ : Type*} [Hyperstructure.Tract F₁]
    [Hyperstructure.Tract F₂] (φ : Hyperstructure.TractHom F₁ F₂) {f : ExpGenFun n F₁}
    (hf : IsStrongGPGenFun f) : IsStrongGPGenFun (ExpGenFun.mapCoeff φ f) := by
  rw [isStrongGPGenFun_def]
  refine ⟨φ.isNearIdempotent hf.isNearIdempotent,
    (isMConvexGenFun_mapCoeff_iff φ f).mpr hf.isMConvexGenFun, ?_⟩
  rw [ExpGenFun.supp_mapCoeff, isStrongGPRelation_def]
  intro s hs2 hsr α hα i j hmin hmax
  have hsum : ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
      ((ExpGenFun.mapCoeff φ f).coeff (gpLeftVec α i k) *
        (ExpGenFun.mapCoeff φ f).coeff (gpRightVec α i j k)) =
      φ.mapFormalSum (∑ k : Fin (s + 1), Hyperstructure.toFormalSum
        (f.coeff (gpLeftVec α i k) * f.coeff (gpRightVec α i j k))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ExpGenFun.coeff_mapCoeff, ExpGenFun.coeff_mapCoeff, ← map_mul φ,
      ← φ.mapFormalSum_toFormalSum]
  rw [hsum]
  exact φ.map_nullIdeal
    (((isStrongGPRelation_def _ _).mp hf.isStrongGPRelation) s hs2 hsr α hα i j hmin hmax)

/-- Naturality of `repToFoundationHom` under tract homomorphisms `φ : TractHom F₁ F₂`. -/
theorem repToFoundationHom_mapCoeff {n : ℕ} {F₁ F₂ : Type*} [Hyperstructure.Tract F₁]
    [Hyperstructure.Tract F₂] (φ : Hyperstructure.TractHom F₁ F₂) {f : ExpGenFun n F₁}
    (hf : IsStrongGPGenFun f) :
    φ.comp (repToFoundationHom hf) =
      (repToFoundationHom (hf.mapCoeff φ)).comp
        (foundationCongr (ExpGenFun.supp_mapCoeff φ f).symm
          hf.isMConvexGenFun.isMConvexSet
          (hf.mapCoeff φ).isMConvexGenFun.isMConvexSet).toTractHom := by
  apply PolymatroidFoundation.tractHom_ext; intro g
  have hsupp := ExpGenFun.supp_mapCoeff φ f
  rw [Hyperstructure.TractHom.comp_apply, repToFoundationHom_foundationOfGroup,
    Hyperstructure.TractHom.comp_apply, foundationCongr_foundationOfGroup,
    repToFoundationHom_foundationOfGroup]
  let m := Multiplicative.toAdd g; let e := setCastEquiv hsupp.symm
  let uφ : F₁ˣ →* F₂ˣ := Units.map φ.toMonoidWithZeroHom.toMonoidHom
  have hunit : ∀ α : f.supp, repUnit (ExpGenFun.mapCoeff φ f) (e α) = uφ (repUnit f α) :=
    fun α ↦ by ext; simp [repUnit, uφ, e, setCastEquiv, ExpGenFun.coeff_mapCoeff]
  change φ ((∏ α ∈ m.1.support, (repUnit f α) ^ (m.1 α) : F₁ˣ) : F₁) =
    ((∏ β ∈ (m.1.mapDomain e).support, (repUnit (ExpGenFun.mapCoeff φ f) β) ^
      ((m.1.mapDomain e) β) : F₂ˣ) : F₂)
  have huφ_val : ∀ u : F₁ˣ, ((uφ u : F₂ˣ) : F₂) = φ (u : F₁) := fun _ ↦ rfl
  rw [← huφ_val, map_prod]; congr 1; rw [prod_mapDomain_zpow]
  exact Finset.prod_congr rfl fun α _ ↦ by rw [map_zpow, ← hunit α]

/-- Induced `AddMonoidHom` on cross-ratio groups from an affine-linear coordinate embedding
`emb : J₁ → J₂` with `(emb β r : ℤ) = (β r : ℤ) + d r`. -/
noncomputable def crossRatioEmbAddHom {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (emb : J₁ → J₂) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r) :
    CrossRatioAddGroup J₁ →+ CrossRatioAddGroup J₂ where
  toFun m := ⟨m.1.mapDomain emb, mem_crossRatioAddGroup_iff.mpr
    ⟨by rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact (mem_crossRatioAddGroup_iff.mp m.2).1,
     fun i ↦ by
      have hm := mem_crossRatioAddGroup_iff.mp m.2
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      have hsum : m.1.sum (fun β c ↦ c * ((emb β).1 i : ℤ)) =
          m.1.sum (fun β c ↦ c * (β.1 i : ℤ)) + m.1.sum (fun _ c ↦ c) * d i := by
        rw [Finsupp.sum_mul, ← Finsupp.sum_add]
        exact Finsupp.sum_congr fun β _ ↦ by rw [hemb β i]; ring
      rw [hsum, hm.2 i, hm.1, zero_mul, add_zero]⟩⟩
  map_zero' := by apply Subtype.ext; ext x; simp
  map_add' a b := by apply Subtype.ext; ext x; simp [Finsupp.mapDomain_add]

private lemma crossRatioEmbAddHom_val {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (emb : J₁ → J₂) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r)
    (m : CrossRatioAddGroup J₁) :
    (crossRatioEmbAddHom emb d hemb m).1 = m.1.mapDomain emb := rfl

private lemma mapDomain_neg_int {α β : Type*} (f : α → β) (v : α →₀ ℤ) :
    (-v).mapDomain f = -(v.mapDomain f) := by
  rw [Finsupp.mapDomain, Finsupp.mapDomain, Finsupp.sum_neg_index (fun _ ↦ Finsupp.single_zero _)]
  simp_rw [Finsupp.single_neg]; exact Finsupp.sum_neg

private lemma crossRatioEmbAddHom_crossRatioUnit {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (emb : J₁ → J₂) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r)
    {γ₁ η₁ γ₀ η₀ : Fin n → ℕ} (hγ₁ : γ₁ ∈ J₁) (hη₁ : η₁ ∈ J₁) (hγ₀ : γ₀ ∈ J₁) (hη₀ : η₀ ∈ J₁)
    (heq₁ : γ₁ + η₁ = γ₀ + η₀)
    {γ₁' η₁' γ₀' η₀' : Fin n → ℕ} (hγ₁' : γ₁' ∈ J₂) (hη₁' : η₁' ∈ J₂)
    (hγ₀' : γ₀' ∈ J₂) (hη₀' : η₀' ∈ J₂) (heq₂ : γ₁' + η₁' = γ₀' + η₀')
    (e1 : (emb ⟨γ₁, hγ₁⟩).1 = γ₁') (e2 : (emb ⟨η₁, hη₁⟩).1 = η₁')
    (e3 : (emb ⟨γ₀, hγ₀⟩).1 = γ₀') (e4 : (emb ⟨η₀, hη₀⟩).1 = η₀') :
    AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb)
      (crossRatioUnit γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq₁) =
      crossRatioUnit γ₁' η₁' γ₀' η₀' hγ₁' hη₁' hγ₀' hη₀' heq₂ := by
  have he1 : emb ⟨γ₁, hγ₁⟩ = ⟨γ₁', hγ₁'⟩ := Subtype.ext e1
  have he2 : emb ⟨η₁, hη₁⟩ = ⟨η₁', hη₁'⟩ := Subtype.ext e2
  have he3 : emb ⟨γ₀, hγ₀⟩ = ⟨γ₀', hγ₀'⟩ := Subtype.ext e3
  have he4 : emb ⟨η₀, hη₀⟩ = ⟨η₀', hη₀'⟩ := Subtype.ext e4
  apply Multiplicative.toAdd.injective; apply Subtype.ext
  change (crossRatioEmbAddHom emb d hemb
      (Multiplicative.toAdd (crossRatioUnit γ₁ η₁ γ₀ η₀ hγ₁ hη₁ hγ₀ hη₀ heq₁))).1 =
    (Multiplicative.toAdd (crossRatioUnit γ₁' η₁' γ₀' η₀' hγ₁' hη₁' hγ₀' hη₀' heq₂)).1
  rw [crossRatioUnit_toAdd, crossRatioUnit_toAdd, crossRatioEmbAddHom_val, crossRatioVec_val,
    crossRatioVec_val]
  simp only [Finsupp.mapDomain_add, mapDomain_neg_int, Finsupp.mapDomain_single]
  rw [he1, he2, he3, he4]

private lemma mapDomain_normalizedGPRel_mem_of_affine {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (emb : J₁ → J₂) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r)
    {s : ℕ} {α₁ α₂ : Fin n → ℕ} {i : Fin (s + 1) → Fin n} {j : Fin (s - 1) → Fin n}
    (k₀ : Fin (s + 1)) (hval₂ : IsValidGPParams J₂ s α₂ i j)
    (hleft : ∀ (k : Fin (s + 1)) (r : Fin n),
      (gpLeftVec α₂ i k r : ℤ) = (gpLeftVec α₁ i k r : ℤ) + d r)
    (hright : ∀ (k : Fin (s + 1)) (r : Fin n),
      (gpRightVec α₂ i j k r : ℤ) = (gpRightVec α₁ i j k r : ℤ) + d r)
    (hmem : ∀ k : Fin (s + 1),
      (gpLeftVec α₁ i k ∈ J₁ ∧ gpRightVec α₁ i j k ∈ J₁) ↔
        (gpLeftVec α₂ i k ∈ J₂ ∧ gpRightVec α₂ i j k ∈ J₂))
    (hγ₀ : gpLeftVec α₁ i k₀ ∈ J₁) (hη₀ : gpRightVec α₁ i j k₀ ∈ J₁) :
    MonoidAlgebra.mapDomainRingHom ℕ
      (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
      (normalizedGPRel J₁ s α₁ i j k₀ hγ₀ hη₀) ∈ foundationIdeal J₂ := by
  classical
  obtain ⟨hγ₀', hη₀'⟩ := (hmem k₀).mp ⟨hγ₀, hη₀⟩
  suffices hEq : MonoidAlgebra.mapDomainRingHom ℕ
      (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
      (normalizedGPRel J₁ s α₁ i j k₀ hγ₀ hη₀) =
      normalizedGPRel J₂ s α₂ i j k₀ hγ₀' hη₀' by
    rw [hEq]; exact normalizedGPRel_mem_foundationIdeal J₂ hval₂ hγ₀' hη₀'
  rw [normalizedGPRel_eq_sum, normalizedGPRel_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : gpLeftVec α₁ i k ∈ J₁ ∧ gpRightVec α₁ i j k ∈ J₁
  · have hk' := (hmem k).mp hk
    rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk'),
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    congr 1
    exact crossRatioEmbAddHom_crossRatioUnit emb d hemb hk.1 hk.2 hγ₀ hη₀ _ hk'.1 hk'.2 hγ₀' hη₀' _
      (funext fun r ↦ by have h1 := hemb ⟨_, hk.1⟩ r; dsimp only at h1; have h2 := hleft k r; omega)
      (funext fun r ↦ by
        have h1 := hemb ⟨_, hk.2⟩ r; dsimp only at h1; have h2 := hright k r; omega)
      (funext fun r ↦ by have h1 := hemb ⟨_, hγ₀⟩ r; dsimp only at h1; have h2 := hleft k₀ r; omega)
      (funext fun r ↦ by
        have h1 := hemb ⟨_, hη₀⟩ r; dsimp only at h1; have h2 := hright k₀ r; omega)
  · have hk' : ¬ (gpLeftVec α₂ i k ∈ J₂ ∧ gpRightVec α₂ i j k ∈ J₂) :=
      fun h ↦ hk ((hmem k).mpr h)
    rw [dite_eq_right_of_eq_false (eq_false hk), dite_eq_right_of_eq_false (eq_false hk'), map_zero]

private lemma foundationHomOfEmb_maps_ideal {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₂ : IsMConvexSet J₂) (emb : J₁ → J₂) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r)
    (hrel : ∀ (s : ℕ) (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n)
      (k₀ : Fin (s + 1)), IsValidGPParams J₁ s α i j →
      ∀ (hγ₀ : gpLeftVec α i k₀ ∈ J₁) (hη₀ : gpRightVec α i j k₀ ∈ J₁),
        MonoidAlgebra.mapDomainRingHom ℕ
          (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
          (normalizedGPRel J₁ s α i j k₀ hγ₀ hη₀) ∈ foundationIdeal J₂) :
    ∀ x ∈ foundationIdeal J₁,
      MonoidAlgebra.mapDomainRingHom ℕ
        ((PolymatroidFoundation.foundationOfGroup J₂ hJ₂).comp
          (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))) x ∈
        Hyperstructure.Tract.nullIdeal := by
  let φ : Multiplicative (CrossRatioAddGroup J₁) →* (PolymatroidFoundation J₂ hJ₂)ˣ :=
    (PolymatroidFoundation.foundationOfGroup J₂ hJ₂).comp
      (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
  have hle : foundationIdeal J₁ ≤ Ideal.comap (MonoidAlgebra.mapDomainRingHom ℕ φ)
      Hyperstructure.Tract.nullIdeal := by
    rw [foundationIdeal_le_iff]; refine ⟨?_, fun s α i j k₀ hval hγ₀ hη₀ ↦ ?_⟩
    · rw [Ideal.mem_comap]; change MonoidAlgebra.mapDomainRingHom ℕ φ (1 + 1) ∈ _
      rw [map_add, map_one, ← Hyperstructure.toFormalSum_one]
      simpa [PolymatroidFoundation.neg_eq_self] using
        Hyperstructure.Tract.add_neg_mem_nullIdeal (1 : PolymatroidFoundation J₂ hJ₂)
    · rw [Ideal.mem_comap]; change MonoidAlgebra.mapDomainRingHom ℕ φ _ ∈ _
      rw [PolymatroidFoundation.mem_nullIdeal_iff]
      have hcomp : Hyperstructure.mapFormalSum (PolymatroidFoundation.valHom J₂ hJ₂)
          (MonoidAlgebra.mapDomainRingHom ℕ φ (normalizedGPRel J₁ s α i j k₀ hγ₀ hη₀)) =
          MonoidAlgebra.mapDomainRingHom ℕ (quotientUnitHom (foundationIdeal J₂))
            (MonoidAlgebra.mapDomainRingHom ℕ
              (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
              (normalizedGPRel J₁ s α i j k₀ hγ₀ hη₀)) := by
        rw [Hyperstructure.mapFormalSum_def, ← RingHom.comp_apply, ← RingHom.comp_apply,
          ← MonoidAlgebra.mapDomainRingHom_comp, ← MonoidAlgebra.mapDomainRingHom_comp]
        exact congrArg (fun h ↦ MonoidAlgebra.mapDomainRingHom ℕ h _)
          (MonoidHom.ext fun g ↦ Units.ext <| by
            change PolymatroidFoundation.valHom J₂ hJ₂ (φ g : PolymatroidFoundation J₂ hJ₂) = _
            rw [PolymatroidFoundation.valHom_apply]
            exact PolymatroidFoundation.val_foundationOfGroup J₂ hJ₂ _)
      rw [hcomp]; exact Ideal.mem_map_of_mem _ (hrel s α i j k₀ hval hγ₀ hη₀)
  exact fun x hx ↦ hle hx

/-- Induced `TractHom` between polymatroid foundations from an affine coordinate embedding
`emb : J₁ → J₂` that maps valid GP relations of `J₁` into `foundationIdeal J₂`. -/
noncomputable def foundationHomOfEmb {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂)
    (emb : J₁ → J₂) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r)
    (hrel : ∀ (s : ℕ) (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n)
      (k₀ : Fin (s + 1)), IsValidGPParams J₁ s α i j →
      ∀ (hγ₀ : gpLeftVec α i k₀ ∈ J₁) (hη₀ : gpRightVec α i j k₀ ∈ J₁),
        MonoidAlgebra.mapDomainRingHom ℕ
          (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
          (normalizedGPRel J₁ s α i j k₀ hγ₀ hη₀) ∈ foundationIdeal J₂) :
    Hyperstructure.TractHom (PolymatroidFoundation J₁ hJ₁) (PolymatroidFoundation J₂ hJ₂) :=
  PolymatroidFoundation.liftHom hJ₁ rfl
    ((PolymatroidFoundation.foundationOfGroup J₂ hJ₂).comp
      (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb)))
    (foundationHomOfEmb_maps_ideal hJ₂ emb d hemb hrel)

@[simp] theorem foundationHomOfEmb_foundationOfGroup {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂)
    (emb : J₁ → J₂) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r)
    (hrel : ∀ (s : ℕ) (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n)
      (k₀ : Fin (s + 1)), IsValidGPParams J₁ s α i j →
      ∀ (hγ₀ : gpLeftVec α i k₀ ∈ J₁) (hη₀ : gpRightVec α i j k₀ ∈ J₁),
        MonoidAlgebra.mapDomainRingHom ℕ
          (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
          (normalizedGPRel J₁ s α i j k₀ hγ₀ hη₀) ∈ foundationIdeal J₂)
    (g : Multiplicative (CrossRatioAddGroup J₁)) :
    foundationHomOfEmb hJ₁ hJ₂ emb d hemb hrel
      (PolymatroidFoundation.foundationOfGroup J₁ hJ₁ g) =
      (PolymatroidFoundation.foundationOfGroup J₂ hJ₂
        (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb) g) :
          PolymatroidFoundation J₂ hJ₂) :=
  PolymatroidFoundation.liftHom_foundationOfGroup hJ₁ rfl _ _ g

private lemma repToFoundationHom_comp_foundationHomOfEmb {n : ℕ} {F : Type*}
    [Hyperstructure.Tract F] {f₁ f₂ : ExpGenFun n F}
    (hf₁ : IsStrongGPGenFun f₁) (hf₂ : IsStrongGPGenFun f₂)
    {J₁ : Set (Fin n → ℕ)} (hJ₁ : IsMConvexSet J₁) (hsupp₁ : J₁ = f₁.supp)
    (emb : J₁ → f₂.supp) (d : Fin n → ℤ)
    (hemb : ∀ (β : J₁) (r : Fin n), ((emb β).1 r : ℤ) = (β.1 r : ℤ) + d r)
    (hrel : ∀ (s : ℕ) (α : Fin n → ℕ) (i : Fin (s + 1) → Fin n) (j : Fin (s - 1) → Fin n)
      (k₀ : Fin (s + 1)), IsValidGPParams J₁ s α i j →
      ∀ (hγ₀ : gpLeftVec α i k₀ ∈ J₁) (hη₀ : gpRightVec α i j k₀ ∈ J₁),
        MonoidAlgebra.mapDomainRingHom ℕ
          (AddMonoidHom.toMultiplicative (crossRatioEmbAddHom emb d hemb))
          (normalizedGPRel J₁ s α i j k₀ hγ₀ hη₀) ∈ foundationIdeal f₂.supp)
    (hcoeff : ∀ β : J₁, f₁.coeff β.1 = f₂.coeff (emb β).1) :
    (repToFoundationHom hf₂).comp
      (foundationHomOfEmb hJ₁ hf₂.isMConvexGenFun.isMConvexSet emb d hemb hrel) =
      (repToFoundationHom hf₁).comp
        (foundationCongr hsupp₁ hJ₁ hf₁.isMConvexGenFun.isMConvexSet).toTractHom := by
  classical
  apply PolymatroidFoundation.tractHom_ext; intro g
  rw [Hyperstructure.TractHom.comp_apply, foundationHomOfEmb_foundationOfGroup,
    repToFoundationHom_foundationOfGroup, Hyperstructure.TractHom.comp_apply,
    foundationCongr_foundationOfGroup, repToFoundationHom_foundationOfGroup]
  congr 1
  let m := Multiplicative.toAdd g; let e := setCastEquiv hsupp₁
  have hunit : ∀ β : J₁, repUnit f₂ (emb β) = repUnit f₁ (e β) := fun β ↦
    Units.ext (hcoeff β).symm
  change ∏ γ ∈ (m.1.mapDomain emb).support, (repUnit f₂ γ) ^ ((m.1.mapDomain emb) γ) =
    ∏ γ ∈ (m.1.mapDomain e).support, (repUnit f₁ γ) ^ ((m.1.mapDomain e) γ)
  rw [prod_mapDomain_zpow, prod_mapDomain_zpow]
  exact Finset.prod_congr rfl fun β _ ↦ by rw [hunit β]

end FoundationFunctoriality

/-! ### 2. Embedded Minors and Section Retractions (Theorem 7.3 & Corollary 7.4) -/

section EmbeddedMinorRepresentations

private lemma gpParams_delete {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {ν : Fin n → ℕ} (hν : IsEffCoindep J ν) {s : ℕ} {α : Fin n → ℕ}
    {i : Fin (s + 1) → Fin n} {j : Fin (s - 1) → Fin n}
    (hval : IsValidGPParams (deleteMConvex J ν) s α i j) :
    IsValidGPParams J s α i j ∧
      ∀ k : Fin (s + 1),
        gpLeftVec α i k + ν ≤ maxVec J ∧ gpRightVec α i j k + ν ≤ maxVec J := by
  have hD := isMConvexSet_deleteMConvex hJ hν; obtain ⟨α₀, hα₀⟩ := hD.nonempty
  have hrank : mConvexRank (deleteMConvex J ν) = mConvexRank J := by
    rw [← hD.vecSize_eq_mConvexRank hα₀, hJ.vecSize_eq_mConvexRank (mem_deleteMConvex_iff.mp hα₀).1]
  have hmin_le : minVec J ≤ minVec (deleteMConvex J ν) := fun r ↦ by
    obtain ⟨β, hβ, hβr⟩ := exists_mem_eq_minVec hD r
    exact hβr ▸ minVec_le hJ (mem_deleteMConvex_iff.mp hβ).1 r
  obtain ⟨γ₀, _, hγ₀_le⟩ := (isEffCoindep_def J ν).mp hν
  obtain ⟨hs2, hsr, hα_simp, hminD, hmaxD⟩ := (isValidGPParams_def _ _ _ _ _).mp hval
  rw [hrank] at hsr hα_simp; rw [maxVec_deleteMConvex hJ hν] at hmaxD
  have htot : α + (∑ t : Fin (s + 1), Pi.single (i t) 1) +
      (∑ m : Fin (s - 1), Pi.single (j m) 1) + ν ≤ maxVec J := fun r ↦ by
    have h1 := pi_le_apply hmaxD r; have h2 := pi_le_apply hγ₀_le r
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; omega
  refine ⟨(isValidGPParams_def _ _ _ _ _).mpr ⟨hs2, hsr, hα_simp, hmin_le.trans hminD,
      fun r ↦ le_trans (Nat.le_add_right _ _) (htot r)⟩, fun k ↦ ⟨fun r ↦ ?_, fun r ↦ ?_⟩⟩
  · have h1 := pi_le_apply (gpLeftVec_le_total α i j k) r; have h2 := pi_le_apply htot r
    simp only [Pi.add_apply] at h1 h2 ⊢; omega
  · have h1 := pi_le_apply (gpRightVec_le_total α i j k) r; have h2 := pi_le_apply htot r
    simp only [Pi.add_apply] at h1 h2 ⊢; omega

/-- **Theorem 7.3 (1)**: deletion $f \setminus \nu$ preserves strong GP representations. -/
theorem isStrongGPGenFun_gfDelete {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {ν : Fin n → ℕ} (hν : IsEffCoindep f.supp ν) :
    IsStrongGPGenFun (gfDelete f ν) := by
  rw [isStrongGPGenFun_def]
  refine ⟨hf.isNearIdempotent, isMConvexGenFun_gfDelete hf.isMConvexGenFun hν, ?_⟩
  rw [supp_gfDelete, isStrongGPRelation_def]; intro s hs2 hsr α hα i j hmin hmax
  obtain ⟨hvalJ, hbounds⟩ := gpParams_delete hf.isMConvexGenFun.isMConvexSet hν
    ((isValidGPParams_def _ _ _ _ _).mpr ⟨hs2, hsr, hα, hmin, hmax⟩)
  obtain ⟨_, hsrJ, hαJ, hminJ, hmaxJ⟩ := (isValidGPParams_def _ _ _ _ _).mp hvalJ
  have hsum : ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
      ((gfDelete f ν).coeff (gpLeftVec α i k) * (gfDelete f ν).coeff (gpRightVec α i j k)) =
      ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
        (f.coeff (gpLeftVec α i k) * f.coeff (gpRightVec α i j k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_gfDelete_of_le f (hbounds k).1, coeff_gfDelete_of_le f (hbounds k).2]
  rw [hsum]
  exact ((isStrongGPRelation_def _ _).mp hf.isStrongGPRelation) s hs2 hsrJ α hαJ i j hminJ hmaxJ

/-- Foundation homomorphism $F_{J \setminus \nu} \to F_J$ induced by deletion. -/
noncomputable def foundationDeleteHom {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {ν : Fin n → ℕ} (hν : IsEffCoindep J ν) :
    Hyperstructure.TractHom
      (PolymatroidFoundation (deleteMConvex J ν) (isMConvexSet_deleteMConvex hJ hν))
      (PolymatroidFoundation J hJ) :=
  foundationHomOfEmb (isMConvexSet_deleteMConvex hJ hν) hJ
    (fun β ↦ ⟨β.1, (mem_deleteMConvex_iff.mp β.2).1⟩) 0 (fun _ _ ↦ by simp)
    (fun s α i j k₀ hval hγ₀ hη₀ ↦ by
      obtain ⟨hvalJ, hbounds⟩ := gpParams_delete hJ hν hval
      exact mapDomain_normalizedGPRel_mem_of_affine _ 0 _ k₀ hvalJ
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun k ↦ by
          rw [mem_deleteMConvex_iff, mem_deleteMConvex_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (hbounds k).1⟩, ⟨h2, (hbounds k).2⟩⟩⟩)
        hγ₀ hη₀)

/-- Commutative foundation triangle for deletion $f \setminus \nu$. -/
theorem repToFoundationHom_gfDelete {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {ν : Fin n → ℕ} (hν : IsEffCoindep f.supp ν) :
    (repToFoundationHom hf).comp (foundationDeleteHom hf.isMConvexGenFun.isMConvexSet hν) =
      (repToFoundationHom (isStrongGPGenFun_gfDelete hf hν)).comp
        (foundationCongr (supp_gfDelete f ν).symm
          (isMConvexSet_deleteMConvex hf.isMConvexGenFun.isMConvexSet hν)
          (isStrongGPGenFun_gfDelete hf hν).isMConvexGenFun.isMConvexSet).toTractHom :=
  repToFoundationHom_comp_foundationHomOfEmb (isStrongGPGenFun_gfDelete hf hν) hf _
    (supp_gfDelete f ν).symm _ _ _ _ fun β ↦ coeff_gfDelete_of_le f (mem_deleteMConvex_iff.mp β.2).2

private lemma gpParams_contract {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {μ : Fin n → ℕ} (hμ : IsEffIndep J μ) {s : ℕ} {α : Fin n → ℕ}
    {i : Fin (s + 1) → Fin n} {j : Fin (s - 1) → Fin n}
    (hval : IsValidGPParams (contractMConvex J μ) s α i j) :
    IsValidGPParams J s (α + μ) i j ∧
      (∀ k : Fin (s + 1), gpLeftVec (α + μ) i k = gpLeftVec α i k + μ ∧
        gpRightVec (α + μ) i j k = gpRightVec α i j k + μ) ∧
      ∀ k : Fin (s + 1), μ + minVec J ≤ gpLeftVec α i k + μ ∧
        μ + minVec J ≤ gpRightVec α i j k + μ := by
  have hC := isMConvexSet_contractMConvex hJ hμ; obtain ⟨β₀, hβ₀⟩ := hC.nonempty
  obtain ⟨α₀, hα₀J, hμα₀, rfl⟩ := mem_contractMConvex_iff.mp hβ₀
  have hrank_add : mConvexRank (contractMConvex J μ) + vecSize μ = mConvexRank J := by
    rw [← hC.vecSize_eq_mConvexRank hβ₀, ← vecSize_add,
      show α₀ - μ + μ = α₀ from funext fun r ↦
        Nat.sub_add_cancel ((Nat.le_add_right _ _).trans (hμα₀ r)),
      hJ.vecSize_eq_mConvexRank hα₀J]
  have hmax_bound : ∀ r : Fin n, maxVec (contractMConvex J μ) r + μ r ≤ maxVec J r := fun r ↦ by
    obtain ⟨γ, hγC, hγr⟩ := exists_mem_eq_maxVec hC r
    obtain ⟨δ, hδJ, hμδ, rfl⟩ := mem_contractMConvex_iff.mp hγC
    have h1 := pi_le_apply (le_maxVec hJ hδJ) r; have h2 := pi_le_apply hμδ r
    simp only [Pi.sub_apply, Pi.add_apply] at hγr h2; omega
  obtain ⟨hs2, hsrC, hαC, hminC, hmaxC⟩ := (isValidGPParams_def _ _ _ _ _).mp hval
  rw [minVec_contractMConvex hJ hμ] at hminC
  have hα_simp : α + μ ∈ simplex n (mConvexRank J - s) := by
    rw [mem_simplex_iff, vecSize_add, mem_simplex_iff.mp hαC]; omega
  refine ⟨(isValidGPParams_def _ _ _ _ _).mpr ⟨hs2, by omega, hα_simp,
      fun r ↦ le_trans (hminC r) (Nat.le_add_right _ _), fun r ↦ ?_⟩,
    fun k ↦ ⟨?_, ?_⟩, fun k ↦ ⟨fun r ↦ ?_, fun r ↦ ?_⟩⟩
  · have h1 := pi_le_apply hmaxC r; have h2 := hmax_bound r
    simp only [Pi.add_apply] at h1 h2 ⊢; omega
  · ext r; simp only [gpLeftVec_apply, Pi.add_apply]; omega
  · ext r; simp only [gpRightVec_apply, Pi.add_apply]; omega
  · have h1 := pi_le_apply hminC r; have h2 := pi_le_apply (le_gpLeftVec α i k) r
    simp only [Pi.add_apply] at *; omega
  · have h1 := pi_le_apply hminC r; have h2 := pi_le_apply (le_gpRightVec α i j k) r
    simp only [Pi.add_apply] at *; omega

/-- **Theorem 7.3 (2)**: contraction $f / \mu$ preserves strong GP representations. -/
theorem isStrongGPGenFun_gfContract {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {μ : Fin n → ℕ} (hμ : IsEffIndep f.supp μ) :
    IsStrongGPGenFun (gfContract f μ) := by
  rw [isStrongGPGenFun_def]
  refine ⟨hf.isNearIdempotent, isMConvexGenFun_gfContract hf.isMConvexGenFun hμ, ?_⟩
  rw [supp_gfContract, isStrongGPRelation_def]; intro s hs2 hsr α hα i j hmin hmax
  obtain ⟨hvalJ, hshift, hbounds⟩ := gpParams_contract hf.isMConvexGenFun.isMConvexSet hμ
    ((isValidGPParams_def _ _ _ _ _).mpr ⟨hs2, hsr, hα, hmin, hmax⟩)
  obtain ⟨_, hsrJ, hαJ, hminJ, hmaxJ⟩ := (isValidGPParams_def _ _ _ _ _).mp hvalJ
  have hsum : ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
      ((gfContract f μ).coeff (gpLeftVec α i k) * (gfContract f μ).coeff (gpRightVec α i j k)) =
      ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
        (f.coeff (gpLeftVec (α + μ) i k) * f.coeff (gpRightVec (α + μ) i j k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_gfContract_of_le f (hbounds k).1, coeff_gfContract_of_le f (hbounds k).2,
        (hshift k).1, (hshift k).2]
  rw [hsum]
  exact ((isStrongGPRelation_def _ _).mp hf.isStrongGPRelation) s hs2 hsrJ (α + μ) hαJ i j
    hminJ hmaxJ

private def contractEmb {n : ℕ} {J : Set (Fin n → ℕ)} {μ : Fin n → ℕ}
    (β : contractMConvex J μ) : J :=
  ⟨β.1 + μ, by
    obtain ⟨α, hαJ, hμα, hEq⟩ := mem_contractMConvex_iff.mp β.2
    have h : β.1 + μ = α := funext fun r ↦ by
      have h1 := congrFun hEq r; have h2 := pi_le_apply hμα r
      simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢; omega
    exact h ▸ hαJ⟩

/-- Foundation homomorphism $F_{J / \mu} \to F_J$ induced by contraction. -/
noncomputable def foundationContractHom {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {μ : Fin n → ℕ} (hμ : IsEffIndep J μ) :
    Hyperstructure.TractHom
      (PolymatroidFoundation (contractMConvex J μ) (isMConvexSet_contractMConvex hJ hμ))
      (PolymatroidFoundation J hJ) :=
  foundationHomOfEmb (isMConvexSet_contractMConvex hJ hμ) hJ
    contractEmb (toIntVec μ) (fun β r ↦ by simp [contractEmb, Pi.add_apply])
    (fun s α i j k₀ hval hγ₀ hη₀ ↦ by
      obtain ⟨hvalJ, hshift, hbounds⟩ := gpParams_contract hJ hμ hval
      exact mapDomain_normalizedGPRel_mem_of_affine _ (toIntVec μ) _ k₀ hvalJ
        (fun k r ↦ by rw [(hshift k).1]; simp [Pi.add_apply])
        (fun k r ↦ by rw [(hshift k).2]; simp [Pi.add_apply])
        (fun k ↦ by
          rw [(hshift k).1, (hshift k).2]
          have hiff : ∀ γ : Fin n → ℕ, μ + minVec J ≤ γ + μ →
              (γ ∈ contractMConvex J μ ↔ γ + μ ∈ J) := fun γ hγ ↦ by
            rw [mem_contractMConvex_iff]
            exact ⟨fun ⟨δ, hδJ, hμδ, hEq⟩ ↦ by
                have h : γ + μ = δ := funext fun r ↦ by
                  have h1 := congrFun hEq r; have h2 := pi_le_apply hμδ r
                  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢; omega
                exact h ▸ hδJ,
              fun hmem ↦ ⟨γ + μ, hmem, hγ, funext fun r ↦ by simp⟩⟩
          rw [hiff _ (hbounds k).1, hiff _ (hbounds k).2])
        hγ₀ hη₀)

/-- Commutative foundation triangle for contraction $f / \mu$. -/
theorem repToFoundationHom_gfContract {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {μ : Fin n → ℕ} (hμ : IsEffIndep f.supp μ) :
    (repToFoundationHom hf).comp (foundationContractHom hf.isMConvexGenFun.isMConvexSet hμ) =
      (repToFoundationHom (isStrongGPGenFun_gfContract hf hμ)).comp
        (foundationCongr (supp_gfContract f μ).symm
          (isMConvexSet_contractMConvex hf.isMConvexGenFun.isMConvexSet hμ)
          (isStrongGPGenFun_gfContract hf hμ).isMConvexGenFun.isMConvexSet).toTractHom :=
  repToFoundationHom_comp_foundationHomOfEmb (isStrongGPGenFun_gfContract hf hμ) hf _
    (supp_gfContract f μ).symm _ _ _ _ fun β ↦ by
      obtain ⟨α, _, hμα, hEq⟩ := mem_contractMConvex_iff.mp β.2
      exact coeff_gfContract_of_le f fun r ↦ by
        have h1 := congrFun hEq r; have h2 := pi_le_apply hμα r
        simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢; omega

private lemma gpParams_translate {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {τ : Fin n → ℤ} (hτ : IsValidTrans J τ) {s : ℕ} {α : Fin n → ℕ}
    {i : Fin (s + 1) → Fin n} {j : Fin (s - 1) → Fin n}
    (hval : IsValidGPParams (translateMConvex J τ) s α i j) :
    let α₀ : Fin n → ℕ := fun r ↦ ((α r : ℤ) - τ r).toNat
    IsValidGPParams J s α₀ i j ∧
      ∀ (k : Fin (s + 1)) (r : Fin n),
        (gpLeftVec α i k r : ℤ) = (gpLeftVec α₀ i k r : ℤ) + τ r ∧
          (gpRightVec α i j k r : ℤ) = (gpRightVec α₀ i j k r : ℤ) + τ r := by
  intro α₀; have hT := isMConvexSet_translateMConvex hJ hτ; obtain ⟨γ₀, hγ₀J⟩ := hJ.nonempty
  have hrank_int : (mConvexRank (translateMConvex J τ) : ℤ) =
      (mConvexRank J : ℤ) + ∑ r : Fin n, τ r := by
    let β₀ : Fin n → ℕ := fun r ↦ ((γ₀ r : ℤ) + τ r).toNat
    have hβ₀_int : ∀ r : Fin n, (β₀ r : ℤ) = (γ₀ r : ℤ) + τ r := fun r ↦ by
      have h1 : (minVec J r : ℤ) ≤ (γ₀ r : ℤ) := Int.ofNat_le.mpr (minVec_le hJ hγ₀J r)
      have h2 := (isValidTrans_def J τ).mp hτ r
      exact Int.toNat_of_nonneg (by omega)
    have hβ₀T : β₀ ∈ translateMConvex J τ := mem_translateMConvex_iff.mpr ⟨γ₀, hγ₀J, hβ₀_int⟩
    rw [← hT.vecSize_eq_mConvexRank hβ₀T, ← hJ.vecSize_eq_mConvexRank hγ₀J]
    simp only [vecSize_def, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hβ₀_int r
  obtain ⟨hs2, hsrT, hαT, hminT, hmaxT⟩ := (isValidGPParams_def _ _ _ _ _).mp hval
  have hα₀_int : ∀ r : Fin n, (α₀ r : ℤ) = (α r : ℤ) - τ r := fun r ↦ by
    have h1 : (minVec (translateMConvex J τ) r : ℤ) ≤ (α r : ℤ) := Int.ofNat_le.mpr (hminT r)
    have h2 := minVec_translateMConvex hJ hτ r
    exact Int.toNat_of_nonneg (by omega)
  have hvec_int : (vecSize α₀ : ℤ) = (mConvexRank J : ℤ) - (s : ℤ) := by
    have hsz : (vecSize α : ℤ) = ∑ r : Fin n, ((α₀ r : ℤ) + τ r) := by
      rw [vecSize_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by have := hα₀_int r; omega
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← vecSize_def] at hsz
    have hα_sz := mem_simplex_iff.mp hαT; omega
  refine ⟨(isValidGPParams_def J s α₀ i j).mpr ⟨hs2, by omega,
      mem_simplex_iff.mpr (by omega), fun r ↦ ?_, fun r ↦ ?_⟩, fun k r ↦ ⟨?_, ?_⟩⟩
  · rw [← Int.ofNat_le, hα₀_int r]
    have h1 : (minVec (translateMConvex J τ) r : ℤ) ≤ (α r : ℤ) := Int.ofNat_le.mpr (hminT r)
    have h2 := minVec_translateMConvex hJ hτ r
    omega
  · simp only [Pi.add_apply]
    rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_add, hα₀_int r]
    have h1 : (α r : ℤ) + (((∑ t : Fin (s + 1), (Pi.single (i t) 1 : Fin n → ℕ)) r : ℕ) : ℤ) +
        (((∑ m : Fin (s - 1), (Pi.single (j m) 1 : Fin n → ℕ)) r : ℕ) : ℤ) ≤
        (maxVec (translateMConvex J τ) r : ℤ) := by
      simpa only [Pi.add_apply, Nat.cast_add] using Int.ofNat_le.mpr (hmaxT r)
    have h2 := maxVec_translateMConvex hJ hτ r
    omega
  · simp only [gpLeftVec_apply, Nat.cast_add]; have := hα₀_int r; omega
  · simp only [gpRightVec_apply, Nat.cast_add]; have := hα₀_int r; omega

/-- **Theorem 7.3 (3)**: valid translation $T_\tau f$ preserves strong GP representations. -/
theorem isStrongGPGenFun_gfTranslate {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {τ : Fin n → ℤ}
    (hτ : IsValidTrans f.supp τ) :
    IsStrongGPGenFun (gfTranslate f τ) := by
  rw [isStrongGPGenFun_def]
  refine ⟨hf.isNearIdempotent, isMConvexGenFun_gfTranslate hf.isMConvexGenFun hτ, ?_⟩
  rw [supp_gfTranslate, isStrongGPRelation_def]; intro s hs2 hsr α hα i j hmin hmax
  obtain ⟨hvalJ, hshift⟩ := gpParams_translate hf.isMConvexGenFun.isMConvexSet hτ
    ((isValidGPParams_def _ _ _ _ _).mpr ⟨hs2, hsr, hα, hmin, hmax⟩)
  let α₀ : Fin n → ℕ := fun r ↦ ((α r : ℤ) - τ r).toNat
  obtain ⟨_, hsrJ, hαJ, hminJ, hmaxJ⟩ := (isValidGPParams_def _ _ _ _ _).mp hvalJ
  have hsum : ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
      ((gfTranslate f τ).coeff (gpLeftVec α i k) *
        (gfTranslate f τ).coeff (gpRightVec α i j k)) =
      ∑ k : Fin (s + 1), Hyperstructure.toFormalSum
        (f.coeff (gpLeftVec α₀ i k) * f.coeff (gpRightVec α₀ i j k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_gfTranslate_eq f τ (fun r ↦ (hshift k r).1),
        coeff_gfTranslate_eq f τ (fun r ↦ (hshift k r).2)]
  rw [hsum]
  exact ((isStrongGPRelation_def _ _).mp hf.isStrongGPRelation) s hs2 hsrJ α₀ hαJ i j
    hminJ hmaxJ

private def translateEmb {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    (β : translateMConvex J τ) : J :=
  ⟨fun r ↦ ((β.1 r : ℤ) - τ r).toNat, by
    obtain ⟨α, hαJ, hαβ⟩ := mem_translateMConvex_iff.mp β.2
    have hEq : (fun r ↦ ((β.1 r : ℤ) - τ r).toNat) = α := funext fun r ↦ by
      have h1 := hαβ r; have h2 : (β.1 r : ℤ) - τ r = (α r : ℤ) := by omega
      rw [h2, Int.toNat_natCast]
    exact hEq ▸ hαJ⟩

private lemma translateEmb_apply_int {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    (β : translateMConvex J τ) (r : Fin n) :
    ((translateEmb β).1 r : ℤ) = (β.1 r : ℤ) - τ r := by
  obtain ⟨α, _, hαβ⟩ := mem_translateMConvex_iff.mp β.2
  have h1 := hαβ r; exact Int.toNat_of_nonneg (by omega)

/-- Foundation homomorphism $F_{J + \tau} \to F_J$ induced by valid translation. -/
noncomputable def foundationTranslateHom {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {τ : Fin n → ℤ} (hτ : IsValidTrans J τ) :
    Hyperstructure.TractHom
      (PolymatroidFoundation (translateMConvex J τ) (isMConvexSet_translateMConvex hJ hτ))
      (PolymatroidFoundation J hJ) :=
  foundationHomOfEmb (isMConvexSet_translateMConvex hJ hτ) hJ
    translateEmb (-τ) (fun β r ↦ by rw [translateEmb_apply_int]; simp [sub_eq_add_neg])
    (fun s α i j k₀ hval hγ₀ hη₀ ↦ by
      obtain ⟨hvalJ, hshift⟩ := gpParams_translate hJ hτ hval
      have hiff : ∀ (γ₁ γ₀ : Fin n → ℕ), (∀ r, (γ₁ r : ℤ) = (γ₀ r : ℤ) + τ r) →
          (γ₁ ∈ translateMConvex J τ ↔ γ₀ ∈ J) := fun γ₁ γ₀ hγ ↦ by
        rw [mem_translateMConvex_iff]
        exact ⟨fun ⟨δ, hδJ, hδγ⟩ ↦ by
            have hEq : γ₀ = δ := funext fun r ↦ by have := hγ r; have := hδγ r; omega
            exact hEq ▸ hδJ,
          fun hmem ↦ ⟨γ₀, hmem, hγ⟩⟩
      exact mapDomain_normalizedGPRel_mem_of_affine _ (-τ) _ k₀ hvalJ
        (fun k r ↦ by have := (hshift k r).1; simp only [Pi.neg_apply]; omega)
        (fun k r ↦ by have := (hshift k r).2; simp only [Pi.neg_apply]; omega)
        (fun k ↦ by rw [hiff _ _ (fun r ↦ (hshift k r).1), hiff _ _ (fun r ↦ (hshift k r).2)])
        hγ₀ hη₀)

/-- Commutative foundation triangle for translation $T_\tau f$. -/
theorem repToFoundationHom_gfTranslate {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {τ : Fin n → ℤ}
    (hτ : IsValidTrans f.supp τ) :
    (repToFoundationHom hf).comp (foundationTranslateHom hf.isMConvexGenFun.isMConvexSet hτ) =
      (repToFoundationHom (isStrongGPGenFun_gfTranslate hf hτ)).comp
        (foundationCongr (supp_gfTranslate f τ).symm
          (isMConvexSet_translateMConvex hf.isMConvexGenFun.isMConvexSet hτ)
          (isStrongGPGenFun_gfTranslate hf hτ).isMConvexGenFun.isMConvexSet).toTractHom :=
  repToFoundationHom_comp_foundationHomOfEmb (isStrongGPGenFun_gfTranslate hf hτ) hf _
    (supp_gfTranslate f τ).symm _ _ _ _ fun β ↦
      coeff_gfTranslate_eq f τ fun r ↦ by have := translateEmb_apply_int β r; omega

/-- **Theorem 7.3**: deletion, contraction, and valid translation preserve strong GP
representations over any near-idempotent tract $F$, with supports $J \setminus \nu$, $J / \mu$,
and $J + \tau$. -/
theorem embedded_minors_preserve_representations {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f)
    {ν : Fin n → ℕ} (hν : IsEffCoindep f.supp ν)
    {μ : Fin n → ℕ} (hμ : IsEffIndep f.supp μ)
    {τ : Fin n → ℤ} (hτ : IsValidTrans f.supp τ) :
    (IsStrongGPGenFun (gfDelete f ν) ∧ (gfDelete f ν).supp = deleteMConvex f.supp ν) ∧
      (IsStrongGPGenFun (gfContract f μ) ∧ (gfContract f μ).supp = contractMConvex f.supp μ) ∧
      (IsStrongGPGenFun (gfTranslate f τ) ∧ (gfTranslate f τ).supp = translateMConvex f.supp τ) :=
  ⟨⟨isStrongGPGenFun_gfDelete hf hν, supp_gfDelete f ν⟩,
   ⟨isStrongGPGenFun_gfContract hf hμ, supp_gfContract f μ⟩,
   ⟨isStrongGPGenFun_gfTranslate hf hτ, supp_gfTranslate f τ⟩⟩

/-- **Corollary 7.4**: if $f$ is a representation of $J = \mathrm{supp}(f)$ over a near-idempotent
tract $F$ and $\tau$ is a section-defining vector for $\mathrm{proj}_\kappa \colon
J^{\max_\kappa} \to \mathrm{Ret}_\kappa(J)$, then $\mathrm{Ret}_\kappa^\tau(f)$ is a representation
of $\mathrm{Ret}_\kappa(J)$ over $F$. -/
theorem isStrongGPGenFun_gfRetract {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {κ τ : Fin n → ℕ}
    (hτ : IsSectionVector κ f.supp τ) :
    IsStrongGPGenFun (gfRetract κ τ f) ∧ (gfRetract κ τ f).supp = retract κ f.supp := by
  obtain ⟨hco, hval, hdesc⟩ := gfRetract_eq_gfTranslate_gfDelete hf.isMConvexGenFun hτ
  have hdel := isStrongGPGenFun_gfDelete hf hco
  have hval' : IsValidTrans (gfDelete f (maxVec f.supp - (κ ⊓ maxVec f.supp) - τ)).supp
      (-toIntVec τ) := by rwa [supp_gfDelete]
  have htr := isStrongGPGenFun_gfTranslate hdel hval'
  rw [← hdesc] at htr
  exact ⟨htr, supp_gfRetract fun x hx ↦
    kmax_subset κ f.supp (mem_kmax_add_of_isSectionVector hf.isMConvexGenFun.isMConvexSet hτ hx).1⟩

private lemma retract_desc_uncond {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) :
    let ν := maxVec J - (κ ⊓ maxVec J) - τ
    IsEffCoindep J ν ∧ IsValidTrans (deleteMConvex J ν) (-toIntVec τ) ∧
      retract κ J = translateMConvex (deleteMConvex J ν) (-toIntVec τ) := by
  let κ' := κ ⊓ maxVec J; obtain ⟨α, hαmax, rfl⟩ := (isSectionVector_def κ J τ).mp hτ
  have hkproj_eq : kproj κ' α = kproj κ α :=
    (kproj_eq_kproj_inf_maxVec hJ κ (mem_kmax_iff.mp hαmax).1).symm
  have hproj_eq : kprojSet κ' J = kprojSet κ J := by
    ext x; simp only [mem_kprojSet_iff]
    exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h ▸ kproj_eq_kproj_inf_maxVec hJ κ hβ⟩,
      fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h ▸ (kproj_eq_kproj_inf_maxVec hJ κ hβ).symm⟩⟩
  have hret_eq : retract κ' J = retract κ J := (retract_eq_retract_inf_maxVec hJ κ).symm
  have hαmax' : α ∈ kmax κ' J := by
    rw [mem_kmax_iff, hkproj_eq, hproj_eq]; exact mem_kmax_iff.mp hαmax
  have hdesc := description_of_embedded_minor hJ inf_le_right hαmax'
  rw [hkproj_eq, hret_eq] at hdesc; exact ⟨hdesc.1, hdesc.2.1, hdesc.2.2.1⟩

private abbrev retractSectionEmb {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) (x : retract κ J) : J :=
  ⟨x.1 + τ, kmax_subset κ J (mem_kmax_add_of_isSectionVector hJ hτ x.2).1⟩

private lemma gpParams_retract {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) {s : ℕ} {α : Fin n → ℕ}
    {i : Fin (s + 1) → Fin n} {j : Fin (s - 1) → Fin n}
    (hval : IsValidGPParams (retract κ J) s α i j) :
    IsValidGPParams J s (α + τ) i j ∧
      ∀ k : Fin (s + 1),
        (gpLeftVec α i k ∈ retract κ J ∧ gpRightVec α i j k ∈ retract κ J) ↔
          (gpLeftVec (α + τ) i k ∈ J ∧ gpRightVec (α + τ) i j k ∈ J) := by
  obtain ⟨hco, htr_val, hret_eq⟩ := retract_desc_uncond hJ hτ
  let ν := maxVec J - (κ ⊓ maxVec J) - τ
  have hval_tr : IsValidGPParams (translateMConvex (deleteMConvex J ν) (-toIntVec τ)) s α i j :=
    hret_eq ▸ hval
  obtain ⟨hvalD, _⟩ := gpParams_translate (isMConvexSet_deleteMConvex hJ hco) htr_val hval_tr
  have hα_eq : (fun r ↦ ((α r : ℤ) - (-toIntVec τ) r).toNat) = α + τ := funext fun r ↦ by
    simp only [Pi.add_apply, Pi.neg_apply, toIntVec_apply]; omega
  rw [hα_eq] at hvalD
  obtain ⟨hvalJ, hbounds⟩ := gpParams_delete hJ hco hvalD
  refine ⟨hvalJ, fun k ↦ ?_⟩
  have hl_eq : gpLeftVec (α + τ) i k = gpLeftVec α i k + τ := funext fun r ↦ by
    simp only [gpLeftVec_apply, Pi.add_apply]; omega
  have hr_eq : gpRightVec (α + τ) i j k = gpRightVec α i j k + τ := funext fun r ↦ by
    simp only [gpRightVec_apply, Pi.add_apply]; omega
  have hmem_iff : ∀ (γ : Fin n → ℕ), γ + τ + ν ≤ maxVec J →
      (γ ∈ retract κ J ↔ γ + τ ∈ J) := fun γ hγ ↦ by
    rw [hret_eq, mem_translateMConvex_iff]
    refine ⟨fun ⟨δ, hδD, hδγ⟩ ↦ ?_, fun hmem ↦ ⟨γ + τ, mem_deleteMConvex_iff.mpr ⟨hmem, hγ⟩,
        fun r ↦ by simp [Pi.add_apply]⟩⟩
    have hEq : γ + τ = δ := funext fun r ↦ by
      have := hδγ r; simp only [Pi.add_apply, Pi.neg_apply, toIntVec_apply] at this ⊢; omega
    exact hEq ▸ (mem_deleteMConvex_iff.mp hδD).1
  rw [hl_eq, hr_eq, hmem_iff _ (hl_eq ▸ (hbounds k).1), hmem_iff _ (hr_eq ▸ (hbounds k).2)]

/-- Foundation homomorphism $F_{\mathrm{Ret}_\kappa(J)} \to F_J$ induced by section $\tau$. -/
noncomputable def foundationRetractHom {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) :
    Hyperstructure.TractHom
      (PolymatroidFoundation (retract κ J) (isMConvexSet_retract hJ κ))
      (PolymatroidFoundation J hJ) :=
  foundationHomOfEmb (isMConvexSet_retract hJ κ) hJ
    (retractSectionEmb hJ hτ) (toIntVec τ)
    (fun x r ↦ by simp [Pi.add_apply])
    (fun s α i j k₀ hval hγ₀ hη₀ ↦ by
      obtain ⟨hvalJ, hmem⟩ := gpParams_retract hJ hτ hval
      exact mapDomain_normalizedGPRel_mem_of_affine _ (toIntVec τ) _ k₀ hvalJ
        (fun k r ↦ by simp only [gpLeftVec_apply, Pi.add_apply, toIntVec_apply, Nat.cast_add]; ring)
        (fun k r ↦ by
          simp only [gpRightVec_apply, Pi.add_apply, toIntVec_apply, Nat.cast_add]; ring)
        hmem hγ₀ hη₀)

private lemma foundationRetractHom_foundationOfGroup {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ)
    (g : Multiplicative (CrossRatioAddGroup (retract κ J))) :
    foundationRetractHom hJ hτ
      (PolymatroidFoundation.foundationOfGroup (retract κ J) (isMConvexSet_retract hJ κ) g) =
      (PolymatroidFoundation.foundationOfGroup J hJ
        (AddMonoidHom.toMultiplicative
          (crossRatioEmbAddHom (retractSectionEmb hJ hτ) (toIntVec τ)
            (fun x r ↦ by simp [Pi.add_apply])) g) :
          PolymatroidFoundation J hJ) :=
  foundationHomOfEmb_foundationOfGroup _ _ _ _ _ _ g

/-- Commutative foundation triangle for section retraction $\mathrm{Ret}_\kappa^\tau(f)$. -/
theorem repToFoundationHom_gfRetract {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {κ τ : Fin n → ℕ}
    (hτ : IsSectionVector κ f.supp τ) :
    (repToFoundationHom hf).comp (foundationRetractHom hf.isMConvexGenFun.isMConvexSet hτ) =
      (repToFoundationHom (isStrongGPGenFun_gfRetract hf hτ).1).comp
        (foundationCongr (isStrongGPGenFun_gfRetract hf hτ).2.symm
          (isMConvexSet_retract hf.isMConvexGenFun.isMConvexSet κ)
          (isStrongGPGenFun_gfRetract hf hτ).1.isMConvexGenFun.isMConvexSet).toTractHom :=
  repToFoundationHom_comp_foundationHomOfEmb (isStrongGPGenFun_gfRetract hf hτ).1 hf _
    (isStrongGPGenFun_gfRetract hf hτ).2.symm _ _ _ _ fun x ↦ coeff_gfRetract_of_mem κ τ x.2

end EmbeddedMinorRepresentations

/-! ### 3. Projective Equivalence of Section Retractions & Foundation Section-Independence -/

section SectionProjectiveEquivalence

private lemma notMem_of_sub_two_add_two_lt_cage {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {κ x τ α β : Fin n → ℕ} (l j : Fin n) (hjl : j ≠ l)
    (hαproj : kproj κ α = x) (hαmax : α ∈ kmax κ J) (hα_eq : α = x + τ)
    (hxl : x l = κ l) (hτl_pos : 0 < τ l) (hxj_le : x j ≤ κ j) (hxj_ge : 1 ≤ x j)
    (hτj0 : τ j = 0)
    (hβ_def : β = fun s ↦ if s = l then α l - 1 else if s = j then α j - 1 else α s)
    {u v : Fin n} (hu : β u < κ u) (hv : β v < κ v) (huv : u ≠ v) :
    β + Pi.single u 1 + Pi.single v 1 ∉ J := by
  intro hγJ
  let γ : Fin n → ℕ := β + Pi.single u 1 + Pi.single v 1
  have hαl : α l = x l + τ l := congrFun hα_eq l
  have hαj : α j = x j + τ j := congrFun hα_eq j
  have hul : u ≠ l := fun h ↦ by subst h; simp only [hβ_def, ↓reduceIte] at hu; omega
  have hvl : v ≠ l := fun h ↦ by subst h; simp only [hβ_def, ↓reduceIte] at hv; omega
  have hstep : ∀ s : Fin n, kproj κ γ s + (if s = j then 1 else 0) =
      kproj κ α s + (if s = u then 1 else 0) + (if s = v then 1 else 0) := fun s ↦ by
    have hαs := congrFun hαproj s
    have hγs : γ s = β s + (if s = u then 1 else 0) + (if s = v then 1 else 0) := by
      simp [γ, Pi.single_apply]
    have hmin : min (α s) (κ s) = x s := by simpa [kproj_apply] using hαs
    rw [hαs, kproj_apply, hγs]
    by_cases hsl : s = l
    · subst hsl; have hβs : β s = α s - 1 := by rw [hβ_def]; simp
      simp [hβs, hjl.symm, hul.symm, hvl.symm]; omega
    · by_cases hsj : s = j
      · subst hsj; have hβs : β s = α s - 1 := by rw [hβ_def]; simp [hsl]
        rw [hβs, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        by_cases hsu : s = u
        · subst hsu; simp [huv, hαj, hτj0]; omega
        · by_cases hsv : s = v
          · subst hsv; simp [hsu, hαj, hτj0]; omega
          · simp [hsu, hsv, hαj, hτj0]; omega
      · have hβs : β s = α s := by rw [hβ_def]; simp [hsl, hsj]
        rw [hβs, ite_eq_right_iff.mpr fun h ↦ absurd h hsj, add_zero]
        by_cases hsu : s = u
        · subst hsu; have hlt : α s < κ s := hβs ▸ hu; simp [huv]; omega
        · by_cases hsv : s = v
          · subst hsv; have hlt : α s < κ s := hβs ▸ hv; simp [hsu]; omega
          · simp [hsu, hsv, hmin]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun s _ ↦ hstep s
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← vecSize_def] at hsum
  have hmax_le := ((Jmax_size_description hJ κ α).mp hαmax).2 γ hγJ; omega

private lemma coord_sub_two_add_two_nat {n : ℕ} {β x τ z : Fin n → ℕ} {a b c d : Fin n}
    (hβ : ∀ s, (β s : ℤ) = (x s : ℤ) + (τ s : ℤ) - (if s = a then 1 else 0) -
      (if s = b then 1 else 0))
    (hz : ∀ s, (z s : ℤ) = (x s : ℤ) + (τ s : ℤ) - (if s = a then 1 else 0) -
      (if s = b then 1 else 0) + (if s = c then 1 else 0) + (if s = d then 1 else 0)) :
    β + Pi.single c 1 + Pi.single d 1 = z := by
  ext s; refine Nat.cast_injective (R := ℤ) ?_
  have h1 := hβ s; have h2 := hz s; simp only [Pi.add_apply, Pi.single_apply, Nat.cast_add]
  by_cases hsc : s = c <;> by_cases hsd : s = d <;> simp [hsc, hsd] at h1 h2 ⊢ <;> omega

private lemma elemStep_image_spec_fin {n : ℕ} {S : Set (Fin n → ℕ)} {u w : Fin n →₀ ℕ}
    (hstep : IsMConvex.ElemStep (finsuppEquivFin.symm '' S) u w) :
    ∃ i j, i ≠ j ∧ 1 ≤ finsuppEquivFin u j ∧ finsuppEquivFin u ∈ S ∧ finsuppEquivFin w ∈ S ∧
      finsuppEquivFin w = elemExch (finsuppEquivFin u) i j ∧
      ∀ m, (finsuppEquivFin w m : ℤ) =
        (finsuppEquivFin u m : ℤ) + (if m = i then 1 else 0) - (if m = j then 1 else 0) := by
  rcases IsMConvex.elemStep_iff.mp hstep with
    ⟨⟨x₁, hx₁, hux₁⟩, ⟨x₂, hx₂, hwx₂⟩, i, j, hij, hj, hstep_eq⟩
  have hxu : finsuppEquivFin u = x₁ := by rw [← hux₁]; simp
  have hxw : finsuppEquivFin w = x₂ := by rw [← hwx₂]; simp
  have hj' : 1 ≤ finsuppEquivFin u j := by simpa only [finsuppEquivFin_apply] using hj
  have hweq : finsuppEquivFin w = elemExch (finsuppEquivFin u) i j := by
    ext m; have hm := Finsupp.ext_iff.mp hstep_eq m
    simp only [finsuppEquivFin_apply, elemExch_apply, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply] at hm ⊢
    split_ifs at hm ⊢ <;> omega
  refine ⟨i, j, hij, hj', hxu ▸ hx₁, hxw ▸ hx₂, hweq, fun m ↦ ?_⟩
  have hm := congrFun hweq m; rw [elemExch_apply] at hm
  rcases eq_or_ne m i with rfl | hmi
  · simp [hij] at hm ⊢; omega
  · rcases eq_or_ne m j with rfl | hmj
    · simp [hmi] at hm ⊢; omega
    · simp [hmi, hmj] at hm ⊢; omega

private lemma elemStep_foundation_crossRatioUnit_eq_one {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ J) (hτ' : τ' ∈ sectionVectors κ J)
    {k l : Fin n} (hkl : k ≠ l)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0))
    {x y : Fin n → ℕ} (hx : x ∈ retract κ J) (hy : y ∈ retract κ J)
    {i j : Fin n} (hij : i ≠ j) (hj : 1 ≤ x j) (hxy : y = elemExch x i j)
    (hyτ'J : y + τ' ∈ J) (hxτJ : x + τ ∈ J) (hyτJ : y + τ ∈ J) (hxτ'J : x + τ' ∈ J)
    (hsum_step : (y + τ') + (x + τ) = (y + τ) + (x + τ')) :
    PolymatroidFoundation.foundationOfGroup J hJ
      (crossRatioUnit (y + τ') (x + τ) (y + τ) (x + τ') hyτ'J hxτJ hyτJ hxτ'J hsum_step) = 1 := by
  classical
  have hτl_pos : 0 < τ l := by have := hdiff l; simp only [hkl.symm, ↓reduceIte] at this; omega
  have hτ'k_pos : 0 < τ' k := by
    have := hdiff k; simp only [hkl, ↓reduceIte, sub_zero] at this; omega
  have hτ_sec := mem_sectionVectors_iff.mp hτ; have hτ'_sec := mem_sectionVectors_iff.mp hτ'
  have hxl := sectionVectors_saturate_coordinates hJ hτ_sec hτl_pos hx
  have hyl := sectionVectors_saturate_coordinates hJ hτ_sec hτl_pos hy
  have hxk := sectionVectors_saturate_coordinates hJ hτ'_sec hτ'k_pos hx
  have hyk := sectionVectors_saturate_coordinates hJ hτ'_sec hτ'k_pos hy
  have hyi : y i = x i + 1 := by rw [hxy, elemExch_apply_left x hij]
  have hyj : y j = x j - 1 := by rw [hxy, elemExch_apply_right x hij]
  have hik : i ≠ k := fun h ↦ by subst h; omega
  have hil : i ≠ l := fun h ↦ by subst h; omega
  have hjk : j ≠ k := fun h ↦ by subst h; omega
  have hjl : j ≠ l := fun h ↦ by subst h; omega
  have hx_caged : x ≤ κ := (isCaged_def _ _).mp (isCaged_retract κ J) x hx
  have hy_caged : y ≤ κ := (isCaged_def _ _).mp (isCaged_retract κ J) y hy
  have hxi_lt : x i < κ i := by have h := hy_caged i; rw [hyi] at h; exact Nat.lt_of_succ_le h
  have hyj_lt : y j < κ j := hyj ▸ (Nat.sub_lt hj zero_lt_one).trans_le (hx_caged j)
  obtain ⟨hαmax, hαproj⟩ := mem_kmax_add_of_isSectionVector hJ hτ_sec hx
  obtain ⟨_, hyτproj⟩ := mem_kmax_add_of_isSectionVector hJ hτ_sec hy
  have hτi0 : τ i = 0 := by have := congrFun hαproj i; rw [kproj_apply, Pi.add_apply] at this; omega
  have hτj0 : τ j = 0 := by
    have := congrFun hyτproj j; rw [kproj_apply, Pi.add_apply] at this; omega
  let α : Fin n → ℕ := x + τ
  let β : Fin n → ℕ := fun s ↦ if s = l then α l - 1 else if s = j then α j - 1 else α s
  have hβs : ∀ s, (β s : ℤ) =
      (x s : ℤ) + (τ s : ℤ) - (if s = l then 1 else 0) - (if s = j then 1 else 0) := fun s ↦ by
    dsimp only [β, α, Pi.add_apply]
    rcases eq_or_ne s l with rfl | hsl
    · simp [hjl.symm]; omega
    · rcases eq_or_ne s j with rfl | hsj
      · simp [hsl]; omega
      · simp [hsl, hsj]
  have hys : ∀ s, (y s : ℤ) = (x s : ℤ) + (if s = i then 1 else 0) - (if s = j then 1 else 0) :=
    fun s ↦ by
      have h := congrFun hxy s; rw [elemExch_apply] at h
      rcases eq_or_ne s i with rfl | hsi
      · simp [hij] at h ⊢; omega
      · rcases eq_or_ne s j with rfl | hsj
        · simp [hsi] at h ⊢; omega
        · simp [hsi, hsj] at h ⊢; omega
  have hxτ_eq : β + Pi.single l 1 + Pi.single j 1 = x + τ :=
    coord_sub_two_add_two_nat hβs fun s ↦ by simp only [Pi.add_apply, Nat.cast_add]; ring
  have hxτ'_eq : β + Pi.single k 1 + Pi.single j 1 = x + τ' :=
    coord_sub_two_add_two_nat hβs fun s ↦ by simp only [Pi.add_apply, Nat.cast_add, hdiff s]; ring
  have hyτ_eq : β + Pi.single l 1 + Pi.single i 1 = y + τ :=
    coord_sub_two_add_two_nat hβs fun s ↦ by simp only [Pi.add_apply, Nat.cast_add, hys s]; ring
  have hyτ'_eq : β + Pi.single k 1 + Pi.single i 1 = y + τ' :=
    coord_sub_two_add_two_nat hβs fun s ↦ by
      simp only [Pi.add_apply, Nat.cast_add, hys s, hdiff s]; ring
  have hβ_size : vecSize β + 2 = mConvexRank J := by
    have hsz : vecSize (β + Pi.single l 1 + Pi.single j 1) = vecSize α := by rw [hxτ_eq]
    rw [vecSize_add, vecSize_add, hJ.vecSize_eq_mConvexRank hxτJ] at hsz
    have h1 : vecSize (Pi.single l (1 : ℕ)) = 1 := by simp [vecSize_def]
    have h2 : vecSize (Pi.single j (1 : ℕ)) = 1 := by simp [vecSize_def]
    omega
  let iv : Fin 3 → Fin n := fun t ↦ if t = 0 then l else if t = 1 then k else i
  let jv : Fin 1 → Fin n := fun _ ↦ j
  have hiv0 : iv 0 = l := rfl; have hiv1 : iv 1 = k := rfl; have hiv2 : iv 2 = i := rfl
  have hval : IsValidGPParams J 2 β iv jv := by
    refine (isValidGPParams_def J 2 β iv jv).mpr ⟨le_rfl, by omega,
      mem_simplex_iff.mpr (by omega), fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [← Int.ofNat_le]
      rcases eq_or_ne m l with rfl | hml
      · have h1 : (minVec J m : ℤ) ≤ ((x + τ') m : ℤ) := Int.ofNat_le.mpr (minVec_le hJ hxτ'J m)
        have h4 := hdiff m; have h6 := hβs m
        simp only [Pi.add_apply, Nat.cast_add, hkl.symm, hjl.symm, ↓reduceIte] at h1 h4 h6 ⊢; omega
      · rcases eq_or_ne m j with rfl | hmj
        · have h2 : (minVec J m : ℤ) ≤ ((y + τ) m : ℤ) := Int.ofNat_le.mpr (minVec_le hJ hyτJ m)
          have h5 := hys m; have h6 := hβs m
          simp only [Pi.add_apply, Nat.cast_add, hml, hij.symm, ↓reduceIte] at h2 h5 h6 ⊢; omega
        · have h3 : (minVec J m : ℤ) ≤ ((x + τ) m : ℤ) := Int.ofNat_le.mpr (minVec_le hJ hxτJ m)
          have h6 := hβs m
          simp only [Pi.add_apply, Nat.cast_add, hml, hmj, ↓reduceIte] at h3 h6 ⊢; omega
    · rw [Fin.sum_univ_three, Fin.sum_univ_one, hiv0, hiv1, hiv2]
      dsimp only [jv]; simp only [Pi.add_apply, Pi.single_apply]
      rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_add]
      rcases eq_or_ne m l with rfl | hml
      · have h3 : ((x + τ) m : ℤ) ≤ (maxVec J m : ℤ) := Int.ofNat_le.mpr (le_maxVec hJ hxτJ m)
        have h6 := hβs m
        simp only [Pi.add_apply, Nat.cast_add, hkl.symm, hil.symm, hjl.symm, ↓reduceIte] at h3 h6 ⊢
        omega
      · rcases eq_or_ne m j with rfl | hmj
        · have h3 : ((x + τ) m : ℤ) ≤ (maxVec J m : ℤ) := Int.ofNat_le.mpr (le_maxVec hJ hxτJ m)
          have h6 := hβs m
          simp only [Pi.add_apply, Nat.cast_add, hml, hjk, hij.symm, ↓reduceIte] at h3 h6 ⊢; omega
        · rcases eq_or_ne m k with rfl | hmk
          · have h1 : ((x + τ') m : ℤ) ≤ (maxVec J m : ℤ) := Int.ofNat_le.mpr (le_maxVec hJ hxτ'J m)
            have h4 := hdiff m; have h6 := hβs m
            simp only [Pi.add_apply, Nat.cast_add, hml, hmj, hik.symm, ↓reduceIte] at h1 h4 h6 ⊢
            omega
          · rcases eq_or_ne m i with rfl | hmi
            · have h2 : ((y + τ) m : ℤ) ≤ (maxVec J m : ℤ) := Int.ofNat_le.mpr (le_maxVec hJ hyτJ m)
              have h5 := hys m; have h6 := hβs m
              simp only [Pi.add_apply, Nat.cast_add, hml, hmj, hmk, ↓reduceIte] at h2 h5 h6 ⊢; omega
            · have h3 : ((x + τ) m : ℤ) ≤ (maxVec J m : ℤ) := Int.ofNat_le.mpr (le_maxVec hJ hxτJ m)
              have h6 := hβs m
              simp only [Pi.add_apply, Nat.cast_add, hml, hmj, hmk, hmi, ↓reduceIte] at h3 h6 ⊢
              omega
  have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have hgpl0 : gpLeftVec β iv 0 = y + τ' := by
    rw [← hyτ'_eq]; ext s; rw [gpLeftVec_apply, he0, Finset.sum_pair (by decide), hiv1, hiv2]
    simp only [Pi.add_apply]; omega
  have hgpl1 : gpLeftVec β iv 1 = y + τ := by
    rw [← hyτ_eq]; ext s; rw [gpLeftVec_apply, he1, Finset.sum_pair (by decide), hiv0, hiv2]
    simp only [Pi.add_apply]; omega
  have hgpr0 : gpRightVec β iv jv 0 = x + τ := by
    rw [← hxτ_eq]; ext s; rw [gpRightVec_apply, Fin.sum_univ_one, hiv0]; rfl
  have hgpr1 : gpRightVec β iv jv 1 = x + τ' := by
    rw [← hxτ'_eq]; ext s; rw [gpRightVec_apply, Fin.sum_univ_one, hiv1]; rfl
  have hgpr2 : gpRightVec β iv jv 2 = β + Pi.single i 1 + Pi.single j 1 := by
    ext s; rw [gpRightVec_apply, Fin.sum_univ_one, hiv2]; rfl
  have hnot2 : gpRightVec β iv jv 2 ∉ J := by
    rw [hgpr2]
    exact notMem_of_sub_two_add_two_lt_cage hJ l j hjl hαproj hαmax rfl hxl hτl_pos
      (hx_caged j) hj hτj0 rfl
      (by dsimp [β, α]; simp only [hil, hij, ↓reduceIte, hτi0, add_zero]; exact hxi_lt)
      (by dsimp [β, α]; simp only [hjl, ↓reduceIte, hτj0, add_zero]
          exact (Nat.sub_lt hj zero_lt_one).trans_le (hx_caged j))
      hij
  have h0_mem : gpLeftVec β iv 0 ∈ J ∧ gpRightVec β iv jv 0 ∈ J :=
    ⟨hgpl0 ▸ hyτ'J, hgpr0 ▸ hxτJ⟩
  have h1_mem : gpLeftVec β iv 1 ∈ J ∧ gpRightVec β iv jv 1 ∈ J :=
    ⟨hgpl1 ▸ hyτJ, hgpr1 ▸ hxτ'J⟩
  have h2_not : ¬ (gpLeftVec β iv 2 ∈ J ∧ gpRightVec β iv jv 2 ∈ J) := fun h ↦ hnot2 h.2
  have hrel := normalizedGPRel_mem_foundationIdeal J hval h1_mem.1 h1_mem.2
  rw [normalizedGPRel_eq_sum, Fin.sum_univ_three,
    dite_eq_left_of_eq_true (eq_true h0_mem), dite_eq_left_of_eq_true (eq_true h1_mem),
    dite_eq_right_of_eq_false (eq_false h2_not), add_zero, crossRatioUnit_self,
    ← MonoidAlgebra.one_def, add_comm,
    crossRatioUnit_congr hgpl0 hgpr0 hgpl1 hgpr1 hyτ'J hxτJ hyτJ hxτ'J hsum_step] at hrel
  exact (PolymatroidFoundation.foundationOfGroup_eq_one_iff J hJ _).mpr
    (mem_quotientSubgroup_of_one_add_single_mem hrel)

private lemma foundationOfGroup_crossRatioUnit_adjacent_sections_eq_one {n : ℕ}
    {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ J) (hτ' : τ' ∈ sectionVectors κ J) (k l : Fin n)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0))
    {x₀ y : Fin n → ℕ} (hx₀ : x₀ ∈ retract κ J) (hy : y ∈ retract κ J)
    (hyτJ : y + τ ∈ J) (hx₀τ'J : x₀ + τ' ∈ J) (hx₀τJ : x₀ + τ ∈ J) (hyτ'J : y + τ' ∈ J)
    (hsum : (y + τ) + (x₀ + τ') = (x₀ + τ) + (y + τ')) :
    PolymatroidFoundation.foundationOfGroup J hJ
      (crossRatioUnit (y + τ) (x₀ + τ') (x₀ + τ) (y + τ') hyτJ hx₀τ'J hx₀τJ hyτ'J hsum) = 1 := by
  by_cases hkl : k = l
  · subst hkl
    have hτeq : τ = τ' := funext fun m ↦ by have := hdiff m; omega
    rcases hτeq with rfl
    have hu1 : crossRatioUnit (y + τ) (x₀ + τ) (x₀ + τ) (y + τ) hyτJ hx₀τ'J hx₀τJ hyτ'J hsum =
        1 := by
      apply Multiplicative.toAdd.injective; apply Subtype.ext
      rw [toAdd_one, crossRatioUnit_toAdd]
      ext p; simp only [AddSubgroup.coe_zero, Finsupp.zero_apply, crossRatioVec_val,
        Finsupp.add_apply, Finsupp.neg_apply]; omega
    rw [hu1, map_one]
  · have hmemJ : ∀ z ∈ retract κ J, z + τ ∈ J ∧ z + τ' ∈ J := fun z hz ↦
      ⟨kmax_subset κ J (mem_kmax_add_of_isSectionVector hJ (mem_sectionVectors_iff.mp hτ) hz).1,
       kmax_subset κ J (mem_kmax_add_of_isSectionVector hJ (mem_sectionVectors_iff.mp hτ') hz).1⟩
    have hRetM : IsMConvex (finsuppEquivFin.symm '' retract κ J) := by
      have h := (isMConvexSet_iff_isMConvex.mp (isMConvexSet_retract hJ κ)).2
      rwa [finsuppEquivFin_def]
    have hchain := hRetM.reflTransGen_elemStep (Set.mem_image_of_mem _ hx₀)
      (Set.mem_image_of_mem _ hy)
    suffices hgen : ∀ (b : Fin n →₀ ℕ) (hb : finsuppEquivFin b ∈ retract κ J),
        Relation.ReflTransGen (IsMConvex.ElemStep (finsuppEquivFin.symm '' retract κ J))
          (finsuppEquivFin.symm x₀) b →
        PolymatroidFoundation.foundationOfGroup J hJ
          (crossRatioUnit (finsuppEquivFin b + τ) (x₀ + τ') (x₀ + τ) (finsuppEquivFin b + τ')
            (hmemJ _ hb).1 hx₀τ'J hx₀τJ (hmemJ _ hb).2 (by ext r; simp [Pi.add_apply]; omega)) = 1
        by
      have hy_hb : finsuppEquivFin (finsuppEquivFin.symm y) ∈ retract κ J := by
        rw [finsuppEquivFin.apply_symm_apply]; exact hy
      have hfin := hgen (finsuppEquivFin.symm y) hy_hb hchain
      rwa [crossRatioUnit_congr (congrArg (· + τ) (finsuppEquivFin.apply_symm_apply y)) rfl rfl
        (congrArg (· + τ') (finsuppEquivFin.apply_symm_apply y))
        hyτJ hx₀τ'J hx₀τJ hyτ'J hsum] at hfin
    intro b hb hab; induction hab with
    | refl =>
      rw [crossRatioUnit_congr (congrArg (· + τ) (finsuppEquivFin.apply_symm_apply x₀)) rfl rfl
        (congrArg (· + τ') (finsuppEquivFin.apply_symm_apply x₀))
        hx₀τJ hx₀τ'J hx₀τJ hx₀τ'J rfl, crossRatioUnit_self, map_one]
    | @tail u w _ hstep ih =>
      obtain ⟨i, j, hij, hj', hux, hwx, hweq, _⟩ := elemStep_image_spec_fin hstep
      have ih_u := ih hux
      have hstep_one := elemStep_foundation_crossRatioUnit_eq_one hJ hτ hτ' hkl hdiff hux hwx
        hij hj' hweq (hmemJ _ hwx).2 (hmemJ _ hux).1 (hmemJ _ hwx).1 (hmemJ _ hux).2
        (by ext r; simp [Pi.add_apply]; omega)
      have hmul_eq : crossRatioUnit (finsuppEquivFin w + τ) (x₀ + τ') (x₀ + τ)
          (finsuppEquivFin w + τ') (hmemJ _ hwx).1 hx₀τ'J hx₀τJ (hmemJ _ hwx).2
          (by ext r; simp [Pi.add_apply]; omega) =
          crossRatioUnit (finsuppEquivFin u + τ) (x₀ + τ') (x₀ + τ) (finsuppEquivFin u + τ')
            (hmemJ _ hux).1 hx₀τ'J hx₀τJ (hmemJ _ hux).2
            (by ext r; simp [Pi.add_apply]; omega) *
          (crossRatioUnit (finsuppEquivFin w + τ') (finsuppEquivFin u + τ)
            (finsuppEquivFin w + τ) (finsuppEquivFin u + τ')
            (hmemJ _ hwx).2 (hmemJ _ hux).1 (hmemJ _ hwx).1 (hmemJ _ hux).2
            (by ext r; simp [Pi.add_apply]; omega))⁻¹ := by
        apply Multiplicative.toAdd.injective; apply Subtype.ext
        rw [toAdd_mul, toAdd_inv, crossRatioUnit_toAdd, crossRatioUnit_toAdd, crossRatioUnit_toAdd]
        ext p; simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, crossRatioVec_val,
          Finsupp.add_apply, Finsupp.neg_apply]; omega
      rw [hmul_eq, map_mul, map_inv, ih_u, hstep_one, inv_one, mul_one]

/-- **Theorem 7.5**: if $f$ is a representation of $J = \mathrm{supp}(f)$ over a near-idempotent
tract $F$ and $\tau, \tau' = \tau + e_k - e_l$ are section-defining vectors for
$\mathrm{proj}_\kappa \colon J^{\max_\kappa} \to \mathrm{Ret}_\kappa(J)$, then there exists
$u \in F^\times$ such that $\mathrm{Ret}_\kappa^\tau(f) = u \cdot \mathrm{Ret}_\kappa^{\tau'}(f)$.
-/
theorem representations_projective_equivalence {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) (k l : Fin n)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0)) :
    ∃ u : Fˣ, gfRetract κ τ f = u • gfRetract κ τ' f := by
  have hJ := hf.isMConvexGenFun.isMConvexSet; obtain ⟨x₀, hx₀⟩ := retract_nonempty hJ κ
  have hmemJ : ∀ z ∈ retract κ f.supp, z + τ ∈ f.supp ∧ z + τ' ∈ f.supp := fun z hz ↦
    ⟨kmax_subset κ f.supp (mem_kmax_add_of_isSectionVector hJ (mem_sectionVectors_iff.mp hτ) hz).1,
     kmax_subset κ f.supp (mem_kmax_add_of_isSectionVector hJ (mem_sectionVectors_iff.mp hτ') hz).1⟩
  let u₀ := Units.mk0 (f.coeff (x₀ + τ)) (ExpGenFun.coeff_ne_zero_of_mem_supp (hmemJ x₀ hx₀).1)
  let v₀ := Units.mk0 (f.coeff (x₀ + τ')) (ExpGenFun.coeff_ne_zero_of_mem_supp (hmemJ x₀ hx₀).2)
  refine ⟨u₀ * v₀⁻¹, ?_⟩
  ext y; rw [ExpGenFun.coeff_units_smul]
  by_cases hy : y ∈ retract κ f.supp
  · rw [coeff_gfRetract_of_mem κ τ hy, coeff_gfRetract_of_mem κ τ' hy]
    have hone := foundationOfGroup_crossRatioUnit_adjacent_sections_eq_one hJ hτ hτ' k l hdiff
      hx₀ hy (hmemJ y hy).1 (hmemJ x₀ hx₀).2 (hmemJ x₀ hx₀).1 (hmemJ y hy).2
      (by ext r; simp [Pi.add_apply]; omega)
    have hval := congrArg (fun z : (PolymatroidFoundation f.supp hJ)ˣ ↦
      repToFoundationHom hf (z : PolymatroidFoundation f.supp hJ)) hone
    rw [repToFoundationHom_foundationOfGroup, Units.val_one, map_one,
      repCrossRatioHom_crossRatioUnit] at hval
    have hc1 : f.coeff (x₀ + τ) ≠ 0 := ExpGenFun.coeff_ne_zero_of_mem_supp (hmemJ x₀ hx₀).1
    have hc2 : f.coeff (x₀ + τ') ≠ 0 := ExpGenFun.coeff_ne_zero_of_mem_supp (hmemJ x₀ hx₀).2
    have hc3 : f.coeff (y + τ') ≠ 0 := ExpGenFun.coeff_ne_zero_of_mem_supp (hmemJ y hy).2
    have hmul := congrArg (fun a : F ↦ a * (f.coeff (y + τ') * f.coeff (x₀ + τ) *
      (f.coeff (x₀ + τ'))⁻¹)) hval
    dsimp only [u₀, v₀] at hmul ⊢
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0]
    calc f.coeff (y + τ)
        = f.coeff (y + τ) * (f.coeff (x₀ + τ') * (f.coeff (x₀ + τ'))⁻¹) *
            (f.coeff (x₀ + τ) * (f.coeff (x₀ + τ))⁻¹) *
            (f.coeff (y + τ') * (f.coeff (y + τ'))⁻¹) := by
          rw [mul_inv_cancel₀ hc2, mul_inv_cancel₀ hc1, mul_inv_cancel₀ hc3,
            mul_one, mul_one, mul_one]
      _ = (f.coeff (y + τ) * f.coeff (x₀ + τ') * (f.coeff (x₀ + τ))⁻¹ * (f.coeff (y + τ'))⁻¹) *
            (f.coeff (y + τ') * f.coeff (x₀ + τ) * (f.coeff (x₀ + τ'))⁻¹) := by ac_rfl
      _ = 1 * (f.coeff (y + τ') * f.coeff (x₀ + τ) * (f.coeff (x₀ + τ'))⁻¹) := by
          simpa using hmul
      _ = f.coeff (x₀ + τ) * (f.coeff (x₀ + τ'))⁻¹ * f.coeff (y + τ') := by ac_rfl
  · rw [coeff_gfRetract_of_notMem κ τ hy, coeff_gfRetract_of_notMem κ τ' hy, mul_zero]

/-- `ProjEquiv` formulation of **Theorem 7.5**. -/
theorem projEquiv_of_representation_sections {n : ℕ} {F : Type*} [Hyperstructure.Tract F]
    {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) (k l : Fin n)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0)) :
    ProjEquiv (gfRetract κ τ f) (gfRetract κ τ' f) :=
  projEquiv_iff_exists_smul.mpr (representations_projective_equivalence hf hτ hτ' k l hdiff)

/-- **Corollary 7.6**: for any strong GP representation $f$ over a near-idempotent tract $F$ and any
two section-defining vectors $\tau, \tau'$ for $\mathrm{proj}_\kappa \colon
\mathrm{supp}(f)^{\max_\kappa} \to \mathrm{Ret}_\kappa(\mathrm{supp}(f))$, the section retractions
$\mathrm{Ret}_\kappa^\tau(f)$ and $\mathrm{Ret}_\kappa^{\tau'}(f)$ are projectively equivalent. -/
theorem all_representation_sections_projectively_equiv {n : ℕ} {F : Type*}
    [Hyperstructure.Tract F] {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) :
    ProjEquiv (gfRetract κ τ f) (gfRetract κ τ' f) := by
  have hSecM : IsMConvex (finsuppEquivFin.symm '' sectionVectors κ f.supp) := by
    have h := (isMConvexSet_iff_isMConvex.mp
      (isMConvexSet_sectionVectors hf.isMConvexGenFun.isMConvexSet κ)).2
    rwa [finsuppEquivFin_def]
  have hchain := hSecM.reflTransGen_elemStep (Set.mem_image_of_mem _ hτ)
    (Set.mem_image_of_mem _ hτ')
  suffices hgen : ∀ b : Fin n →₀ ℕ,
      Relation.ReflTransGen (IsMConvex.ElemStep (finsuppEquivFin.symm '' sectionVectors κ f.supp))
        (finsuppEquivFin.symm τ) b →
      ProjEquiv (gfRetract κ τ f) (gfRetract κ (finsuppEquivFin b) f) from
    by simpa using hgen (finsuppEquivFin.symm τ') hchain
  intro b hab; induction hab with
  | refl => simpa using ProjEquiv.refl (gfRetract κ τ f)
  | @tail u w _ hstep ih =>
    obtain ⟨k, l, _, _, hu_sec, hw_sec, _, hdiff⟩ := elemStep_image_spec_fin hstep
    exact ih.trans (projEquiv_of_representation_sections hf hu_sec hw_sec k l hdiff)

/-- Unit-scaling form of **Corollary 7.6**. -/
theorem exists_units_smul_of_representation_sections {n : ℕ} {F : Type*}
    [Hyperstructure.Tract F] {f : ExpGenFun n F} (hf : IsStrongGPGenFun f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) :
    ∃ u : Fˣ, gfRetract κ τ f = u • gfRetract κ τ' f :=
  projEquiv_iff_exists_smul.mp (all_representation_sections_projectively_equiv hf hτ hτ')

private lemma foundationRetractHom_eq_of_adjacent_sections {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ J) (hτ' : τ' ∈ sectionVectors κ J) (k l : Fin n)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0)) :
    foundationRetractHom hJ (mem_sectionVectors_iff.mp hτ) =
      foundationRetractHom hJ (mem_sectionVectors_iff.mp hτ') := by
  classical
  have hτ_sec := mem_sectionVectors_iff.mp hτ; have hτ'_sec := mem_sectionVectors_iff.mp hτ'
  obtain ⟨x₀, hx₀⟩ := retract_nonempty hJ κ
  have hx₀τJ : x₀ + τ ∈ J :=
    kmax_subset κ J (mem_kmax_add_of_isSectionVector hJ hτ_sec hx₀).1
  have hx₀τ'J : x₀ + τ' ∈ J :=
    kmax_subset κ J (mem_kmax_add_of_isSectionVector hJ hτ'_sec hx₀).1
  apply PolymatroidFoundation.tractHom_ext; intro g
  rw [foundationRetractHom_foundationOfGroup, foundationRetractHom_foundationOfGroup]
  apply congrArg Units.val
  let eτ := crossRatioEmbAddHom (retractSectionEmb hJ hτ_sec) (toIntVec τ)
    (fun x r ↦ by simp [Pi.add_apply])
  let eτ' := crossRatioEmbAddHom (retractSectionEmb hJ hτ'_sec) (toIntVec τ')
    (fun x r ↦ by simp [Pi.add_apply])
  let m := Multiplicative.toAdd g
  let u : ↥(retract κ J) → CrossRatioAddGroup J := fun y ↦
    crossRatioVec (y.1 + τ) (x₀ + τ') (x₀ + τ) (y.1 + τ')
      (retractSectionEmb hJ hτ_sec y).2 hx₀τ'J hx₀τJ (retractSectionEmb hJ hτ'_sec y).2
      (by ext r; simp [Pi.add_apply]; omega)
  have htel : eτ m - eτ' m = ∑ y ∈ m.1.support, (m.1 y) • u y := by
    apply Subtype.ext
    change (eτ m).1 - (eτ' m).1 = (CrossRatioAddGroup J).subtype (∑ y ∈ m.1.support, (m.1 y) • u y)
    rw [map_sum]
    have hrhs : ∑ y ∈ m.1.support, (CrossRatioAddGroup J).subtype ((m.1 y) • u y) =
        ∑ y ∈ m.1.support,
          ((Finsupp.single (retractSectionEmb hJ hτ_sec y) (m.1 y) -
              Finsupp.single (retractSectionEmb hJ hτ'_sec y) (m.1 y)) +
            (m.1 y) • Finsupp.single (⟨x₀ + τ', hx₀τ'J⟩ : J) (1 : ℤ) -
            (m.1 y) • Finsupp.single (⟨x₀ + τ, hx₀τJ⟩ : J) (1 : ℤ)) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_zsmul]; dsimp only [AddSubgroup.subtype_apply, u]
      rw [crossRatioVec_val]; ext a
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply,
        Finsupp.single_apply, zsmul_eq_mul, Int.cast_id]
      split_ifs <;> ring
    rw [hrhs, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdeg0 : ∑ y ∈ m.1.support, m.1 y = 0 := (mem_crossRatioAddGroup_iff.mp m.2).1
    rw [← Finset.sum_smul, ← Finset.sum_smul, hdeg0, zero_smul, zero_smul, add_zero, sub_zero]
    rfl
  have hdiv_one : PolymatroidFoundation.foundationOfGroup J hJ
      (Multiplicative.ofAdd (eτ m - eτ' m)) = 1 := by
    rw [htel, ofAdd_sum, map_prod]
    refine Finset.prod_eq_one fun y _ ↦ ?_
    rw [ofAdd_zsmul, map_zpow]
    have hy1 := foundationOfGroup_crossRatioUnit_adjacent_sections_eq_one hJ hτ hτ' k l hdiff
      hx₀ y.2 (retractSectionEmb hJ hτ_sec y).2 hx₀τ'J hx₀τJ
      (retractSectionEmb hJ hτ'_sec y).2 (by ext r; simp [Pi.add_apply]; omega)
    have hu_eq : Multiplicative.ofAdd (u y) = crossRatioUnit (y.1 + τ) (x₀ + τ') (x₀ + τ)
        (y.1 + τ') (retractSectionEmb hJ hτ_sec y).2 hx₀τ'J hx₀τJ
        (retractSectionEmb hJ hτ'_sec y).2 (by ext r; simp [Pi.add_apply]; omega) :=
      Multiplicative.toAdd.injective (crossRatioUnit_toAdd _ _ _ _ _ _ _ _ _).symm
    rw [hu_eq, hy1, one_zpow]
  rw [ofAdd_sub, map_div, div_eq_one] at hdiv_one; exact hdiv_one

/-- **Section-Independence of the Foundation Retraction Morphism (Concluding Remark)**:
for any M-convex set $J$, cage $\kappa$, and any two section-defining vectors $\tau, \tau'$ for
$\mathrm{proj}_\kappa \colon J^{\max_\kappa} \to \mathrm{Ret}_\kappa(J)$, the induced foundation
homomorphisms $F_{\mathrm{Ret}_\kappa(J)} \to F_J$ are equal. -/
theorem foundationRetractHom_eq_of_section {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ τ' : Fin n → ℕ} (hτ : IsSectionVector κ J τ) (hτ' : IsSectionVector κ J τ') :
    foundationRetractHom hJ hτ = foundationRetractHom hJ hτ' := by
  have hSecM : IsMConvex (finsuppEquivFin.symm '' sectionVectors κ J) := by
    have h := (isMConvexSet_iff_isMConvex.mp (isMConvexSet_sectionVectors hJ κ)).2
    rwa [finsuppEquivFin_def]
  have hτ_mem : τ ∈ sectionVectors κ J := mem_sectionVectors_iff.mpr hτ
  have hτ'_mem : τ' ∈ sectionVectors κ J := mem_sectionVectors_iff.mpr hτ'
  have hchain := hSecM.reflTransGen_elemStep (Set.mem_image_of_mem _ hτ_mem)
    (Set.mem_image_of_mem _ hτ'_mem)
  suffices hgen : ∀ (b : Fin n →₀ ℕ) (hb : finsuppEquivFin b ∈ sectionVectors κ J),
      Relation.ReflTransGen (IsMConvex.ElemStep (finsuppEquivFin.symm '' sectionVectors κ J))
        (finsuppEquivFin.symm τ) b →
      foundationRetractHom hJ hτ = foundationRetractHom hJ (mem_sectionVectors_iff.mp hb) by
    have hfin := hgen (finsuppEquivFin.symm τ')
      (by rw [finsuppEquivFin.apply_symm_apply]; exact hτ'_mem) hchain
    have hτ'_eq : finsuppEquivFin (finsuppEquivFin.symm τ') = τ' :=
      finsuppEquivFin.apply_symm_apply τ'
    simpa only [hτ'_eq] using hfin
  intro b hb hab; induction hab with
  | refl =>
    have hτ_eq : finsuppEquivFin (finsuppEquivFin.symm τ) = τ :=
      finsuppEquivFin.apply_symm_apply τ
    simp only [hτ_eq]
  | @tail u w _ hstep ih =>
    obtain ⟨k, l, _, _, hu_sec, hw_sec, _, hdiff⟩ := elemStep_image_spec_fin hstep
    exact (ih hu_sec).trans
      (foundationRetractHom_eq_of_adjacent_sections hJ hu_sec hw_sec k l hdiff)

end SectionProjectiveEquivalence

end
end Papers.arxiv_2608_17130
