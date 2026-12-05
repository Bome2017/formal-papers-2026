module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22297.AdditiveExtension

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# The $k = 2$ Linear Case and Semilinear Equivalence Invariance

This module formalizes the $k = 2$ linear extension theorem and semilinear-equivalence pullback
needed for Remark `\label{rem:properlyadd}` of Alderson (`arXiv:2607.22297v1`), under standard
Lean axioms:

1. The $k = 2$ case of the Alderson--Gács linear extensions theorem
   (`isLinearCode_k_two_extendable_iff_linearly_extendable`).
2. Semilinear/monomial equivalence (`AreSemilinearlyEquiv`) and its invariance properties:
   reflexivity, symmetry, transitivity, code equivalence (`AreCodesEquivalent`), preservation of
   additive codes, and pullback of additive and linear extendability
   (`AreSemilinearlyEquiv.isAdditivelyExtendable`,
   `AreSemilinearlyEquiv.isAdditivelyExtendable_of_linear`,
   `not_semilinearlyEquiv_linear_of_extendable_k_two`).

## Main declarations

* `isLinearCode_k_two_extendable_iff_linearly_extendable`
* `AreSemilinearlyEquiv`, `areSemilinearlyEquiv_def`, `areSemilinearlyEquiv_iff`,
  `AreSemilinearlyEquiv.refl`, `AreSemilinearlyEquiv.symm`, `AreSemilinearlyEquiv.trans`,
  `AreSemilinearlyEquiv.areCodesEquivalent`, `AreSemilinearlyEquiv.isAdditiveCode_of_linear`
* `IsAdditivelyExtendable.restrictScalars`, `AreSemilinearlyEquiv.isAdditivelyExtendable`,
  `AreSemilinearlyEquiv.isAdditivelyExtendable_of_linear`,
  `not_semilinearlyEquiv_linear_of_extendable_k_two`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Remark `\label{rem:properlyadd}` ($k = 2$ linear case and semilinear equivalence):
  `isLinearCode_k_two_extendable_iff_linearly_extendable`, `AreSemilinearlyEquiv`,
  `AreSemilinearlyEquiv.isAdditivelyExtendable_of_linear`,
  `not_semilinearlyEquiv_linear_of_extendable_k_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. The $k = 2$ Linear Extension Theorem and Semilinear Equivalence (`rem:properlyadd`) -/

section SemilinearAndLinear

/-- The $k = 2$ case of the Alderson--Gács linear extensions theorem: a $2$-dimensional
$E$-linear code is extendable if and only if it admits an $E$-linear extension. -/
theorem isLinearCode_k_two_extendable_iff_linearly_extendable {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {n d : ℕ} {C : Submodule E (Fin n → E)}
    (hC : IsAdditiveCode E E n 2 d C) :
    IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable E E n 2 d C := by
  refine ⟨fun hex ↦ ?_, fun hext ↦ hext.isExtendable⟩
  let ε := hC.encodingEquiv
  obtain ⟨T, hTcard, hTtrans⟩ := hex.exists_transversal_ncard_eq hC ε
  have hcard1 : T.ncard = Fintype.card E := by
    rw [hTcard, Module.finrank_self, mul_one, Nat.card_eq_fintype_card, pow_one]
  have hnt : T.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp (by
    rw [hcard1]; exact Fintype.one_lt_card)
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  let P := Projectivization.mk E (u - v) (sub_ne_zero.mpr huv)
  let Λ := Projectivization.Subspace.span {P}
  have hdimΛ : Module.finrank E Λ.submodule =
      2 * Module.finrank E E - Module.finrank E E := by
    rw [Projectivization.Subspace.submodule_span_singleton, P.finrank_submodule,
      Module.finrank_self]
  have hdisj : Disjoint (Λ : Set (ℙ E (Fin (2 * Module.finrank E E) → E)))
      (fatPoints (dualSystem ε) d) := by
    rw [Set.disjoint_left]
    intro Q hQ hfat
    have hQsub : Q.submodule ≤ P.submodule := by
      have := Projectivization.Subspace.submodule.monotone
        (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hQ))
      simpa [Λ] using this
    have hQP : Q = P := Projectivization.submodule_injective
      (Submodule.eq_of_le_of_finrank_eq hQsub (by rw [Q.finrank_submodule, P.finrank_submodule]))
    subst hQP
    exact (Set.disjoint_left.mp (isTransversal_iff.mp hTtrans))
      ⟨u, hu, v, hv, sub_ne_zero.mpr huv, rfl⟩ hfat
  exact (isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mpr ⟨Λ, hdimΛ, hdisj⟩

/-- Two codes `C₁, C₂ : Set (Fin n → E)` are monomially/semilinearly equivalent if there exist
a coordinate permutation `π`, nonzero coordinate multipliers `c : Fin n → Eˣ`, and a field
automorphism `τ : E ≃+* E` carrying `C₁` onto `C₂` via `fun w i ↦ c i * τ (w (π i))`. -/
def AreSemilinearlyEquiv {E : Type*} [Field E] {n : ℕ}
    (C₁ C₂ : Set (Fin n → E)) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (c : Fin n → Eˣ) (τ : E ≃+* E),
    (fun w (i : Fin n) ↦ (c i : E) * τ (w (π i))) '' C₁ = C₂

/-- Definitional unfolding of `AreSemilinearlyEquiv`. -/
theorem areSemilinearlyEquiv_def {E : Type*} [Field E] {n : ℕ}
    (C₁ C₂ : Set (Fin n → E)) :
    AreSemilinearlyEquiv C₁ C₂ =
      ∃ (π : Equiv.Perm (Fin n)) (c : Fin n → Eˣ) (τ : E ≃+* E),
        (fun w (i : Fin n) ↦ (c i : E) * τ (w (π i))) '' C₁ = C₂ := by rfl

/-- Characterization of `AreSemilinearlyEquiv`. -/
@[simp, grind =]
theorem areSemilinearlyEquiv_iff {E : Type*} [Field E] {n : ℕ}
    {C₁ C₂ : Set (Fin n → E)} :
    AreSemilinearlyEquiv C₁ C₂ ↔
      ∃ (π : Equiv.Perm (Fin n)) (c : Fin n → Eˣ) (τ : E ≃+* E),
        (fun w (i : Fin n) ↦ (c i : E) * τ (w (π i))) '' C₁ = C₂ := by rfl

/-- Semilinear equivalence is reflexive. -/
theorem AreSemilinearlyEquiv.refl {E : Type*} [Field E] {n : ℕ} (C : Set (Fin n → E)) :
    AreSemilinearlyEquiv C C := by
  rw [areSemilinearlyEquiv_iff]
  exact ⟨Equiv.refl _, fun _ ↦ 1, RingEquiv.refl _, by simp⟩

/-- Semilinear equivalence is symmetric. -/
theorem AreSemilinearlyEquiv.symm {E : Type*} [Field E] {n : ℕ} {C₁ C₂ : Set (Fin n → E)}
    (h : AreSemilinearlyEquiv C₁ C₂) :
    AreSemilinearlyEquiv C₂ C₁ := by
  rw [areSemilinearlyEquiv_iff] at h ⊢
  obtain ⟨π, c, τ, rfl⟩ := h
  let c' : Fin n → Eˣ := fun j ↦
    Units.mk0 (τ.symm (c (π.symm j) : E)⁻¹)
      ((map_ne_zero τ.symm).mpr (inv_ne_zero (Units.ne_zero _)))
  refine ⟨π.symm, c', τ.symm, ?_⟩
  ext w
  simp only [Set.mem_image, c', Units.val_mk0]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    convert hu using 1
    ext j
    simp
  · intro hw
    refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
    ext j
    simp

/-- Semilinear equivalence is transitive. -/
theorem AreSemilinearlyEquiv.trans {E : Type*} [Field E] {n : ℕ} {C₁ C₂ C₃ : Set (Fin n → E)}
    (h1 : AreSemilinearlyEquiv C₁ C₂) (h2 : AreSemilinearlyEquiv C₂ C₃) :
    AreSemilinearlyEquiv C₁ C₃ := by
  rw [areSemilinearlyEquiv_iff] at h1 h2 ⊢
  obtain ⟨π1, c1, τ1, rfl⟩ := h1
  obtain ⟨π2, c2, τ2, rfl⟩ := h2
  let c' : Fin n → Eˣ := fun i ↦ Units.mk0 ((c2 i : E) * τ2 (c1 (π2 i) : E)) (by
    exact mul_ne_zero (Units.ne_zero _) (by simp))
  refine ⟨π2.trans π1, c', τ1.trans τ2, ?_⟩
  rw [Set.image_image]
  refine congrArg (· '' C₁) (funext fun w ↦ funext fun i ↦ ?_)
  simp [c', mul_assoc]

/-- Semilinear equivalence implies general isometric code equivalence. -/
theorem AreSemilinearlyEquiv.areCodesEquivalent {E : Type*} [Field E] {n : ℕ}
    {C₁ C₂ : Set (Fin n → E)} (h : AreSemilinearlyEquiv C₁ C₂) :
    AreCodesEquivalent C₁ C₂ := by
  rw [areSemilinearlyEquiv_iff] at h
  rw [areCodesEquivalent_iff]
  obtain ⟨π, c, τ, hmap⟩ := h
  refine ⟨⟨Equiv.refl E⟩, π, fun i ↦
    { toFun := fun x ↦ (c i : E) * τ x
      invFun := fun y ↦ τ.symm ((c i)⁻¹ * y)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }, hmap⟩

private noncomputable def restrictRingEquivToSubfield {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite F] (τ : E ≃+* E) :
    {σ : F ≃+* F // ∀ a : F, algebraMap F E (σ a) = τ (algebraMap F E a)} := by
  have hmem : ∀ a : F, τ (algebraMap F E a) ∈ Set.range (algebraMap F E) := by
    intro a
    rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap, ← map_pow]
    congr 1
    exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := F) (L := E)
      (algebraMap F E a)).mpr ⟨a, rfl⟩
  have hmem_inv : ∀ a : F, τ.symm (algebraMap F E a) ∈ Set.range (algebraMap F E) := by
    intro a
    rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap, ← map_pow]
    congr 1
    exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := F) (L := E)
      (algebraMap F E a)).mpr ⟨a, rfl⟩
  let toF : F → F := fun a ↦ Classical.choose (hmem a)
  let invF : F → F := fun a ↦ Classical.choose (hmem_inv a)
  have hto : ∀ a, algebraMap F E (toF a) = τ (algebraMap F E a) :=
    fun a ↦ Classical.choose_spec (hmem a)
  have hinv : ∀ a, algebraMap F E (invF a) = τ.symm (algebraMap F E a) :=
    fun a ↦ Classical.choose_spec (hmem_inv a)
  have hinj : Function.Injective (algebraMap F E) := RingHom.injective (algebraMap F E)
  refine ⟨
    { toFun := toF
      invFun := invF
      left_inv := fun a ↦ hinj (by rw [hinv, hto, τ.symm_apply_apply])
      right_inv := fun a ↦ hinj (by rw [hto, hinv, τ.apply_symm_apply])
      map_mul' := fun a b ↦ hinj (by simp only [map_mul, hto])
      map_add' := fun a b ↦ hinj (by simp only [map_add, hto]) },
    hto⟩

/-- If an additive $(n, k, d)_{q^m/q}$-code `C` is semilinearly equivalent to an $E$-linear code
`L : Submodule E (Fin n → E)`, then `L` is an $E$-linear $[n, k, d]_{q^m}$-code
(`IsAdditiveCode E E n k d L`). -/
theorem AreSemilinearlyEquiv.isAdditiveCode_of_linear {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) {L : Submodule E (Fin n → E)}
    (heq : AreSemilinearlyEquiv (C : Set (Fin n → E)) (L : Set (Fin n → E))) :
    IsAdditiveCode E E n k d L := by
  have _ : Finite F := hC.finite_left
  have _ : Finite E := hC.finite_right
  let _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Finite C := Module.finite_of_finite F
  have _ : Finite L := Module.finite_of_finite E
  have hcardC : (C : Set (Fin n → E)).ncard = Fintype.card E ^ k :=
    (isGeneralCode_iff.mp hC.isGeneralCode).2.2.1
  have hcardL_set : (L : Set (Fin n → E)).ncard = Fintype.card E ^ k := by
    rw [← heq.areCodesEquivalent.ncard_eq, hcardC]
  have hcardL_fin : (L : Set (Fin n → E)).ncard = Fintype.card E ^ Module.finrank E L := by
    rw [← Nat.card_coe_set_eq, show Nat.card ↥(L : Set (Fin n → E)) = Nat.card L from rfl,
      Module.natCard_eq_pow_finrank (K := E) (V := L), Nat.card_eq_fintype_card]
  have hdimL : Module.finrank E L = k * Module.finrank E E := by
    have hpow := Nat.pow_right_injective Fintype.one_lt_card (hcardL_fin.symm.trans hcardL_set)
    simpa [Module.finrank_self] using hpow
  have hdistL : Set.hammingMinDist (L : Set (Fin n → E)) = d :=
    heq.areCodesEquivalent.hammingMinDist_eq.symm.trans hC.hammingMinDist_eq
  rw [isAdditiveCode_iff]
  exact ⟨hC.finite_right, hC.finite_right, hC.one_le_k, hC.k_le_n, hdimL, hdistL⟩

/-- An $E$-linear extension of an $E$-linear code `L` is in particular an $F$-additive
extension of `L.restrictScalars F`. -/
theorem IsAdditivelyExtendable.restrictScalars {F E : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq E] {n k d : ℕ} {L : Submodule E (Fin n → E)}
    (hext : IsAdditivelyExtendable E E n k d L) :
    IsAdditivelyExtendable F E n k d (L.restrictScalars F) := by
  rw [isAdditivelyExtendable_iff] at hext ⊢
  obtain ⟨L', hL', hext'⟩ := hext
  rw [isExtensionOf_iff] at hext'
  obtain ⟨j, hj⟩ := hext'
  have _ : Finite E := hL'.finite_right
  have _ : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Module.Free F E := Module.Free.of_divisionRing F E
  have _ : Module.Free E L' := Module.Free.of_divisionRing E L'
  have hdim : Module.finrank F (L'.restrictScalars F) = k * Module.finrank F E := by
    have hmul := Module.finrank_mul_finrank F E L'
    have hL'dim : Module.finrank E L' = k := by
      simpa [Module.finrank_self] using hL'.finrank_eq
    rw [show Module.finrank F L' = Module.finrank F (L'.restrictScalars F) from rfl] at hmul
    rw [← hmul, hL'dim, mul_comm]
  refine ⟨L'.restrictScalars F, ?_, ?_⟩
  · rw [isAdditiveCode_iff]
    exact ⟨‹Finite F›, hL'.finite_right, hL'.one_le_k, hL'.k_le_n, hdim, hL'.hammingMinDist_eq⟩
  · rw [isExtensionOf_iff]; exact ⟨j, hj⟩

private noncomputable def permInsertLast {n : ℕ} (j : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  let f : Fin (n + 1) → Fin (n + 1) := j.insertNth (Fin.last n) fun i ↦ (π i).castSucc
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = j <;> by_cases hb : b = j
    · exact ha.trans hb.symm
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
      simp only [f, ha, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab.symm (Fin.castSucc_ne_last _)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
      simp only [f, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab (Fin.castSucc_ne_last _)
    · obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq hb
      simp only [f, Fin.insertNth_apply_succAbove] at hab
      have h1 : π i₁ = π i₂ := Fin.castSucc_inj.mp hab
      rw [π.injective h1]
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

/-- Additive extendability is invariant under semilinear equivalence: if `C₁` is semilinearly
equivalent to `C₂` and `C₂` admits an additive extension, then so does `C₁`
(`rem:properlyadd`). -/
theorem AreSemilinearlyEquiv.isAdditivelyExtendable {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C₁ C₂ : Submodule F (Fin n → E)}
    (heq : AreSemilinearlyEquiv (C₁ : Set (Fin n → E)) (C₂ : Set (Fin n → E)))
    (hex : IsAdditivelyExtendable F E n k d C₂) :
    IsAdditivelyExtendable F E n k d C₁ := by
  rw [areSemilinearlyEquiv_iff] at heq
  obtain ⟨π, c, τ, hmap⟩ := heq
  rw [isAdditivelyExtendable_iff] at hex ⊢
  obtain ⟨C₂', hC₂', hext'⟩ := hex
  rw [isExtensionOf_iff] at hext'
  obtain ⟨j, hj⟩ := hext'
  have _ : Finite F := hC₂'.finite_left
  have _ : Finite E := hC₂'.finite_right
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨σ, hσ⟩ := restrictRingEquivToSubfield (F := F) (E := E) τ
  let Φ : (Fin n → E) → (Fin n → E) := fun w i ↦ (c i : E) * τ (w (π i))
  have hΦ_inj : Function.Injective Φ := by
    intro w₁ w₂ h
    ext r
    have hr := congrFun h (π.symm r)
    simp only [Φ, Equiv.apply_symm_apply] at hr
    exact τ.injective (mul_left_cancel₀ (Units.ne_zero _) hr)
  let π' : Equiv.Perm (Fin (n + 1)) := permInsertLast j π
  let c' : Fin (n + 1) → Eˣ := j.insertNth (1 : Eˣ) c
  let Φ' : (Fin (n + 1) → E) →ₛₗ[σ.toRingHom] (Fin (n + 1) → E) :=
    { toFun := fun w r ↦ (c' r : E) * τ (w (π' r))
      map_add' := fun u v ↦ by ext r; simp [map_add, mul_add]
      map_smul' := fun a w ↦ by
        ext r
        simp only [Pi.smul_apply, Algebra.smul_def, map_mul, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, hσ]
        ring }
  let Φ'inv : (Fin (n + 1) → E) → (Fin (n + 1) → E) :=
    fun u s ↦ τ.symm ((c' (π'.symm s) : E)⁻¹ * u (π'.symm s))
  have hΦ'_left : Function.LeftInverse Φ'inv Φ' := by
    intro w; ext s
    dsimp only [Φ'inv, Φ', LinearMap.coe_mk, AddHom.coe_mk]
    rw [inv_mul_cancel_left₀ (Units.ne_zero _), τ.symm_apply_apply, π'.apply_symm_apply]
  have hΦ'_right : Function.RightInverse Φ'inv Φ' := by
    intro u; ext r
    dsimp only [Φ'inv, Φ', LinearMap.coe_mk, AddHom.coe_mk]
    rw [π'.symm_apply_apply, τ.apply_symm_apply, mul_inv_cancel_left₀ (Units.ne_zero _)]
  let eΦ' : (Fin (n + 1) → E) ≃ (Fin (n + 1) → E) := ⟨Φ', Φ'inv, hΦ'_left, hΦ'_right⟩
  let C₁' : Submodule F (Fin (n + 1) → E) := C₂'.comap Φ'
  have _ : Finite C₁' := Module.finite_of_finite F
  have _ : Finite C₂' := Module.finite_of_finite F
  have hequiv_C' : C₁' ≃ C₂' :=
    { toFun := fun w ↦ ⟨Φ' w.1, w.2⟩
      invFun := fun u ↦ ⟨eΦ'.symm u.1, by
        change eΦ' (eΦ'.symm u.1) ∈ C₂'
        rw [eΦ'.apply_symm_apply]
        exact u.2⟩
      left_inv := fun w ↦ Subtype.ext (eΦ'.left_inv w.1)
      right_inv := fun u ↦ Subtype.ext (eΦ'.right_inv u.1) }
  have hdimC₁' : Module.finrank F C₁' = k * Module.finrank F E := by
    have hcard : Nat.card C₁' = Nat.card C₂' := Nat.card_congr hequiv_C'
    rw [Module.natCard_eq_pow_finrank (K := F) (V := C₁'),
      Module.natCard_eq_pow_finrank (K := F) (V := C₂')] at hcard
    exact (Nat.pow_right_injective Finite.one_lt_card hcard).trans hC₂'.finrank_eq
  have hsemC' : AreSemilinearlyEquiv (C₁' : Set (Fin (n + 1) → E))
      (C₂' : Set (Fin (n + 1) → E)) := by
    rw [areSemilinearlyEquiv_iff]
    refine ⟨π', c', τ, ?_⟩
    ext u
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨w, hwC₁', rfl⟩
      exact hwC₁'
    · intro huC₂'
      refine ⟨eΦ'.symm u, ?_, eΦ'.apply_symm_apply u⟩
      change eΦ' (eΦ'.symm u) ∈ C₂'
      rw [eΦ'.apply_symm_apply]
      exact huC₂'
  have hdistC₁' : Set.hammingMinDist (C₁' : Set (Fin (n + 1) → E)) = d + 1 :=
    hsemC'.areCodesEquivalent.hammingMinDist_eq.trans hC₂'.hammingMinDist_eq
  have hC₁' : IsAdditiveCode F E (n + 1) k (d + 1) C₁' := by
    rw [isAdditiveCode_iff]
    exact ⟨hC₂'.finite_left, hC₂'.finite_right, hC₂'.one_le_k, hC₂'.k_le_n, hdimC₁', hdistC₁'⟩
  have hpunc_map : ∀ w : Fin (n + 1) → E,
      (fun i : Fin n ↦ Φ' w (j.succAbove i)) = Φ (fun r : Fin n ↦ w r.castSucc) := by
    intro w
    ext i
    have hpi : π' (j.succAbove i) = (π i).castSucc := by
      simp [π', permInsertLast, Fin.insertNth_apply_succAbove]
    have hci : c' (j.succAbove i) = c i := by simp [c']
    dsimp only [Φ', Φ, LinearMap.coe_mk, AddHom.coe_mk]; rw [hpi, hci]
  have hpunc : punctureLast (C₁' : Set (Fin (n + 1) → E)) = (C₁ : Set (Fin n → E)) := by
    ext y
    rw [mem_punctureLast_iff]
    constructor
    · rintro ⟨w, hwC₁', hy⟩
      have hy_eq : (fun r : Fin n ↦ w r.castSucc) = y := funext hy
      have hmem : Φ y ∈ (C₂ : Set (Fin n → E)) := by
        rw [← hy_eq, ← hpunc_map w, ← hj, mem_punctureAtCoord_iff]
        exact ⟨Φ' w, hwC₁', fun _ ↦ rfl⟩
      rw [← hmap] at hmem
      obtain ⟨y₀, hy₀C₁, hy₀⟩ := hmem
      rwa [← hΦ_inj hy₀]
    · intro hyC₁
      have hΦy : Φ y ∈ (C₂ : Set (Fin n → E)) := by
        rw [← hmap]
        exact ⟨y, hyC₁, rfl⟩
      rw [← hj, mem_punctureAtCoord_iff] at hΦy
      obtain ⟨u, huC₂', hu⟩ := hΦy
      let w := eΦ'.symm u
      have hwC₁' : w ∈ C₁' := by
        change eΦ' (eΦ'.symm u) ∈ C₂'
        rw [eΦ'.apply_symm_apply]
        exact huC₂'
      refine ⟨w, hwC₁', fun i ↦ ?_⟩
      have hEq : Φ (fun r : Fin n ↦ w r.castSucc) = Φ y := by
        rw [← hpunc_map w]
        ext s
        have happly : Φ' w = u := eΦ'.apply_symm_apply u
        rw [happly]
        exact hu s
      have heq' : (fun r : Fin n ↦ w r.castSucc) = y := hΦ_inj hEq
      exact congrFun heq' i
  rw [punctureLast_def] at hpunc
  exact ⟨C₁', hC₁', isExtensionOf_iff.mpr ⟨Fin.last n, hpunc⟩⟩

/-- Pulling back an $E$-linear extension through a semilinear equivalence yields an $F$-additive
extension (`rem:properlyadd`). -/
theorem AreSemilinearlyEquiv.isAdditivelyExtendable_of_linear {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    {L : Submodule E (Fin n → E)}
    (heq : AreSemilinearlyEquiv (C : Set (Fin n → E)) (L : Set (Fin n → E)))
    (hext : IsAdditivelyExtendable E E n k d L) :
    IsAdditivelyExtendable F E n k d C :=
  heq.isAdditivelyExtendable (C₂ := L.restrictScalars F) hext.restrictScalars

/-- Criterion for a $2$-dimensional extendable additive code to be properly additive
(`rem:properlyadd`): if an extendable additive $(n, 2, d)_{q^m/q}$-code `C` admits no additive
extension, then `C` is not semilinearly equivalent to any $E$-linear code. -/
theorem not_semilinearlyEquiv_linear_of_extendable_k_two {F E : Type*} [Field F] [Field E]
    [Fintype E] [Algebra F E] [DecidableEq E] {n d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n 2 d C)
    (hex : IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)))
    (hno : ¬ IsAdditivelyExtendable F E n 2 d C) :
    ∀ L : Submodule E (Fin n → E),
      ¬ AreSemilinearlyEquiv (C : Set (Fin n → E)) (L : Set (Fin n → E)) := by
  intro L heq
  have hL : IsAdditiveCode E E n 2 d L := heq.isAdditiveCode_of_linear hC
  have hL_ext : IsExtendable (Fintype.card E) n 2 d (L : Set (Fin n → E)) :=
    (heq.areCodesEquivalent.isExtendable_iff).mp hex
  have hL_lin_ext : IsAdditivelyExtendable E E n 2 d L :=
    (isLinearCode_k_two_extendable_iff_linearly_extendable hL).mp hL_ext
  exact hno (heq.isAdditivelyExtendable_of_linear hL_lin_ext)

end SemilinearAndLinear

end Papers.arxiv_2607_22297
