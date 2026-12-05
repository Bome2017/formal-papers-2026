module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhuang, "An upper bound for an
   exceptional automorphism group", arXiv:2609.03050, https://arxiv.org/abs/2609.03050. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03050.RationalSubfield

import Mathlib.FieldTheory.Cardinality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Induced Action on the $u$-Line and Upper Bound $|\mathrm{Aut}_k(K)| \le 4(q + 1)$

This module formalizes Section 4 of Zhuang's paper:
- `algEquiv_preserves_adjoin_uElem`: every $\sigma \in \mathrm{Aut}_k(K)$ preserves $k(u)$.
- `toRatFuncAutHom` and `ker_toRatFuncAutHom_eq_biquadraticSubgroup`: restriction to
  $k(u) \simeq k(X)$ induces a group homomorphism
  $\mathrm{Aut}_k(K) \to \mathrm{Aut}_k(k(X))$ with kernel $V$.
- `conj_tauAut_eq_self`: every $\sigma \in \mathrm{Aut}_k(K)$ centralizes $\tau$.
- `toRatFuncAutHom_preserves_zero_infty` and `toRatFuncAutHom_preserves_branchRoots`: the
  induced action on the $u$-line preserves $\{0, \infty\}$ and the branch locus
  $R = \{a \in k : a^{2n} = 4\}$.
- `finite_and_card_algEquiv_le_four_mul_q_add_one`: $|\mathrm{Aut}_k(K)| \le 16n = 4(q + 1)$.

## Source correspondence

- Section 4, paragraph 1 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:193-197`):
  `algEquiv_preserves_adjoin_uElem`, `toRatFuncAutHom`,
  `ker_toRatFuncAutHom_eq_biquadraticSubgroup`.
- Section 4, paragraphs 2–4 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:199-212`):
  `conj_tauAut_eq_self`, `toRatFuncAutHom_preserves_zero_infty`,
  `toRatFuncAutHom_preserves_branchRoots`, `finite_and_card_algEquiv_le_four_mul_q_add_one`.
-/

public section

open Polynomial
open scoped IntermediateField Pointwise

namespace Papers.arxiv_2609_03050

open TauCeti

section UpperBound

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
variable {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
variable {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
variable (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n))

include hn_even hn6 hgen hy in
/-- Canonical `k`-algebra isomorphism `RatFunc k ≃ₐ[k] k⟮uElem k y⟯` sending `RatFunc.X` to `u`. -/
noncomputable def adjoinUElemEquivRatFunc : RatFunc k ≃ₐ[k] k⟮uElem k y⟯ :=
  RatFunc.algEquivOfTranscendental (uElem k y) (transcendental_uElem hn_even hn6 hgen hy)

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
@[simp]
theorem adjoinUElemEquivRatFunc_X_coe :
    ((adjoinUElemEquivRatFunc hn_even hn6 hgen hy RatFunc.X : k⟮uElem k y⟯) : K) = uElem k y := by
  simp [adjoinUElemEquivRatFunc]

include hn_even hn6 hgen hy in
/-- Helper: every `σ : K ≃ₐ[k] K` maps `k⟮u⟯` into itself. -/
private theorem algEquiv_maps_adjoin_uElem_subset (hchar : ((2 * n : ℕ) : k) ≠ 0)
    (σ : K ≃ₐ[k] K) :
    ∀ w ∈ (k⟮uElem k y⟯ : IntermediateField k K), σ w ∈ (k⟮uElem k y⟯ : IntermediateField k K) := by
  let B : IntermediateField k K := k⟮uElem k y⟯
  let B' : IntermediateField k K := k⟮σ (uElem k y)⟯
  have hmem1 : ∀ w ∈ B, σ w ∈ B' := by
    let M : IntermediateField k K :=
      { carrier := {w : K | σ w ∈ B'}
        mul_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul]
          exact B'.mul_mem ha hb
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact B'.one_mem
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_add]
          exact B'.add_mem ha hb
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact B'.zero_mem
        algebraMap_mem' := fun c ↦ by
          simp only [Set.mem_ofPred_eq, σ.commutes]
          exact B'.algebraMap_mem c
        inv_mem' := fun _ ha ↦ by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [map_inv₀]
          exact B'.inv_mem ha }
    have hle : B ≤ M :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.mem_adjoin_simple_self k (σ (uElem k y)))
    exact fun w hw ↦ hle hw
  have hmem2 : ∀ z ∈ B', σ.symm z ∈ B := by
    let M : IntermediateField k K :=
      { carrier := {z : K | σ.symm z ∈ B}
        mul_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul]
          exact B.mul_mem ha hb
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact B.one_mem
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_add]
          exact B.add_mem ha hb
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact B.zero_mem
        algebraMap_mem' := fun c ↦ by
          simp only [Set.mem_ofPred_eq, σ.symm.commutes]
          exact B.algebraMap_mem c
        inv_mem' := fun _ ha ↦ by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [map_inv₀]
          exact B.inv_mem ha }
    have hle : B' ≤ M := by
      refine IntermediateField.adjoin_simple_le_iff.mpr ?_
      simp only [M, IntermediateField.mem_mk, Subsemiring.mem_mk,
        Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, AlgEquiv.symm_apply_apply]
      exact IntermediateField.mem_adjoin_simple_self k (uElem k y)
    exact fun z hz ↦ hle hz
  let e : B ≃ₐ[k] B' :=
    { toFun := fun z ↦ ⟨σ z.1, hmem1 z.1 z.2⟩
      invFun := fun z ↦ ⟨σ.symm z.1, hmem2 z.1 z.2⟩
      left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply z.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul σ a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add σ a.1 b.1)
      commutes' := fun c ↦ Subtype.ext (σ.commutes c) }
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext fun z ↦ Subtype.ext (σ.symm_apply_apply z.1),
     RingHom.ext fun z ↦ Subtype.ext (σ.apply_symm_apply z.1)⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext fun z ↦ Subtype.ext (σ.apply_symm_apply z.1),
     RingHom.ext fun z ↦ Subtype.ext (σ.symm_apply_apply z.1)⟩
  let sl : K ≃ₛₗ[e.toRingHom] K :=
    { toFun := σ
      invFun := σ.symm
      left_inv := σ.symm_apply_apply
      right_inv := σ.apply_symm_apply
      map_add' := map_add σ
      map_smul' := fun r w ↦ map_mul σ r.1 w }
  have hdimB : Module.finrank B K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have hdimB' : Module.finrank B' K = 4 := (sl.finrank_eqₛₗ).symm.trans hdimB
  have hB'_eq : B' = B := adjoin_eq_adjoin_uElem hn_even hn6 hgen hy hchar hdimB'
  intro w hw
  change σ w ∈ B
  rw [← hB'_eq]
  exact hmem1 w hw

include hn_even hn6 hgen hy in
/-- **Section 4 (invariance of `k(u)`)**: every `σ ∈ Aut_k(K)` preserves `k(u)` setwise. -/
theorem algEquiv_preserves_adjoin_uElem (hchar : ((2 * n : ℕ) : k) ≠ 0) (σ : K ≃ₐ[k] K)
    (w : K) :
    w ∈ (k⟮uElem k y⟯ : IntermediateField k K) ↔ σ w ∈ (k⟮uElem k y⟯ : IntermediateField k K) := by
  refine ⟨algEquiv_maps_adjoin_uElem_subset hn_even hn6 hgen hy hchar σ w, fun hσw ↦ ?_⟩
  have h := algEquiv_maps_adjoin_uElem_subset hn_even hn6 hgen hy hchar σ.symm (σ w) hσw
  rwa [AlgEquiv.symm_apply_apply] at h

include hn_even hn6 hgen hy in
/-- Restriction homomorphism `(K ≃ₐ[k] K) →* (k⟮u⟯ ≃ₐ[k] k⟮u⟯)`. -/
noncomputable def restrictToAdjoinUElemHom (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    (K ≃ₐ[k] K) →* (k⟮uElem k y⟯ ≃ₐ[k] k⟮uElem k y⟯) where
  toFun σ :=
    { toFun := fun z ↦ ⟨σ z.1,
        (algEquiv_preserves_adjoin_uElem hn_even hn6 hgen hy hchar σ z.1).mp z.2⟩
      invFun := fun z ↦ ⟨σ.symm z.1,
        (algEquiv_preserves_adjoin_uElem hn_even hn6 hgen hy hchar σ.symm z.1).mp z.2⟩
      left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply z.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul σ a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add σ a.1 b.1)
      commutes' := fun c ↦ Subtype.ext (σ.commutes c) }
  map_one' := by
    ext z
    rfl
  map_mul' σ₁ σ₂ := by
    ext z
    rfl

include hn_even hn6 hgen hy in
/-- **Section 4 (restriction to the $u$-line)**: group homomorphism
`Aut_k(K) →* Aut_k(RatFunc k)` induced by restriction to `k(u) ≃ RatFunc k`. -/
noncomputable def toRatFuncAutHom (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    (K ≃ₐ[k] K) →* (RatFunc k ≃ₐ[k] RatFunc k) :=
  (adjoinUElemEquivRatFunc hn_even hn6 hgen hy).autCongr.symm.toMonoidHom.comp
    (restrictToAdjoinUElemHom hn_even hn6 hgen hy hchar)

include hn_even hn6 hgen hy in
/-- **Section 4 (exactness of `1 → V → A → Γ → 1`)**: the kernel of `toRatFuncAutHom` is
`V = biquadraticSubgroup`. -/
theorem ker_toRatFuncAutHom_eq_biquadraticSubgroup (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    (toRatFuncAutHom hn_even hn6 hgen hy hchar).ker = biquadraticSubgroup hn_even hn6 hgen hy := by
  let e := adjoinUElemEquivRatFunc hn_even hn6 hgen hy
  obtain ⟨_, hV_eq, _⟩ := isGalois_adjoin_uElem hn_even hn6 hgen hy hchar
  rw [hV_eq]
  ext σ
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hker w hw
    have hconj : e.autCongr.symm (restrictToAdjoinUElemHom hn_even hn6 hgen hy hchar σ) = 1 := hker
    have hres : restrictToAdjoinUElemHom hn_even hn6 hgen hy hchar σ = 1 :=
      e.autCongr.symm.injective (hconj.trans (map_one e.autCongr.symm).symm)
    exact congrArg Subtype.val (DFunLike.congr_fun hres ⟨w, hw⟩)
  · intro hfix
    have hres : restrictToAdjoinUElemHom hn_even hn6 hgen hy hchar σ = 1 := by
      ext ⟨w, hw⟩
      exact hfix w hw
    change e.autCongr.symm (restrictToAdjoinUElemHom hn_even hn6 hgen hy hchar σ) = 1
    rw [hres, map_one]

include hn_even hn6 hgen hy in
/-- **Section 4 (centrality of $\tau$)**: every $\sigma \in \mathrm{Aut}_k(K)$ satisfies
$\sigma \tau \sigma^{-1} = \tau$. -/
theorem conj_tauAut_eq_self (hchar : ((2 * n : ℕ) : k) ≠ 0) (σ : K ≃ₐ[k] K) :
    σ * tauAut hn_even hn6 hgen hy * σ⁻¹ = tauAut hn_even hn6 hgen hy := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  obtain ⟨α, hα⟩ := exists_pow_eq (by norm_num [h2] : ((2 : ℕ) : k) ≠ 0) (-1 : k)
  let τ := tauAut hn_even hn6 hgen hy
  let ρ := rhoAut hn_even hn6 hgen hy
  let V := biquadraticSubgroup hn_even hn6 hgen hy
  have hV_norm : V.Normal := by
    change (biquadraticSubgroup hn_even hn6 hgen hy).Normal
    rw [← ker_toRatFuncAutHom_eq_biquadraticSubgroup hn_even hn6 hgen hy hchar]
    infer_instance
  have hconj_mem : σ * τ * σ⁻¹ ∈ V :=
    hV_norm.conj_mem τ (tauAut_mem_biquadraticSubgroup hn_even hn6 hgen hy) σ
  have hmem : σ * τ * σ⁻¹ ∈ ({1, τ, ρ, τ * ρ} : Set (K ≃ₐ[k] K)) := by
    rw [← biquadraticSubgroup_carrier_eq]
    exact hconj_mem
  have hcard_conj :
      {P : Place k K | (σ * τ * σ⁻¹).restrictScalars k • P = P}.ncard = 4 := by
    let eP : Place k K ≃ Place k K := MulAction.toPerm (σ⁻¹.restrictScalars k)
    have himg : eP '' {P : Place k K | (σ * τ * σ⁻¹).restrictScalars k • P = P} =
        {P : Place k K | τ.restrictScalars k • P = P} := by
      ext P
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨Q, hQ, rfl⟩
        have hstep1 : (σ * τ * σ⁻¹).restrictScalars k • Q =
            σ.restrictScalars k • (τ.restrictScalars k • (σ⁻¹.restrictScalars k • Q)) := by
          rw [← mul_smul, ← mul_smul]
          have hgrp : (σ * τ * σ⁻¹).restrictScalars k =
              σ.restrictScalars k * (τ.restrictScalars k * σ⁻¹.restrictScalars k) := by
            ext x; simp
          exact congrArg (· • Q) hgrp
        rw [hstep1] at hQ
        have hstep2 : σ⁻¹.restrictScalars k •
            (σ.restrictScalars k • (τ.restrictScalars k • (σ⁻¹.restrictScalars k • Q))) =
            σ⁻¹.restrictScalars k • Q := congrArg (σ⁻¹.restrictScalars k • ·) hQ
        have hcancel : σ⁻¹.restrictScalars k •
            (σ.restrictScalars k • (τ.restrictScalars k • (σ⁻¹.restrictScalars k • Q))) =
            τ.restrictScalars k • (σ⁻¹.restrictScalars k • Q) := by
          rw [← mul_smul]
          have h1 : σ⁻¹.restrictScalars k * σ.restrictScalars k = 1 := by
            ext x
            simp
          rw [h1, one_smul]
        rwa [hcancel] at hstep2
      · intro hP
        refine ⟨σ.restrictScalars k • P, ?_, ?_⟩
        · have hcancel : σ⁻¹.restrictScalars k • (σ.restrictScalars k • P) = P := by
            rw [← mul_smul]
            have h1 : σ⁻¹.restrictScalars k * σ.restrictScalars k = 1 := by
              ext x
              simp
            rw [h1, one_smul]
          have hstep1 : (σ * τ * σ⁻¹).restrictScalars k • (σ.restrictScalars k • P) =
              σ.restrictScalars k • (τ.restrictScalars k •
                (σ⁻¹.restrictScalars k • (σ.restrictScalars k • P))) := by
            rw [← mul_smul (σ.restrictScalars k),
              ← mul_smul (σ.restrictScalars k * τ.restrictScalars k)]
            have hgrp : (σ * τ * σ⁻¹).restrictScalars k =
                σ.restrictScalars k * τ.restrictScalars k * σ⁻¹.restrictScalars k := by
              ext x; simp
            exact congrArg (· • (σ.restrictScalars k • P)) hgrp
          rw [hstep1, hcancel, hP]
        · change σ⁻¹.restrictScalars k • (σ.restrictScalars k • P) = P
          rw [← mul_smul]
          have h1 : σ⁻¹.restrictScalars k * σ.restrictScalars k = 1 := by
            ext x
            simp
          rw [h1, one_smul]
    have hcard_eq :
        {P : Place k K | (σ * τ * σ⁻¹).restrictScalars k • P = P}.ncard =
          {P : Place k K | τ.restrictScalars k • P = P}.ncard := by
      rw [← himg, Set.ncard_image_of_injective _ eP.injective]
    rw [hcard_eq, ncard_fixedPlaces_tau hn_even hn6 hgen hy hchar h2 hα]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | hτ | hρ | hτρ
  · exfalso
    have hτ1 : τ = 1 := by
      calc
        τ = σ⁻¹ * (σ * τ * σ⁻¹) * σ := by group
        _ = σ⁻¹ * 1 * σ := by rw [h1]
        _ = 1 := by group
    exact tauAut_ne_one hn_even hn6 hgen hy h2 hτ1
  · exact hτ
  · exfalso
    rw [hρ, ncard_fixedPlaces_rho hn_even hn6 hgen hy hchar h2] at hcard_conj
    omega
  · exfalso
    rw [hτρ, ncard_fixedPlaces_tau_mul_rho hn_even hn6 hgen hy hchar h2] at hcard_conj
    omega

include hn_even hn6 hgen hy in
/-- Transport of a place `P : Place k K` to the `u`-line `Place k (RatFunc k)`. -/
noncomputable def uLinePlace (hchar : ((2 * n : ℕ) : k) ≠ 0) (P : Place k K) :
    Place k (RatFunc k) :=
  have : FiniteDimensional k⟮uElem k y⟯ K :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_adjoin_uElem hn_even hn6 hgen hy hchar]; omega)
  (P.restrict k k⟮uElem k y⟯).map (adjoinUElemEquivRatFunc hn_even hn6 hgen hy).symm

include hn_even hn6 hgen hy in
/-- Equivariance of `uLinePlace` under `toRatFuncAutHom`. -/
theorem uLinePlace_smul (hchar : ((2 * n : ℕ) : k) ≠ 0) (σ : K ≃ₐ[k] K) (P : Place k K) :
    uLinePlace hn_even hn6 hgen hy hchar (σ.restrictScalars k • P) =
      toRatFuncAutHom hn_even hn6 hgen hy hchar σ • uLinePlace hn_even hn6 hgen hy hchar P := by
  let e := adjoinUElemEquivRatFunc hn_even hn6 hgen hy
  let ψ := restrictToAdjoinUElemHom hn_even hn6 hgen hy hchar σ
  let γ := toRatFuncAutHom hn_even hn6 hgen hy hchar σ
  have hdimB : Module.finrank k⟮uElem k y⟯ K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have : FiniteDimensional k⟮uElem k y⟯ K := FiniteDimensional.of_finrank_pos (by omega)
  let Q₁ := uLinePlace hn_even hn6 hgen hy hchar (σ.restrictScalars k • P)
  let Q₂ := γ • uLinePlace hn_even hn6 hgen hy hchar P
  have heq_val : ∀ z : k⟮uElem k y⟯,
      (Q₁.valuation (e.symm z)) ^
        Place.ramificationIdx k⟮uElem k y⟯ (σ.restrictScalars k • P) =
      (Q₂.valuation (e.symm z)) ^
        Place.ramificationIdx k⟮uElem k y⟯ P := by
    intro z
    have hq1 : Q₁.valuation (e.symm z) =
        ((σ.restrictScalars k • P).restrict k k⟮uElem k y⟯).valuation z := by
      dsimp only [Q₁, uLinePlace]
      rw [Place.valuation_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
    have hq2 : Q₂.valuation (e.symm z) =
        (P.restrict k k⟮uElem k y⟯).valuation (ψ.symm z) := by
      have hγ_inv : γ.symm (e.symm z) = e.symm (ψ.symm z) := by
        apply γ.injective
        rw [AlgEquiv.apply_symm_apply]
        change e.symm z = e.symm (ψ (e (e.symm (ψ.symm z))))
        simp
      dsimp only [Q₂, uLinePlace]
      rw [Place.valuation_smul, hγ_inv, Place.valuation_map, AlgEquiv.symm_symm,
        AlgEquiv.apply_symm_apply]
    rw [hq1, hq2,
      ← Place.valuation_algebraMap_restrict k k⟮uElem k y⟯ (σ.restrictScalars k • P) z,
      ← Place.valuation_algebraMap_restrict k k⟮uElem k y⟯ P (ψ.symm z),
      Place.valuation_smul]
    congr 1
  refine Place.valuation_isEquiv_iff.mp fun f g ↦ ?_
  have hf1 := heq_val (e f)
  have hg1 := heq_val (e g)
  rw [e.symm_apply_apply] at hf1 hg1
  have hram1 : Place.ramificationIdx k⟮uElem k y⟯ (σ.restrictScalars k • P) ≠ 0 :=
    (Place.ramificationIdx_pos k⟮uElem k y⟯ (σ.restrictScalars k • P)).ne'
  have hram2 : Place.ramificationIdx k⟮uElem k y⟯ P ≠ 0 :=
    (Place.ramificationIdx_pos k⟮uElem k y⟯ P).ne'
  change Q₁.valuation f ≤ Q₁.valuation g ↔ Q₂.valuation f ≤ Q₂.valuation g
  rw [← pow_le_pow_iff_left₀ zero_le zero_le hram1,
    hf1, hg1,
    pow_le_pow_iff_left₀ zero_le zero_le hram2]

include hn_even hn6 hgen hy in
/-- Helper: `uLinePlace P` equals `Place.infty k` iff `P.ord u < 0`, and equals
`Place.adicOfIrreducible irreducible_X` iff `0 < P.ord u`. -/
private theorem uLinePlace_eq_infty_of_ord_uElem_neg (hchar : ((2 * n : ℕ) : k) ≠ 0)
    {P : Place k K} (hord : P.ord (uElem k y) < 0) :
    uLinePlace hn_even hn6 hgen hy hchar P = Place.infty k := by
  let e := adjoinUElemEquivRatFunc hn_even hn6 hgen hy
  have hdimB : Module.finrank k⟮uElem k y⟯ K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have : FiniteDimensional k⟮uElem k y⟯ K := FiniteDimensional.of_finrank_pos (by omega)
  have hord_X : (uLinePlace hn_even hn6 hgen hy hchar P).ord RatFunc.X < 0 := by
    have h1 : (uLinePlace hn_even hn6 hgen hy hchar P).ord RatFunc.X =
        (P.restrict k k⟮uElem k y⟯).ord (e RatFunc.X) := by
      rw [uLinePlace, Place.ord_map, AlgEquiv.symm_symm]
    have h2 : P.ord ((e RatFunc.X : k⟮uElem k y⟯) : K) =
        (Place.ramificationIdx k⟮uElem k y⟯ P : ℤ) *
          (P.restrict k k⟮uElem k y⟯).ord (e RatFunc.X) :=
      Place.ord_algebraMap_restrict k k⟮uElem k y⟯ P (e RatFunc.X)
    rw [adjoinUElemEquivRatFunc_X_coe] at h2
    have hram : (0 : ℤ) < Place.ramificationIdx k⟮uElem k y⟯ P :=
      Nat.cast_pos.mpr (Place.ramificationIdx_pos k⟮uElem k y⟯ P)
    nlinarith
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible
    (uLinePlace hn_even hn6 hgen hy hchar P) with hinf | ⟨q, hq, hqeq⟩
  · exact hinf
  · exfalso
    by_cases hassoc : Associated q Polynomial.X
    · have hXeq : uLinePlace hn_even hn6 hgen hy hchar P =
          Place.adicOfIrreducible (irreducible_X (R := k)) :=
        hqeq.trans ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
          (irreducible_X (R := k))).mpr hassoc)
      rw [hXeq, Place.ord_adicOfIrreducible_X_self] at hord_X
      omega
    · rw [hqeq, Place.ord_adicOfIrreducible_X_of_not_associated hq hassoc] at hord_X
      omega

include hn_even hn6 hgen hy in
private theorem uLinePlace_eq_adicZero_of_ord_uElem_pos (hchar : ((2 * n : ℕ) : k) ≠ 0)
    {P : Place k K} (hord : 0 < P.ord (uElem k y)) :
    uLinePlace hn_even hn6 hgen hy hchar P = Place.adicOfIrreducible (irreducible_X (R := k)) := by
  let e := adjoinUElemEquivRatFunc hn_even hn6 hgen hy
  have hdimB : Module.finrank k⟮uElem k y⟯ K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have : FiniteDimensional k⟮uElem k y⟯ K := FiniteDimensional.of_finrank_pos (by omega)
  have hord_X : 0 < (uLinePlace hn_even hn6 hgen hy hchar P).ord RatFunc.X := by
    have h1 : (uLinePlace hn_even hn6 hgen hy hchar P).ord RatFunc.X =
        (P.restrict k k⟮uElem k y⟯).ord (e RatFunc.X) := by
      rw [uLinePlace, Place.ord_map, AlgEquiv.symm_symm]
    have h2 : P.ord ((e RatFunc.X : k⟮uElem k y⟯) : K) =
        (Place.ramificationIdx k⟮uElem k y⟯ P : ℤ) *
          (P.restrict k k⟮uElem k y⟯).ord (e RatFunc.X) :=
      Place.ord_algebraMap_restrict k k⟮uElem k y⟯ P (e RatFunc.X)
    rw [adjoinUElemEquivRatFunc_X_coe] at h2
    have hram : (0 : ℤ) < Place.ramificationIdx k⟮uElem k y⟯ P :=
      Nat.cast_pos.mpr (Place.ramificationIdx_pos k⟮uElem k y⟯ P)
    nlinarith
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible
    (uLinePlace hn_even hn6 hgen hy hchar P) with hinf | ⟨q, hq, hqeq⟩
  · exfalso
    rw [hinf, Place.ord_infty, RatFunc.intDegree_X] at hord_X
    omega
  · by_cases hassoc : Associated q Polynomial.X
    · exact hqeq.trans ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
        (irreducible_X (R := k))).mpr hassoc)
    · exfalso
      rw [hqeq, Place.ord_adicOfIrreducible_X_of_not_associated hq hassoc] at hord_X
      omega

include hn_even hn6 hgen hy in
/-- **Section 4 (invariance of `{0, ∞}` on the $u$-line)**: the induced action of any
$\sigma \in \mathrm{Aut}_k(K)$ preserves
`{Place.infty k, Place.adicOfIrreducible irreducible_X}`. -/
theorem toRatFuncAutHom_preserves_zero_infty (hchar : ((2 * n : ℕ) : k) ≠ 0) (σ : K ≃ₐ[k] K) :
    ∀ Q ∈ ({Place.infty k,
        Place.adicOfIrreducible (irreducible_X (R := k))} : Set (Place k (RatFunc k))),
      toRatFuncAutHom hn_even hn6 hgen hy hchar σ • Q ∈
        ({Place.infty k,
          Place.adicOfIrreducible (irreducible_X (R := k))} : Set (Place k (RatFunc k))) := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  obtain ⟨α, hα⟩ := exists_pow_eq (by norm_num [h2] : ((2 : ℕ) : k) ≠ 0) (-1 : k)
  let τ := tauAut hn_even hn6 hgen hy
  let P₀ := placeZero hn_even hn6 hgen hy
  let Pinf := placeInfty hn_even hn6 hgen hy
  let Pα := placeAlpha hn_even hn6 hgen hy h2 hα
  let Pmα := placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)
  have hu_P₀ : uLinePlace hn_even hn6 hgen hy hchar P₀ = Place.infty k :=
    uLinePlace_eq_infty_of_ord_uElem_neg hn_even hn6 hgen hy hchar
      (by rw [ord_uElem_placeZero]; omega)
  have hu_Pα : uLinePlace hn_even hn6 hgen hy hchar Pα =
      Place.adicOfIrreducible (irreducible_X (R := k)) :=
    uLinePlace_eq_adicZero_of_ord_uElem_pos hn_even hn6 hgen hy hchar
      (by rw [ord_uElem_placeAlpha]; omega)
  have hFix_img : ∀ P : Place k K, τ.restrictScalars k • P = P →
      uLinePlace hn_even hn6 hgen hy hchar P ∈ ({Place.infty k,
        Place.adicOfIrreducible (irreducible_X (R := k))} : Set (Place k (RatFunc k))) := by
    intro P hP
    have hmem : P ∈ ({P₀, Pinf, Pα, Pmα} : Set (Place k K)) := by
      rw [← fixedPlaces_tau hn_even hn6 hgen hy hchar h2 hα]
      exact hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl
    · left; exact hu_P₀
    · left; exact uLinePlace_eq_infty_of_ord_uElem_neg hn_even hn6 hgen hy hchar
        (by rw [ord_uElem_placeInfty]; omega)
    · right; exact hu_Pα
    · right; exact uLinePlace_eq_adicZero_of_ord_uElem_pos hn_even hn6 hgen hy hchar
        (by rw [ord_uElem_placeAlpha]; omega)
  have hconj := conj_tauAut_eq_self hn_even hn6 hgen hy hchar σ
  have hσ_fix (P : Place k K) (hP : τ.restrictScalars k • P = P) :
      τ.restrictScalars k • (σ.restrictScalars k • P) = σ.restrictScalars k • P := by
    have h1 : (σ * τ * σ⁻¹).restrictScalars k • (σ.restrictScalars k • P) =
        σ.restrictScalars k • (τ.restrictScalars k •
          (σ⁻¹.restrictScalars k • (σ.restrictScalars k • P))) := by
      rw [← mul_smul (σ.restrictScalars k),
        ← mul_smul (σ.restrictScalars k * τ.restrictScalars k)]
      have hgrp : (σ * τ * σ⁻¹).restrictScalars k =
          σ.restrictScalars k * τ.restrictScalars k * σ⁻¹.restrictScalars k := by
        ext x; simp
      exact congrArg (· • (σ.restrictScalars k • P)) hgrp
    have hcancel : σ⁻¹.restrictScalars k • (σ.restrictScalars k • P) = P := by
      rw [← mul_smul]
      have h1' : σ⁻¹.restrictScalars k * σ.restrictScalars k = 1 := by ext x; simp
      rw [h1', one_smul]
    rw [hconj] at h1
    rw [h1, hcancel, hP]
  intro Q hQ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
  rcases hQ with rfl | rfl
  · have heq0 : toRatFuncAutHom hn_even hn6 hgen hy hchar σ • Place.infty k =
        uLinePlace hn_even hn6 hgen hy hchar (σ.restrictScalars k • P₀) := by
      rw [← hu_P₀, ← uLinePlace_smul]
    rw [heq0]
    refine hFix_img (σ.restrictScalars k • P₀) (hσ_fix P₀ ?_)
    have hmem0 : P₀ ∈ {Q : Place k K | τ.restrictScalars k • Q = Q} := by
      rw [fixedPlaces_tau hn_even hn6 hgen hy hchar h2 hα]
      simp [P₀]
    exact hmem0
  · have heqα : toRatFuncAutHom hn_even hn6 hgen hy hchar σ •
        Place.adicOfIrreducible (irreducible_X (R := k)) =
        uLinePlace hn_even hn6 hgen hy hchar (σ.restrictScalars k • Pα) := by
      rw [← hu_Pα, ← uLinePlace_smul]
    rw [heqα]
    refine hFix_img (σ.restrictScalars k • Pα) (hσ_fix Pα ?_)
    have hmemα : Pα ∈ {Q : Place k K | τ.restrictScalars k • Q = Q} := by
      rw [fixedPlaces_tau hn_even hn6 hgen hy hchar h2 hα]
      simp [Pα]
    exact hmemα

include hn_even hn6 hgen hy in
/-- Helper: if `P : Place k K` lies above `x = 1` or `x = -1`, then `uLinePlace P = P_r` for some
`r : k` with `r ^ (2 * n) = 4`. -/
private theorem uLinePlace_eq_adicSub_of_restrict_one_or_neg_one
    (hchar : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0) {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) ∨
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k))) :
    ∃ r : k, r ^ (2 * n) = 4 ∧
      uLinePlace hn_even hn6 hgen hy hchar P = Place.adicOfIrreducible (irreducible_X_sub_C r) := by
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have h2K : algebraMap k K 2 ≠ 0 := (_root_.map_ne_zero _).mpr h2
  have hdimB : Module.finrank k⟮uElem k y⟯ K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have : FiniteDimensional k⟮uElem k y⟯ K := FiniteDimensional.of_finrank_pos (by omega)
  have hord_x : P.ord (xElem k K) = 0 := by
    have hval : xElem k K = algebraMap (RatFunc k) K RatFunc.X := xElem_def
    rw [hval, Place.ord_algebraMap_restrict k (RatFunc k)]
    rcases hP with h1 | hm1
    · rw [h1, Place.ord_adicOfIrreducible_X_of_not_associated _ (fun hassoc ↦ by
        have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated
          (Polynomial.monic_X_sub_C (1 : k)) Polynomial.monic_X hassoc)
        simp at this), mul_zero]
    · rw [hm1, Place.ord_adicOfIrreducible_X_of_not_associated _ (fun hassoc ↦ by
        have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated
          (Polynomial.monic_X_sub_C (-1 : k)) Polynomial.monic_X hassoc)
        simp at this), mul_zero]
  have hord_u : P.ord (uElem k y) = 0 := by
    have hpow : P.ord ((uElem k y) ^ n) = 0 := by
      rw [uElem_pow_eq (by omega) hy]
      rcases hP with h1 | hm1
      · have hpos : 0 < P.ord (xElem k K - 1) := by
          have hval : xElem k K - 1 = algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C 1) := by
            simp [xElem_def]
          rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), h1,
            Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
          exact Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
        have hpos2 : 0 < P.ord (xElem k K + (xElem k K)⁻¹ - 2) := by
          have hid : xElem k K + (xElem k K)⁻¹ - 2 = (xElem k K - 1) ^ 2 / xElem k K := by
            field_simp [hx0]
            ring
          rw [hid, P.ord_div (pow_ne_zero 2 (fun h0 ↦ by
            rw [h0, Place.ord_zero] at hpos; omega)) hx0, P.ord_pow, hord_x]
          omega
        have hdecomp : xElem k K + (xElem k K)⁻¹ =
            (xElem k K + (xElem k K)⁻¹ - 2) + algebraMap k K 2 := by
          rw [map_ofNat]
          ring
        rw [hdecomp]
        have ha_ne : xElem k K + (xElem k K)⁻¹ - 2 ≠ 0 := fun h0 ↦ by
          rw [h0, Place.ord_zero] at hpos2
          omega
        have heq := P.ord_add_eq_min_of_ord_ne ha_ne h2K (by
          rw [Place.ord_algebraMap]
          omega)
        rw [Place.ord_algebraMap] at heq
        omega
      · have hpos : 0 < P.ord (xElem k K + 1) := by
          have hval : xElem k K + 1 =
              algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C (-1)) := by
            simp [xElem_def, sub_neg_eq_add]
          rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hm1,
            Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
          exact Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
        have hpos2 : 0 < P.ord (xElem k K + (xElem k K)⁻¹ + 2) := by
          have hid : xElem k K + (xElem k K)⁻¹ + 2 = (xElem k K + 1) ^ 2 / xElem k K := by
            field_simp [hx0]
            ring
          rw [hid, P.ord_div (pow_ne_zero 2 (fun h0 ↦ by
            rw [h0, Place.ord_zero] at hpos; omega)) hx0, P.ord_pow, hord_x]
          omega
        have hdecomp : xElem k K + (xElem k K)⁻¹ =
            (xElem k K + (xElem k K)⁻¹ + 2) + (-algebraMap k K 2) := by
          rw [map_ofNat]
          ring
        rw [hdecomp]
        have ha_ne : xElem k K + (xElem k K)⁻¹ + 2 ≠ 0 := fun h0 ↦ by
          rw [h0, Place.ord_zero] at hpos2
          omega
        have heq := P.ord_add_eq_min_of_ord_ne ha_ne (neg_ne_zero.mpr h2K) (by
          rw [Place.ord_neg, Place.ord_algebraMap]
          omega)
        rw [Place.ord_neg, Place.ord_algebraMap] at heq
        omega
    rw [P.ord_pow] at hpow
    have hn0 : (n : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp hpow).resolve_left hn0
  have hQ_ne_inf : uLinePlace hn_even hn6 hgen hy hchar P ≠ Place.infty k := by
    intro hinf
    let e := adjoinUElemEquivRatFunc hn_even hn6 hgen hy
    have h1 : (uLinePlace hn_even hn6 hgen hy hchar P).ord RatFunc.X =
        (P.restrict k k⟮uElem k y⟯).ord (e RatFunc.X) := by
      rw [uLinePlace, Place.ord_map, AlgEquiv.symm_symm]
    rw [hinf, Place.ord_infty, RatFunc.intDegree_X] at h1
    have h2' : P.ord ((e RatFunc.X : k⟮uElem k y⟯) : K) =
        (Place.ramificationIdx k⟮uElem k y⟯ P : ℤ) *
          (P.restrict k k⟮uElem k y⟯).ord (e RatFunc.X) :=
      Place.ord_algebraMap_restrict k k⟮uElem k y⟯ P (e RatFunc.X)
    rw [adjoinUElemEquivRatFunc_X_coe, hord_u] at h2'
    have hram : (0 : ℤ) < Place.ramificationIdx k⟮uElem k y⟯ P :=
      Nat.cast_pos.mpr (Place.ramificationIdx_pos k⟮uElem k y⟯ P)
    nlinarith
  obtain ⟨o, ho⟩ :=
    (ratFuncPlaceEquiv (k := k)).surjective (uLinePlace hn_even hn6 hgen hy hchar P)
  rcases o with _ | r
  · rw [ratFuncPlaceEquiv_none] at ho
    exact absurd ho.symm hQ_ne_inf
  · rw [ratFuncPlaceEquiv_some] at ho
    refine ⟨r, ?_, ho.symm⟩
    have hpos_ur : 0 < P.ord (uElem k y - algebraMap k K r) := by
      let e := adjoinUElemEquivRatFunc hn_even hn6 hgen hy
      have hsub : uElem k y - algebraMap k K r =
          ((e (RatFunc.X - RatFunc.C r) : k⟮uElem k y⟯) : K) := by
        rw [map_sub]
        change uElem k y - algebraMap k K r = ((e RatFunc.X : k⟮uElem k y⟯) : K) -
          ((e (RatFunc.C r) : k⟮uElem k y⟯) : K)
        rw [adjoinUElemEquivRatFunc_X_coe, ← RatFunc.algebraMap_eq_C, e.commutes]
        rfl
      have hord_restrict : P.ord ((e (RatFunc.X - RatFunc.C r) : k⟮uElem k y⟯) : K) =
          (Place.ramificationIdx k⟮uElem k y⟯ P : ℤ) *
            (P.restrict k k⟮uElem k y⟯).ord (e (RatFunc.X - RatFunc.C r)) :=
        Place.ord_algebraMap_restrict k k⟮uElem k y⟯ P (e (RatFunc.X - RatFunc.C r))
      rw [hsub, hord_restrict]
      have hord_Q :
          (uLinePlace hn_even hn6 hgen hy hchar P).ord (RatFunc.X - RatFunc.C r) = 1 := by
        rw [← ho, Place.ord_adicOfIrreducible_X_sub_C_self]
      have hord_Q' : (P.restrict k k⟮uElem k y⟯).ord (e (RatFunc.X - RatFunc.C r)) = 1 := by
        rw [← hord_Q, uLinePlace, Place.ord_map, AlgEquiv.symm_symm]
      rw [hord_Q', mul_one]
      exact Nat.cast_pos.mpr (Place.ramificationIdx_pos k⟮uElem k y⟯ P)
    have hur_ne : uElem k y - algebraMap k K r ≠ 0 := fun h0 ↦ by
      rw [h0, Place.ord_zero] at hpos_ur
      omega
    have hpos_pow : 0 < P.ord ((uElem k y) ^ (2 * n) - algebraMap k K (r ^ (2 * n))) := by
      have hfact : (uElem k y) ^ (2 * n) - algebraMap k K (r ^ (2 * n)) =
          (uElem k y - algebraMap k K r) *
            ∑ i ∈ Finset.range (2 * n),
              (uElem k y) ^ i * (algebraMap k K r) ^ (2 * n - 1 - i) := by
        rw [map_pow]
        simpa [mul_comm] using (geom_sum₂_mul (uElem k y) (algebraMap k K r) (2 * n)).symm
      have hdiff_ne : (uElem k y) ^ (2 * n) - algebraMap k K (r ^ (2 * n)) ≠ 0 := by
        intro h0
        refine transcendental_uElem hn_even hn6 hgen hy
          ⟨Polynomial.X ^ (2 * n) - Polynomial.C (r ^ (2 * n)), ?_, ?_⟩
        · intro hp
          have hc := congrArg (fun p : Polynomial k ↦ p.coeff (2 * n)) hp
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
            show 2 * n ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero, one_ne_zero] at hc
        · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
          rwa [← map_pow]
      have hsum0 : ∑ i ∈ Finset.range (2 * n),
          (uElem k y) ^ i * (algebraMap k K r) ^ (2 * n - 1 - i) ≠ 0 :=
        right_ne_zero_of_mul (hfact ▸ hdiff_ne)
      rw [hfact, P.ord_mul hur_ne hsum0]
      have hsum_nonneg : 0 ≤ P.ord (∑ i ∈ Finset.range (2 * n),
          (uElem k y) ^ i * (algebraMap k K r) ^ (2 * n - 1 - i)) := by
        rw [← Place.mem_integers_iff_ord_nonneg]
        refine sum_mem fun i _ ↦ ?_
        refine mul_mem (pow_mem ?_ i) (pow_mem ?_ _)
        · exact P.mem_integers_iff_ord_nonneg.mpr (by omega)
        · exact P.mem_integers_iff_ord_nonneg.mpr (by rw [Place.ord_algebraMap])
      omega
    have hpos_diff4 : 0 < P.ord ((uElem k y) ^ (2 * n) - algebraMap k K 4) := by
      have hdecomp : (uElem k y) ^ (2 * n) - algebraMap k K 4 =
          ((uElem k y) ^ n - algebraMap k K 2) * ((uElem k y) ^ n + algebraMap k K 2) := by
        have h4 : algebraMap k K 4 = (algebraMap k K 2) ^ 2 := by
          rw [← map_pow]
          norm_num
        rw [h4, pow_mul']
        ring
      have hpow_n_nonneg : 0 ≤ P.ord ((uElem k y) ^ n) := by
        rw [P.ord_pow, hord_u, mul_zero]
      rcases hP with h1 | hm1
      · have hpos_m2 : 0 < P.ord ((uElem k y) ^ n - algebraMap k K 2) := by
          have hid : (uElem k y) ^ n - algebraMap k K 2 = (xElem k K - 1) ^ 2 / xElem k K := by
            rw [uElem_pow_eq (by omega) hy, map_ofNat]
            field_simp [hx0]
            ring
          have hpos_x1 : 0 < P.ord (xElem k K - 1) := by
            have hval : xElem k K - 1 = algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C 1) := by
              simp [xElem_def]
            rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), h1,
              Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
            exact Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
          rw [hid, P.ord_div (pow_ne_zero 2 (fun h0 ↦ by
            rw [h0, Place.ord_zero] at hpos_x1; omega)) hx0, P.ord_pow, hord_x]
          omega
        have hp2_nonneg : 0 ≤ P.ord ((uElem k y) ^ n + algebraMap k K 2) := by
          rw [← Place.mem_integers_iff_ord_nonneg]
          exact add_mem
            (P.mem_integers_iff_ord_nonneg.mpr hpow_n_nonneg)
            (P.mem_integers_iff_ord_nonneg.mpr (by rw [Place.ord_algebraMap]))
        have hm2_ne : (uElem k y) ^ n - algebraMap k K 2 ≠ 0 := fun h0 ↦ by
          rw [h0, Place.ord_zero] at hpos_m2
          omega
        have hp2_ne : (uElem k y) ^ n + algebraMap k K 2 ≠ 0 := by
          intro h0
          have hsub : ((uElem k y) ^ n + algebraMap k K 2) -
              ((uElem k y) ^ n - algebraMap k K 2) = algebraMap k K 4 := by
            have : (4 : k) = 2 + 2 := by norm_num
            rw [this, map_add]
            ring
          rw [h0, zero_sub] at hsub
          have hord4 : P.ord (-((uElem k y) ^ n - algebraMap k K 2)) = P.ord (algebraMap k K 4) :=
            congrArg P.ord hsub
          rw [Place.ord_neg, Place.ord_algebraMap] at hord4
          omega
        rw [hdecomp, P.ord_mul hm2_ne hp2_ne]
        omega
      · have hpos_p2 : 0 < P.ord ((uElem k y) ^ n + algebraMap k K 2) := by
          have hid : (uElem k y) ^ n + algebraMap k K 2 = (xElem k K + 1) ^ 2 / xElem k K := by
            rw [uElem_pow_eq (by omega) hy, map_ofNat]
            field_simp [hx0]
            ring
          have hpos_x1 : 0 < P.ord (xElem k K + 1) := by
            have hval : xElem k K + 1 =
                algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C (-1)) := by
              simp [xElem_def, sub_neg_eq_add]
            rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hm1,
              Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
            exact Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
          rw [hid, P.ord_div (pow_ne_zero 2 (fun h0 ↦ by
            rw [h0, Place.ord_zero] at hpos_x1; omega)) hx0, P.ord_pow, hord_x]
          omega
        have hm2_nonneg : 0 ≤ P.ord ((uElem k y) ^ n - algebraMap k K 2) := by
          rw [← Place.mem_integers_iff_ord_nonneg]
          exact sub_mem
            (P.mem_integers_iff_ord_nonneg.mpr hpow_n_nonneg)
            (P.mem_integers_iff_ord_nonneg.mpr (by rw [Place.ord_algebraMap]))
        have hp2_ne : (uElem k y) ^ n + algebraMap k K 2 ≠ 0 := fun h0 ↦ by
          rw [h0, Place.ord_zero] at hpos_p2
          omega
        have hm2_ne : (uElem k y) ^ n - algebraMap k K 2 ≠ 0 := by
          intro h0
          have hsub : ((uElem k y) ^ n + algebraMap k K 2) -
              ((uElem k y) ^ n - algebraMap k K 2) = algebraMap k K 4 := by
            have : (4 : k) = 2 + 2 := by norm_num
            rw [this, map_add]
            ring
          rw [h0, sub_zero] at hsub
          have hord4 : P.ord ((uElem k y) ^ n + algebraMap k K 2) = P.ord (algebraMap k K 4) :=
            congrArg P.ord hsub
          rw [Place.ord_algebraMap] at hord4
          omega
        rw [hdecomp, P.ord_mul hm2_ne hp2_ne]
        omega
    by_contra hne4
    have hdiff : ((uElem k y) ^ (2 * n) - algebraMap k K 4) -
        ((uElem k y) ^ (2 * n) - algebraMap k K (r ^ (2 * n))) =
        algebraMap k K (r ^ (2 * n) - 4) := by
      rw [map_sub]
      ring
    have hne_sum : ((uElem k y) ^ (2 * n) - algebraMap k K 4) +
        -((uElem k y) ^ (2 * n) - algebraMap k K (r ^ (2 * n))) ≠ 0 := by
      rw [← sub_eq_add_neg, hdiff, ne_eq, map_eq_zero]
      exact sub_ne_zero.mpr hne4
    have hmin := P.min_ord_le_ord_add hne_sum
    rw [← sub_eq_add_neg, hdiff, Place.ord_algebraMap, Place.ord_neg] at hmin
    omega

include hn_even hn6 hgen hy in
/-- Helper: for any `r : k` with `r ^ (2 * n) = 4`, there exists `P : Place k K` lying above
`x = 1` or `x = -1` with `uLinePlace P = P_r`. -/
private theorem exists_place_above_one_or_neg_one_of_uLinePlace_eq_adicSub
    (hchar : ((2 * n : ℕ) : k) ≠ 0) {r : k} (hr : r ^ (2 * n) = 4) :
    ∃ P : Place k K,
      (P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) ∨
        P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k))) ∧
      uLinePlace hn_even hn6 hgen hy hchar P =
        Place.adicOfIrreducible (irreducible_X_sub_C r) := by
  let e := adjoinUElemEquivRatFunc hn_even hn6 hgen hy
  let Pr := Place.adicOfIrreducible (irreducible_X_sub_C r)
  have hK : IsFunctionField k K := isFunctionField_curve (k := k) (K := K)
  have hB : IsFunctionField k ↥(k⟮uElem k y⟯ : IntermediateField k K) :=
    (transcendental_uElem hn_even hn6 hgen hy).isFunctionField_adjoin
  have hdimB : Module.finrank k⟮uElem k y⟯ K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have : FiniteDimensional k⟮uElem k y⟯ K := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨P, hP⟩ :=
    Place.restrict_surjective_of_finiteDimensional (k' := k) (F' := K) hB hK (Pr.map e)
  dsimp only at hP
  have huP : uLinePlace hn_even hn6 hgen hy hchar P = Pr := by
    rw [uLinePlace, hP, Place.map_symm_map]
  refine ⟨P, ?_, huP⟩
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hpos_ur : 0 < P.ord (uElem k y - algebraMap k K r) := by
    have hsub : uElem k y - algebraMap k K r =
        ((e (RatFunc.X - RatFunc.C r) : k⟮uElem k y⟯) : K) := by
      rw [map_sub]
      change uElem k y - algebraMap k K r = ((e RatFunc.X : k⟮uElem k y⟯) : K) -
        ((e (RatFunc.C r) : k⟮uElem k y⟯) : K)
      rw [adjoinUElemEquivRatFunc_X_coe, ← RatFunc.algebraMap_eq_C, e.commutes]
      rfl
    have hord_restrict : P.ord ((e (RatFunc.X - RatFunc.C r) : k⟮uElem k y⟯) : K) =
        (Place.ramificationIdx k⟮uElem k y⟯ P : ℤ) *
          (P.restrict k k⟮uElem k y⟯).ord (e (RatFunc.X - RatFunc.C r)) :=
      Place.ord_algebraMap_restrict k k⟮uElem k y⟯ P (e (RatFunc.X - RatFunc.C r))
    rw [hsub, hord_restrict]
    have hord_Q :
        (uLinePlace hn_even hn6 hgen hy hchar P).ord (RatFunc.X - RatFunc.C r) = 1 := by
      rw [huP, Place.ord_adicOfIrreducible_X_sub_C_self]
    have hord_Q' : (P.restrict k k⟮uElem k y⟯).ord (e (RatFunc.X - RatFunc.C r)) = 1 := by
      rw [← hord_Q, uLinePlace, Place.ord_map, AlgEquiv.symm_symm]
    rw [hord_Q', mul_one]
    exact Nat.cast_pos.mpr (Place.ramificationIdx_pos k⟮uElem k y⟯ P)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hr
    have h4 : (4 : k) ≠ 0 := by
      have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
      have : (4 : k) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    exact h4 hr.symm
  have hur_ne : uElem k y - algebraMap k K r ≠ 0 := fun h0 ↦ by
    rw [h0, Place.ord_zero] at hpos_ur
    omega
  have hrK_ne : algebraMap k K r ≠ 0 := (_root_.map_ne_zero _).mpr hr0
  have hord_u : P.ord (uElem k y) = 0 := by
    have hdecomp : uElem k y = (uElem k y - algebraMap k K r) + algebraMap k K r := by ring
    rw [hdecomp]
    have heq := P.ord_add_eq_min_of_ord_ne hur_ne hrK_ne (by
      rw [Place.ord_algebraMap]
      omega)
    rw [Place.ord_algebraMap] at heq
    omega
  have hord_x : P.ord (xElem k K) = 0 := by
    by_contra hne0
    have hxinv0 : (xElem k K)⁻¹ ≠ 0 := inv_ne_zero hx0
    have hord_xinv : P.ord (xElem k K + (xElem k K)⁻¹) < 0 := by
      have heq := P.ord_add_eq_min_of_ord_ne hx0 hxinv0 (by
        rw [Place.ord_inv]
        omega)
      rw [Place.ord_inv] at heq
      omega
    rw [← uElem_pow_eq (by omega) hy, P.ord_pow, hord_u, mul_zero] at hord_xinv
    omega
  have hrn_cases : r ^ n = 2 ∨ r ^ n = -2 := by
    have hprod : (r ^ n - 2) * (r ^ n + 2) = 0 := by
      calc
        (r ^ n - 2) * (r ^ n + 2) = r ^ (2 * n) - 4 := by
          rw [pow_mul']
          ring
        _ = 0 := sub_eq_zero.mpr hr
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  rcases hrn_cases with hrn2 | hrnm2
  · left
    have hpos_un : 0 < P.ord ((uElem k y) ^ n - algebraMap k K 2) := by
      rw [← hrn2, map_pow]
      have hfact : (uElem k y) ^ n - (algebraMap k K r) ^ n =
          (uElem k y - algebraMap k K r) *
            ∑ i ∈ Finset.range n, (uElem k y) ^ i * (algebraMap k K r) ^ (n - 1 - i) := by
        rw [mul_comm]
        exact (geom_sum₂_mul (uElem k y) (algebraMap k K r) n).symm
      have hdiff_ne : (uElem k y) ^ n - (algebraMap k K r) ^ n ≠ 0 := by
        intro h0
        refine transcendental_uElem hn_even hn6 hgen hy
          ⟨Polynomial.X ^ n - Polynomial.C (r ^ n), ?_, ?_⟩
        · intro hp
          have hc := congrArg (fun p : Polynomial k ↦ p.coeff n) hp
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
            show n ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero, one_ne_zero] at hc
        · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
          exact h0
      have hsum0 : ∑ i ∈ Finset.range n,
          (uElem k y) ^ i * (algebraMap k K r) ^ (n - 1 - i) ≠ 0 :=
        right_ne_zero_of_mul (hfact ▸ hdiff_ne)
      rw [hfact, P.ord_mul hur_ne hsum0]
      have hsum_nonneg : 0 ≤ P.ord (∑ i ∈ Finset.range n,
          (uElem k y) ^ i * (algebraMap k K r) ^ (n - 1 - i)) := by
        rw [← Place.mem_integers_iff_ord_nonneg]
        refine sum_mem fun i _ ↦ ?_
        refine mul_mem (pow_mem ?_ i) (pow_mem ?_ _)
        · exact P.mem_integers_iff_ord_nonneg.mpr (by omega)
        · exact P.mem_integers_iff_ord_nonneg.mpr (by rw [Place.ord_algebraMap])
      omega
    have hid : (uElem k y) ^ n - algebraMap k K 2 = (xElem k K - 1) ^ 2 / xElem k K := by
      rw [uElem_pow_eq (by omega) hy, map_ofNat]
      field_simp [hx0]
      ring
    have hx1_ne : xElem k K - 1 ≠ 0 := fun h0 ↦ by
      rw [hid, h0, zero_pow two_ne_zero, zero_div, Place.ord_zero] at hpos_un
      omega
    rw [hid, P.ord_div (pow_ne_zero 2 hx1_ne) hx0, P.ord_pow, hord_x] at hpos_un
    have hpos_x1 : 0 < P.ord (xElem k K - 1) := by omega
    have hval : xElem k K - 1 = algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C 1) := by
      simp [xElem_def]
    rw [hval, Place.ord_algebraMap_restrict k (RatFunc k)] at hpos_x1
    have hpos_Q : 0 < (P.restrict k (RatFunc k)).ord (RatFunc.X - RatFunc.C 1) := by
      have hram : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
      nlinarith
    exact (Place.ord_X_sub_C_pos_iff).mp hpos_Q
  · right
    have hpos_un : 0 < P.ord ((uElem k y) ^ n + algebraMap k K 2) := by
      have hsub : (uElem k y) ^ n + algebraMap k K 2 =
          (uElem k y) ^ n - (algebraMap k K r) ^ n := by
        rw [← map_pow, hrnm2, map_neg, map_ofNat, sub_neg_eq_add]
      rw [hsub]
      have hfact : (uElem k y) ^ n - (algebraMap k K r) ^ n =
          (uElem k y - algebraMap k K r) *
            ∑ i ∈ Finset.range n, (uElem k y) ^ i * (algebraMap k K r) ^ (n - 1 - i) := by
        rw [mul_comm]
        exact (geom_sum₂_mul (uElem k y) (algebraMap k K r) n).symm
      have hdiff_ne : (uElem k y) ^ n - (algebraMap k K r) ^ n ≠ 0 := by
        intro h0
        refine transcendental_uElem hn_even hn6 hgen hy
          ⟨Polynomial.X ^ n - Polynomial.C (r ^ n), ?_, ?_⟩
        · intro hp
          have hc := congrArg (fun p : Polynomial k ↦ p.coeff n) hp
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
            show n ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero, one_ne_zero] at hc
        · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
          exact h0
      have hsum0 : ∑ i ∈ Finset.range n,
          (uElem k y) ^ i * (algebraMap k K r) ^ (n - 1 - i) ≠ 0 :=
        right_ne_zero_of_mul (hfact ▸ hdiff_ne)
      rw [hfact, P.ord_mul hur_ne hsum0]
      have hsum_nonneg : 0 ≤ P.ord (∑ i ∈ Finset.range n,
          (uElem k y) ^ i * (algebraMap k K r) ^ (n - 1 - i)) := by
        rw [← Place.mem_integers_iff_ord_nonneg]
        refine sum_mem fun i _ ↦ ?_
        refine mul_mem (pow_mem ?_ i) (pow_mem ?_ _)
        · exact P.mem_integers_iff_ord_nonneg.mpr (by omega)
        · exact P.mem_integers_iff_ord_nonneg.mpr (by rw [Place.ord_algebraMap])
      omega
    have hid : (uElem k y) ^ n + algebraMap k K 2 = (xElem k K + 1) ^ 2 / xElem k K := by
      rw [uElem_pow_eq (by omega) hy, map_ofNat]
      field_simp [hx0]
      ring
    have hx1_ne : xElem k K + 1 ≠ 0 := fun h0 ↦ by
      rw [hid, h0, zero_pow two_ne_zero, zero_div, Place.ord_zero] at hpos_un
      omega
    rw [hid, P.ord_div (pow_ne_zero 2 hx1_ne) hx0, P.ord_pow, hord_x] at hpos_un
    have hpos_x1 : 0 < P.ord (xElem k K + 1) := by omega
    have hval : xElem k K + 1 = algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C (-1)) := by
      simp [xElem_def, sub_neg_eq_add]
    rw [hval, Place.ord_algebraMap_restrict k (RatFunc k)] at hpos_x1
    have hpos_Q : 0 < (P.restrict k (RatFunc k)).ord (RatFunc.X - RatFunc.C (-1)) := by
      have hram : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
      nlinarith
    exact (Place.ord_X_sub_C_pos_iff).mp hpos_Q

include hn_even hn6 hgen hy in
/-- **Section 4 (invariance of `R = {a ∈ k : a^{2n} = 4}` on the $u$-line)**: the induced action of
any $\sigma \in \mathrm{Aut}_k(K)$ preserves `{P_r | r ^ (2 * n) = 4}`. -/
theorem toRatFuncAutHom_preserves_branchRoots (hchar : ((2 * n : ℕ) : k) ≠ 0) (σ : K ≃ₐ[k] K)
    (r : k) (hr : r ^ (2 * n) = 4) :
    ∃ r' : k, r' ^ (2 * n) = 4 ∧
      toRatFuncAutHom hn_even hn6 hgen hy hchar σ •
        Place.adicOfIrreducible (irreducible_X_sub_C r) =
          Place.adicOfIrreducible (irreducible_X_sub_C r') := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  let τ := tauAut hn_even hn6 hgen hy
  let ρ := rhoAut hn_even hn6 hgen hy
  let V := biquadraticSubgroup hn_even hn6 hgen hy
  obtain ⟨P, hP_res, huP⟩ :=
    exists_place_above_one_or_neg_one_of_uLinePlace_eq_adicSub hn_even hn6 hgen hy hchar hr
  have hP_fix : P ∈ {Q : Place k K | ρ.restrictScalars k • Q = Q} ∪
      {Q : Place k K | (τ * ρ).restrictScalars k • Q = Q} := by
    rcases hP_res with h1 | hm1
    · left
      rw [fixedPlaces_rho hn_even hn6 hgen hy hchar h2]
      exact h1
    · right
      rw [fixedPlaces_tau_mul_rho hn_even hn6 hgen hy hchar h2]
      exact hm1
  have hσP_fix : σ.restrictScalars k • P ∈ {Q : Place k K | ρ.restrictScalars k • Q = Q} ∪
      {Q : Place k K | (τ * ρ).restrictScalars k • Q = Q} := by
    have hV_norm : V.Normal := by
      change (biquadraticSubgroup hn_even hn6 hgen hy).Normal
      rw [← ker_toRatFuncAutHom_eq_biquadraticSubgroup hn_even hn6 hgen hy hchar]
      infer_instance
    have hconj_τ := conj_tauAut_eq_self hn_even hn6 hgen hy hchar σ
    have hconj_ρ_mem : σ * ρ * σ⁻¹ ∈ V :=
      hV_norm.conj_mem ρ (rhoAut_mem_biquadraticSubgroup hn_even hn6 hgen hy) σ
    have hmem : σ * ρ * σ⁻¹ ∈ ({1, τ, ρ, τ * ρ} : Set (K ≃ₐ[k] K)) := by
      rw [← biquadraticSubgroup_carrier_eq]
      exact hconj_ρ_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hconj_ρ : σ * ρ * σ⁻¹ = ρ ∨ σ * ρ * σ⁻¹ = τ * ρ := by
      rcases hmem with h1 | hτ | hρ | hτρ
      · exfalso
        have hρ1 : ρ = 1 := by
          calc
            ρ = σ⁻¹ * (σ * ρ * σ⁻¹) * σ := by group
            _ = σ⁻¹ * 1 * σ := by rw [h1]
            _ = 1 := by group
        exact rhoAut_ne_one hn_even hn6 hgen hy hρ1
      · exfalso
        have hρτ : ρ = τ := by
          calc
            ρ = σ⁻¹ * (σ * ρ * σ⁻¹) * σ := by group
            _ = σ⁻¹ * τ * σ := by rw [hτ]
            _ = σ⁻¹ * (σ * τ * σ⁻¹) * σ := by rw [hconj_τ]
            _ = τ := by group
        exact tauAut_ne_rhoAut hn_even hn6 hgen hy hρτ.symm
      · left; exact hρ
      · right; exact hτρ
    have hconj_τρ : σ * (τ * ρ) * σ⁻¹ = τ * ρ ∨ σ * (τ * ρ) * σ⁻¹ = ρ := by
      have hdecomp : σ * (τ * ρ) * σ⁻¹ = (σ * τ * σ⁻¹) * (σ * ρ * σ⁻¹) := by group
      rw [hdecomp, hconj_τ]
      rcases hconj_ρ with hρ | hτρ
      · left; rw [hρ]
      · right
        rw [hτρ, ← mul_assoc, ← sq, tauAut_sq_eq_one, one_mul]
    have hcancel : σ⁻¹.restrictScalars k • (σ.restrictScalars k • P) = P := by
      rw [← mul_smul]
      have h1 : σ⁻¹.restrictScalars k * σ.restrictScalars k = 1 := by ext x; simp
      rw [h1, one_smul]
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hP_fix ⊢
    rcases hP_fix with hPρ | hPτρ
    · rcases hconj_ρ with hρ | hτρ
      · left
        have hassoc : (σ * ρ * σ⁻¹).restrictScalars k • (σ.restrictScalars k • P) =
            σ.restrictScalars k • (ρ.restrictScalars k •
              (σ⁻¹.restrictScalars k • (σ.restrictScalars k • P))) := by
          rw [← mul_smul, ← mul_smul]
          congr 1
          · ext x; simp
          · exact hcancel.symm
        rw [← hρ, hassoc, hcancel, hPρ]
      · right
        have hassoc : (σ * ρ * σ⁻¹).restrictScalars k • (σ.restrictScalars k • P) =
            σ.restrictScalars k • (ρ.restrictScalars k •
              (σ⁻¹.restrictScalars k • (σ.restrictScalars k • P))) := by
          rw [← mul_smul, ← mul_smul]
          congr 1
          · ext x; simp
          · exact hcancel.symm
        rw [← hτρ, hassoc, hcancel, hPρ]
    · rcases hconj_τρ with hτρ | hρ
      · right
        have hassoc : (σ * (τ * ρ) * σ⁻¹).restrictScalars k • (σ.restrictScalars k • P) =
            σ.restrictScalars k • ((τ * ρ).restrictScalars k •
              (σ⁻¹.restrictScalars k • (σ.restrictScalars k • P))) := by
          rw [← mul_smul, ← mul_smul]
          congr 1
          · ext x; simp
          · exact hcancel.symm
        rw [← hτρ, hassoc, hcancel, hPτρ]
      · left
        have hassoc : (σ * (τ * ρ) * σ⁻¹).restrictScalars k • (σ.restrictScalars k • P) =
            σ.restrictScalars k • ((τ * ρ).restrictScalars k •
              (σ⁻¹.restrictScalars k • (σ.restrictScalars k • P))) := by
          rw [← mul_smul, ← mul_smul]
          congr 1
          · ext x; simp
          · exact hcancel.symm
        rw [← hρ, hassoc, hcancel, hPτρ]
  have hσP_res : (σ.restrictScalars k • P).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) ∨
    (σ.restrictScalars k • P).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k)) := by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hσP_fix
    rcases hσP_fix with h1 | h2'
    · left
      have hmem : σ.restrictScalars k • P ∈ {Q : Place k K | ρ.restrictScalars k • Q = Q} := h1
      rw [fixedPlaces_rho hn_even hn6 hgen hy hchar h2] at hmem
      exact hmem
    · right
      have hmem : σ.restrictScalars k • P ∈
          {Q : Place k K | (τ * ρ).restrictScalars k • Q = Q} := h2'
      rw [fixedPlaces_tau_mul_rho hn_even hn6 hgen hy hchar h2] at hmem
      exact hmem
  rw [← huP, ← uLinePlace_smul hn_even hn6 hgen hy hchar]
  exact uLinePlace_eq_adicSub_of_restrict_one_or_neg_one hn_even hn6 hgen hy hchar h2 hσP_res

include hn_even hn6 hgen hy in
/-- **Section 4 (upper bound on `Aut_k(K)`)**: `K ≃ₐ[k] K` is finite and
`Nat.card (K ≃ₐ[k] K) ≤ 16 * n`. -/
theorem finite_and_card_algEquiv_le_sixteen_mul (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    Finite (K ≃ₐ[k] K) ∧ Nat.card (K ≃ₐ[k] K) ≤ 16 * n := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  let φ := toRatFuncAutHom hn_even hn6 hgen hy hchar
  let Γ := φ.range
  have hΓ :=
    finite_and_card_subgroup_ratFunc_aut_le_four_mul (k := k) (n := n) (by omega) hchar h2 Γ
      (by
        rintro _ ⟨σ, rfl⟩ P hP
        exact toRatFuncAutHom_preserves_zero_infty hn_even hn6 hgen hy hchar σ P hP)
      (by
        rintro _ ⟨σ, rfl⟩ r hr
        exact toRatFuncAutHom_preserves_branchRoots hn_even hn6 hgen hy hchar σ r hr)
  have hker_eq : φ.ker = biquadraticSubgroup hn_even hn6 hgen hy :=
    ker_toRatFuncAutHom_eq_biquadraticSubgroup hn_even hn6 hgen hy hchar
  have hfin_ker : Finite φ.ker := by
    rw [hker_eq]
    exact finite_biquadraticSubgroup hn_even hn6 hgen hy
  have hcard_ker : Nat.card φ.ker = 4 := by
    rw [hker_eq]
    exact natCard_biquadraticSubgroup hn_even hn6 hgen hy h2
  have hquot_equiv : ((K ≃ₐ[k] K) ⧸ φ.ker) ≃* Γ := QuotientGroup.quotientKerEquivRange φ
  have hfin_quot : Finite ((K ≃ₐ[k] K) ⧸ φ.ker) :=
    @Finite.of_equiv _ _ hΓ.1 hquot_equiv.toEquiv.symm
  have hcard_eq : Nat.card (K ≃ₐ[k] K) = Nat.card ((K ≃ₐ[k] K) ⧸ φ.ker) * Nat.card φ.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have : Finite ((K ≃ₐ[k] K) ⧸ φ.ker) := hfin_quot
  have hpos_quot : 0 < Nat.card ((K ≃ₐ[k] K) ⧸ φ.ker) := Nat.card_pos
  have hfin_aut : Finite (K ≃ₐ[k] K) :=
    (Nat.card_pos_iff.mp (by rw [hcard_eq, hcard_ker]; positivity)).2
  refine ⟨hfin_aut, ?_⟩
  rw [hcard_eq, Nat.card_congr hquot_equiv.toEquiv, hcard_ker]
  have hle4n : Nat.card Γ ≤ 4 * n := hΓ.2
  omega

include hn_even hn6 hgen hy in
/-- **Section 4 (upper bound in terms of $q$)**: under $2m = q + 1$ and $2i + 2 = m$ with
$n = i + 1$, `Nat.card (K ≃ₐ[k] K) ≤ 4 * (q + 1)`. -/
theorem finite_and_card_algEquiv_le_four_mul_q_add_one {q m i : ℕ}
    (hm : 2 * m = q + 1) (hi : 2 * i + 2 = m) (hn : n = i + 1)
    (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    Finite (K ≃ₐ[k] K) ∧ Nat.card (K ≃ₐ[k] K) ≤ 4 * (q + 1) := by
  obtain ⟨hfin, hle⟩ := finite_and_card_algEquiv_le_sixteen_mul hn_even hn6 hgen hy hchar
  refine ⟨hfin, ?_⟩
  omega

end UpperBound

end Papers.arxiv_2609_03050
