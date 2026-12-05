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

public import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import Papers.arxiv_2609_03050.QuotientGenus

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Uniqueness of the Rational Subfield $k(u)$ of Index Four

This module formalizes Section 3 of Zhuang's paper:
- Castelnuovo's inequality specialized to intermediate fields of $K / k$
  (`castelnuovo_intermediateField`).
- **Proposition 3.1** (`not_exists_finrank_two_genus_le_one`): there is no degree-two morphism
  from $X$ to a curve of genus at most one (equivalently, any intermediate field
  $A \subseteq K$ with $[K : A] = 2$ satisfies $g(A) \ge 2$).
- **Proposition 3.2** (`adjoin_eq_adjoin_uElem`): if $v \in K \setminus k$ satisfies
  $[K : k(v)] = 4$, then $k(v) = k(u)$; that is, $k(u)$ is the unique rational subfield of $K$
  having index four.

## Source correspondence

- Section 3, equation `(eq:CS)`
  (`an_upper_bound_for_an_exceptional_automorphism_group.tex:155-159`):
  `castelnuovo_intermediateField`.
- Section 3, Proposition 3.1 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:163-173`):
  `not_exists_finrank_two_genus_le_one`.
- Section 3, Proposition 3.2 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:177-189`):
  `adjoin_eq_adjoin_uElem`.
-/

public section

open Polynomial
open scoped IntermediateField

namespace Papers.arxiv_2609_03050

open TauCeti

/-! ### Castelnuovo's Inequality for Intermediate Fields -/

section CastelnuovoHelper

/-- Castelnuovo's inequality for two intermediate fields `F₁, F₂` of a function field `L / k` over
an algebraically closed field `k` with `F₁ ⊔ F₂ = ⊤`. -/
theorem castelnuovo_intermediateField {k L : Type*} [Field k] [IsAlgClosed k] [Field L]
    [Algebra k L] (hL : IsFunctionField k L) (F₁ F₂ : IntermediateField k L)
    [FiniteDimensional F₁ L] [FiniteDimensional F₂ L] (hsup : F₁ ⊔ F₂ = ⊤) :
    TauCeti.genus k L ≤
      Module.finrank F₁ L * TauCeti.genus k F₁ + Module.finrank F₂ L * TauCeti.genus k F₂ +
        (Module.finrank F₁ L - 1) * (Module.finrank F₂ L - 1) := by
  have hex : IsIntegrallyClosedIn k L := isIntegrallyClosedIn_of_isAlgClosed
  have htop : IntermediateField.adjoin F₁ (Set.range (algebraMap F₂ L)) = ⊤ := by
    let M : IntermediateField F₁ L := IntermediateField.adjoin F₁ (Set.range (algebraMap F₂ L))
    let M' : IntermediateField k L := M.restrictScalars k
    have h1 : F₁ ≤ M' := fun z hz ↦ IntermediateField.algebraMap_mem M (⟨z, hz⟩ : F₁)
    have h2 : F₂ ≤ M' := fun z hz ↦
      IntermediateField.subset_adjoin F₁ _ ⟨(⟨z, hz⟩ : F₂), rfl⟩
    have hsup_le : F₁ ⊔ F₂ ≤ M' := sup_le h1 h2
    rw [hsup] at hsup_le
    apply eq_top_iff.mpr
    intro z _
    exact hsup_le (IntermediateField.mem_top : z ∈ (⊤ : IntermediateField k L))
  exact genus_le_finrank_mul_genus_add_finrank_mul_genus_add_of_perfectField hL hex htop

/-- Helper: an intermediate field `A` of `K / k` with `Module.finrank A K = 2` is separable over
`A` when `(2 : k) ≠ 0`. -/
private theorem isSeparable_of_finrank_eq_two {k K : Type*} [Field k] [Field K] [Algebra k K]
    (h2 : (2 : k) ≠ 0) (A : IntermediateField k K) (hdim : Module.finrank A K = 2) :
    Algebra.IsSeparable A K := by
  have hfd : FiniteDimensional A K := FiniteDimensional.of_finrank_pos (by omega)
  have h2A : (2 : A) ≠ 0 := by
    have hmap : (2 : A) = algebraMap k A 2 := by rw [map_ofNat]
    rw [hmap]
    exact (_root_.map_ne_zero _).mpr h2
  constructor
  intro z
  have hint : IsIntegral A z := Algebra.IsIntegral.isIntegral z
  have hdeg_le : (minpoly A z).natDegree ≤ 2 := hdim ▸ minpoly.natDegree_le z
  have hdeg_pos : 0 < (minpoly A z).natDegree := minpoly.natDegree_pos hint
  have hirr : Irreducible (minpoly A z) := minpoly.irreducible hint
  have hdeg_ne : ((minpoly A z).natDegree : A) ≠ 0 := by
    have hcases : (minpoly A z).natDegree = 1 ∨ (minpoly A z).natDegree = 2 := by omega
    rcases hcases with h1 | h2'
    · rw [h1, Nat.cast_one]
      exact one_ne_zero
    · rw [h2', Nat.cast_ofNat]
      exact h2A
  exact hirr.separable_of_natDegree_cast_ne_zero hdeg_ne

end CastelnuovoHelper

/-! ### Propositions 3.1 and 3.2 -/

section UniqueRationalSubfield

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
variable {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
variable {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
variable (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n))

include hn_even hn6 hgen hy in
/-- **Proposition 3.1**: there is no intermediate field `A : IntermediateField k K` with
`[K : A] = 2` and `genus k A ≤ 1` (equivalently, `2 ≤ genus k A` whenever `[K : A] = 2`). -/
theorem not_exists_finrank_two_genus_le_one (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    ¬ ∃ A : IntermediateField k K, Module.finrank A K = 2 ∧ TauCeti.genus k A ≤ 1 := by
  rintro ⟨A, hdimA, hgenA⟩
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  have hfdA : FiniteDimensional A K := FiniteDimensional.of_finrank_pos (by omega)
  let B : IntermediateField k K := k⟮uElem k y⟯
  have hdimB : Module.finrank B K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have hfdB : FiniteDimensional B K := FiniteDimensional.of_finrank_pos (by omega)
  let L : IntermediateField k K := A ⊔ B
  have hAL : A ≤ L := le_sup_left
  have hBL : B ≤ L := le_sup_right
  let L_A : IntermediateField ↥A K := IntermediateField.extendScalars hAL
  have htowerA : Module.finrank ↥A ↥L_A * Module.finrank ↥L_A K = 2 := by
    rw [Module.finrank_mul_finrank ↥A ↥L_A K, hdimA]
  have hposLK : 0 < Module.finrank ↥L_A K := Module.finrank_pos
  have hLK_cases : Module.finrank ↥L_A K = 1 ∨ Module.finrank ↥L_A K = 2 := by
    have hle : Module.finrank ↥L_A K ≤ 2 := by
      have : 1 ≤ Module.finrank ↥A ↥L_A := Module.finrank_pos
      nlinarith
    interval_cases h : Module.finrank ↥L_A K <;> omega
  rcases hLK_cases with hLK1 | hLK2
  · have hL_A_top : L_A = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp hLK1
    have hLtop : L = ⊤ := by
      rw [← IntermediateField.extendScalars_restrictScalars hAL]
      change IntermediateField.restrictScalars k L_A = ⊤
      rw [hL_A_top, IntermediateField.restrictScalars_top]
    have hK : IsFunctionField k K := isFunctionField_curve (k := k) (K := K)
    have hgenB : TauCeti.genus k B = 0 := genus_adjoin_simple_eq_zero
    have hcs := castelnuovo_intermediateField hK A B hLtop
    rw [hdimA, hdimB, hgenB, genus_curve_eq hn_even hn6 hgen hy hchar] at hcs
    omega
  · have hAL1 : Module.finrank ↥A ↥L_A = 1 := by
      rw [hLK2] at htowerA
      omega
    have hL_A_bot : L_A = ⊥ := IntermediateField.finrank_eq_one_iff.mp hAL1
    have hAL_eq : A = L := by
      apply le_antisymm hAL
      intro z hzL
      have hzLA : z ∈ L_A := hzL
      rw [hL_A_bot, IntermediateField.mem_bot] at hzLA
      obtain ⟨a, rfl⟩ := hzLA
      exact a.2
    have hBA : B ≤ A := hAL_eq ▸ hBL
    have : Algebra.IsQuadraticExtension ↥A K := ⟨hdimA⟩
    have : Algebra.IsSeparable ↥A K := isSeparable_of_finrank_eq_two h2 A hdimA
    obtain ⟨ι', hι'1⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one (K := ↥A) (L := K)
    let ι : K ≃ₐ[k] K := ι'.restrictScalars k
    have hι1 : ι ≠ 1 := fun h ↦ hι'1 (AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
    have hι'2 : ι' * ι' = 1 := Algebra.IsQuadraticExtension.algEquiv_mul_self (K := ↥A) (L := K) ι'
    have hι2 : ι ^ 2 = 1 := by
      rw [sq]
      ext x
      exact DFunLike.congr_fun hι'2 x
    have hι_fixB : ι ∈ IntermediateField.fixingSubgroup B := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro w hw
      exact ι'.commutes ⟨w, hBA hw⟩
    obtain ⟨_, hV_eq, _⟩ := isGalois_adjoin_uElem hn_even hn6 hgen hy hchar
    have hιV : ι ∈ biquadraticSubgroup hn_even hn6 hgen hy := by
      rw [hV_eq]
      exact hι_fixB
    let G : Subgroup (K ≃ₐ[k] K) := Subgroup.zpowers ι
    have hι2z : ι ^ (2 : ℤ) = 1 := hι2
    have hG_carrier : (G : Set (K ≃ₐ[k] K)) = {1, ι} := by
      ext g
      simp only [G, SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, rfl⟩
        rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · left
          have : r + r = 2 * r := by ring
          rw [this, zpow_mul, hι2z, one_zpow]
        · right
          rw [zpow_add, zpow_mul, hι2z, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact ⟨0, zpow_zero 1⟩
        · exact ⟨1, zpow_one ι⟩
    have hG_fin : Finite G := by
      have : (G : Set (K ≃ₐ[k] K)).Finite := by rw [hG_carrier]; simp
      exact this.to_subtype
    have hG_card : Nat.card G = 2 := by
      change Nat.card (G : Set (K ≃ₐ[k] K)) = 2
      rw [Nat.card_coe_set_eq, hG_carrier, Set.ncard_pair hι1.symm]
    let E : IntermediateField k K := IntermediateField.fixedField G
    have hAE : A ≤ E := by
      intro z hz
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      have hg' : g ∈ ({1, ι} : Set (K ≃ₐ[k] K)) := by
        rw [← hG_carrier]
        exact hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg'
      rcases hg' with rfl | rfl
      · rfl
      · exact ι'.commutes ⟨z, hz⟩
    have hdimE : Module.finrank E K = 2 := by
      rw [← IsGaloisGroup.card_eq_finrank G E K, hG_card]
    have hAE_eq : A = E := IntermediateField.eq_of_le_of_finrank_eq' hAE (hdimA.trans hdimE.symm)
    have hgenE : 3 ≤ TauCeti.genus k ↥E :=
      three_le_genus_fixedField_of_mem_biquadraticSubgroup hn_even hn6 hgen hy hchar hιV hι1
    rw [← hAE_eq] at hgenE
    omega

include hn_even hn6 hgen hy in
/-- **Proposition 3.2**: if `v : K` satisfies `[K : k(v)] = 4`, then `k(v) = k(u)`. -/
theorem adjoin_eq_adjoin_uElem (hchar : ((2 * n : ℕ) : k) ≠ 0) {v : K}
    (hdim_v : Module.finrank k⟮v⟯ K = 4) :
    (k⟮v⟯ : IntermediateField k K) = k⟮uElem k y⟯ := by
  let B : IntermediateField k K := k⟮uElem k y⟯
  let B' : IntermediateField k K := k⟮v⟯
  have hu_tr : Transcendental k (uElem k y) := transcendental_uElem hn_even hn6 hgen hy
  have hdimB : Module.finrank B K = 4 := finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have hfdB : FiniteDimensional B K := FiniteDimensional.of_finrank_pos (by rw [hdimB]; omega)
  have hfdB' : FiniteDimensional B' K := FiniteDimensional.of_finrank_pos (by rw [hdim_v]; omega)
  have hgenB : TauCeti.genus k B = 0 := genus_adjoin_simple_eq_zero
  have hgenB' : TauCeti.genus k B' = 0 := genus_adjoin_simple_eq_zero
  let L : IntermediateField k K := B ⊔ B'
  have hBL : B ≤ L := le_sup_left
  have hB'L : B' ≤ L := le_sup_right
  let L_B : IntermediateField ↥B K := IntermediateField.extendScalars hBL
  let L_B' : IntermediateField ↥B' K := IntermediateField.extendScalars hB'L
  have hdim_LB : Module.finrank ↥L_B K = Module.finrank ↥L K := rfl
  have hdim_LB' : Module.finrank ↥L_B' K = Module.finrank ↥L K := rfl
  have htowerB : Module.finrank ↥B ↥L_B * Module.finrank ↥L K = 4 := by
    rw [← hdim_LB, Module.finrank_mul_finrank ↥B ↥L_B K, hdimB]
  have htowerB' : Module.finrank ↥B' ↥L_B' * Module.finrank ↥L K = 4 := by
    rw [← hdim_LB', Module.finrank_mul_finrank ↥B' ↥L_B' K, hdim_v]
  have hdvd : Module.finrank ↥L K ∣ 4 := ⟨Module.finrank ↥B ↥L_B, by linarith⟩
  have hle4 : Module.finrank ↥L K ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have he_cases :
      Module.finrank ↥L K = 1 ∨ Module.finrank ↥L K = 2 ∨ Module.finrank ↥L K = 4 := by
    interval_cases h : Module.finrank ↥L K <;> simp_all
  rcases he_cases with he1 | he2 | he4
  · have hLtop : L = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp he1
    have hK : IsFunctionField k K := isFunctionField_curve (k := k) (K := K)
    have hcs := castelnuovo_intermediateField hK B B' hLtop
    rw [hdimB, hdim_v, hgenB, hgenB', genus_curve_eq hn_even hn6 hgen hy hchar] at hcs
    omega
  · exfalso
    have hBL2 : Module.finrank ↥B ↥L_B = 2 := by
      rw [he2] at htowerB
      omega
    have hB'L2 : Module.finrank ↥B' ↥L_B' = 2 := by
      rw [he2] at htowerB'
      omega
    have hB_ff : IsFunctionField k ↥B := hu_tr.isFunctionField_adjoin
    have hL_B : IsFunctionField k ↥L_B := hB_ff.finite_extension
    have hL : IsFunctionField k ↥L := hL_B
    let B₁ : IntermediateField k ↥L :=
      { carrier := {z : ↥L | (z : K) ∈ B}
        mul_mem' := fun ha hb ↦ B.mul_mem ha hb
        one_mem' := B.one_mem
        add_mem' := fun ha hb ↦ B.add_mem ha hb
        zero_mem' := B.zero_mem
        algebraMap_mem' := fun c ↦ B.algebraMap_mem c
        inv_mem' := fun _ ha ↦ B.inv_mem ha }
    let B₂ : IntermediateField k ↥L :=
      { carrier := {z : ↥L | (z : K) ∈ B'}
        mul_mem' := fun ha hb ↦ B'.mul_mem ha hb
        one_mem' := B'.one_mem
        add_mem' := fun ha hb ↦ B'.add_mem ha hb
        zero_mem' := B'.zero_mem
        algebraMap_mem' := fun c ↦ B'.algebraMap_mem c
        inv_mem' := fun _ ha ↦ B'.inv_mem ha }
    let e₁ : B ≃ₐ[k] B₁ :=
      { toFun := fun z ↦ ⟨⟨z.1, hBL z.2⟩, z.2⟩
        invFun := fun z ↦ ⟨z.1.1, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    let e₂ : B' ≃ₐ[k] B₂ :=
      { toFun := fun z ↦ ⟨⟨z.1, hB'L z.2⟩, z.2⟩
        invFun := fun z ↦ ⟨z.1.1, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have : RingHomInvPair e₁.toRingHom e₁.symm.toRingHom :=
      ⟨RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl⟩
    have : RingHomInvPair e₁.symm.toRingHom e₁.toRingHom :=
      ⟨RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl⟩
    have : RingHomInvPair e₂.toRingHom e₂.symm.toRingHom :=
      ⟨RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl⟩
    have : RingHomInvPair e₂.symm.toRingHom e₂.toRingHom :=
      ⟨RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl⟩
    let sl₁ : ↥L_B ≃ₛₗ[e₁.toRingHom] ↥L :=
      { toFun := fun z ↦ ⟨z.1, z.2⟩
        invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let sl₂ : ↥L_B' ≃ₛₗ[e₂.toRingHom] ↥L :=
      { toFun := fun z ↦ ⟨z.1, z.2⟩
        invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hdimB₁ : Module.finrank B₁ ↥L = 2 := (sl₁.finrank_eqₛₗ).symm.trans hBL2
    have hdimB₂ : Module.finrank B₂ ↥L = 2 := (sl₂.finrank_eqₛₗ).symm.trans hB'L2
    have hfdB₁ : FiniteDimensional B₁ ↥L := FiniteDimensional.of_finrank_pos (by omega)
    have hfdB₂ : FiniteDimensional B₂ ↥L := FiniteDimensional.of_finrank_pos (by omega)
    have hgenB₁ : TauCeti.genus k B₁ = 0 := by
      rw [← hgenB]
      exact genus_eq_of_ringEquiv (RingEquiv.refl k) e₁.toRingEquiv fun _ ↦ rfl
    have hgenB₂ : TauCeti.genus k B₂ = 0 := by
      rw [← hgenB']
      exact genus_eq_of_ringEquiv (RingEquiv.refl k) e₂.toRingEquiv fun _ ↦ rfl
    have hsup12 : B₁ ⊔ B₂ = ⊤ := by
      apply eq_top_iff.mpr
      rintro ⟨z, hzL⟩ _
      let M : IntermediateField k K :=
        { carrier := {w : K | ∃ hw : w ∈ L, (⟨w, hw⟩ : ↥L) ∈ B₁ ⊔ B₂}
          mul_mem' := by
            rintro a b ⟨haL, ha⟩ ⟨hbL, hb⟩
            exact ⟨L.mul_mem haL hbL, (B₁ ⊔ B₂).mul_mem ha hb⟩
          one_mem' := ⟨L.one_mem, (B₁ ⊔ B₂).one_mem⟩
          add_mem' := by
            rintro a b ⟨haL, ha⟩ ⟨hbL, hb⟩
            exact ⟨L.add_mem haL hbL, (B₁ ⊔ B₂).add_mem ha hb⟩
          zero_mem' := ⟨L.zero_mem, (B₁ ⊔ B₂).zero_mem⟩
          algebraMap_mem' := fun c ↦ ⟨L.algebraMap_mem c, (B₁ ⊔ B₂).algebraMap_mem c⟩
          inv_mem' := by
            rintro a ⟨haL, ha⟩
            exact ⟨L.inv_mem haL, (B₁ ⊔ B₂).inv_mem ha⟩ }
      have hLM : L ≤ M := sup_le
        (fun w hw ↦ ⟨hBL hw, (le_sup_left : B₁ ≤ B₁ ⊔ B₂) (show (⟨w, hBL hw⟩ : ↥L) ∈ B₁ from hw)⟩)
        (fun w hw ↦ ⟨hB'L hw,
          (le_sup_right : B₂ ≤ B₁ ⊔ B₂) (show (⟨w, hB'L hw⟩ : ↥L) ∈ B₂ from hw)⟩)
      exact (hLM hzL).2
    have hcs := castelnuovo_intermediateField hL B₁ B₂ hsup12
    rw [hdimB₁, hdimB₂, hgenB₁, hgenB₂] at hcs
    exact not_exists_finrank_two_genus_le_one hn_even hn6 hgen hy hchar ⟨L, he2, by omega⟩
  · have hBL1 : Module.finrank ↥B ↥L_B = 1 := by
      rw [he4] at htowerB
      omega
    have hB'L1 : Module.finrank ↥B' ↥L_B' = 1 := by
      rw [he4] at htowerB'
      omega
    have hL_B_bot : L_B = ⊥ := IntermediateField.finrank_eq_one_iff.mp hBL1
    have hL_B'_bot : L_B' = ⊥ := IntermediateField.finrank_eq_one_iff.mp hB'L1
    have hBL_eq : B = L := by
      apply le_antisymm hBL
      intro z hzL
      have hzLB : z ∈ L_B := hzL
      rw [hL_B_bot, IntermediateField.mem_bot] at hzLB
      obtain ⟨b, rfl⟩ := hzLB
      exact b.2
    have hB'L_eq : B' = L := by
      apply le_antisymm hB'L
      intro z hzL
      have hzLB' : z ∈ L_B' := hzL
      rw [hL_B'_bot, IntermediateField.mem_bot] at hzLB'
      obtain ⟨b, rfl⟩ := hzLB'
      exact b.2
    exact hB'L_eq.trans hBL_eq.symm

end UniqueRationalSubfield

end Papers.arxiv_2609_03050
